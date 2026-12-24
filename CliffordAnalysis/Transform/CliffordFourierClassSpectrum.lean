/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.BesselGegenbauerKernelSpectrum
public import CliffordAnalysis.Transform.CliffordFourierClassBounds
public import ClassicalAnalysis.SpecialFunctions.CliffordFourierClassExpansions
public import ClassicalAnalysis.SpecialFunctions.DoubleFactorialRatio

/-!
# The spectrum of the class of Clifford–Fourier transforms

[DBDS11, §4.4, (4.12), Theorems 4.3 and 5.4, Remarks 4.4 and 5.5].  For `m ≥ 3`,
`λ = (m − 2)/2` and `a, b ∈ ℂ`, the kernel `a f̃ + b f̂ + (x ∧ y) a g` (`cfClassKernelOf a b i ν`,
`ν = (m − 3)/2`) is, off `x = 0` and `y = 0`, the Gegenbauer–Bessel kernel (3.1) of
`Transform/BesselGegenbauerKernel.lean` (`bgKernel`) with the coefficients `cfAlpha`,
`cfBeta` read off the master expansion `hasSum_besselRatioProfile`
(`cfClassKernelOf_eq_bgKernel`).  Theorem 3.2 then gives the action (4.12) of the transform
`(2π)^{−m/2} ∫ K(x, y) f(x) dV(x)` on the Clifford–Hermite functions; the coefficients evaluate to
the eigenvalues of Theorems 4.3 (even `m`) and 5.4 (odd `m`).

## Main results

* `cfSeriesCoeff`, `hasSum_besselRatioProfile_cfSeriesCoeff` — the master expansion indexed by `k`.
* `cfAlpha`, `cfBeta`, `cfClassKernelOf_eq_bgKernel`, `coeffPolyBounded_cfAlpha`,
  `coeffPolyBounded_cfBeta`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace Nat ComplexConjugate

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-! ## The coefficients -/

/-- The coefficient of `z^{−λ} J_{k+λ}(z) C_k^λ(w)` in `H^n_{λ−1/2}`: `c_{n,k}` for `k ≡ n (mod 2)`,
`0` otherwise. -/
def cfSeriesCoeff (lam : ℝ) (n k : ℕ) : ℝ :=
  if k % 2 = n % 2 then besselGegenbauerCoeff lam n k else 0

/-- **The master expansion indexed by `k`**. -/
theorem hasSum_besselRatioProfile_cfSeriesCoeff {lam : ℝ} (hlam : 0 < lam) {n : ℕ}
    (hn : (n : ℝ) ≤ 2 * lam) {z w : ℝ} (hz : 0 < z) (hw : w ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun k => cfSeriesCoeff lam n k * besselGegenbauerTerm lam k w z)
      (besselRatioProfile n (lam - 1 / 2) (z * w) (z ^ 2 * (1 - w ^ 2))) := by
  have h := hasSum_besselRatioProfile hlam hn hz hw
  have hinj : Function.Injective fun j : ℕ => 2 * j + n % 2 := fun a b hab => by
    simp only at hab; omega
  rw [← hinj.hasSum_iff (fun k hk => by
    have hk' : k % 2 ≠ n % 2 := fun h' => hk ⟨k / 2, by
      show 2 * (k / 2) + n % 2 = k; omega⟩
    simp [cfSeriesCoeff, hk'])]
  convert h using 1
  funext j
  simp [cfSeriesCoeff, Function.comp, Nat.add_mod]

private theorem doubleFactorial_div_le_pow {A B D : ℕ} (h : B ≤ A + D) :
    ((B‼ : ℕ) : ℝ) / ((A‼ : ℕ) : ℝ) ≤ ((B : ℝ) + 1) ^ D := by
  have hA : (0 : ℝ) < (A‼ : ℕ) := by exact_mod_cast doubleFactorial_pos A
  rcases le_or_gt B A with hBA | hBA
  · exact (doubleFactorial_div_le_one hBA).trans (one_le_pow₀ (by linarith [B.cast_nonneg (α :=
      ℝ)]))
  · rw [div_le_iff₀ hA]
    have h1 := doubleFactorial_le_pow_mul hBA.le
    have h2 : ((B : ℝ) + 1) ^ (B - A) ≤ ((B : ℝ) + 1) ^ D :=
      pow_le_pow_right₀ (by linarith [B.cast_nonneg (α := ℝ)]) (by omega)
    calc ((B‼ : ℕ) : ℝ) ≤ ((B + 1) ^ (B - A) * A‼ : ℕ) := by exact_mod_cast h1
      _ = ((B : ℝ) + 1) ^ (B - A) * (A‼ : ℕ) := by push_cast; ring
      _ ≤ ((B : ℝ) + 1) ^ D * (A‼ : ℕ) := by gcongr

/-- `(B + 1)^D ≤ ((n + 1)(k + 1))^D` for `B + 1 ≤ k + n`… with `B = k + n − 1`. -/
private theorem pow_le_mul_pow (k n D : ℕ) :
    (((k + n - 1 : ℕ) : ℝ) + 1) ^ D ≤ ((n : ℝ) + 1) ^ D * ((k : ℝ) + 1) ^ D := by
  rw [← mul_pow]
  gcongr
  have : ((k + n - 1 : ℕ) : ℝ) ≤ k + n := by exact_mod_cast Nat.sub_le _ _
  nlinarith [k.cast_nonneg (α := ℝ), n.cast_nonneg (α := ℝ)]

/-- **The coefficients grow polynomially**: for `λ = L₂/2`, `L₂ ≥ 1`, `n ≤ L₂`. -/
theorem coeffPolyBounded_cfSeriesCoeff {L₂ n : ℕ} (hL : 1 ≤ L₂) (hn : n ≤ L₂) :
    CoeffPolyBounded fun k => ((cfSeriesCoeff ((L₂ : ℝ) / 2) n k : ℝ) : ℂ) := by
  rcases Nat.even_or_odd L₂ with ⟨L, rfl⟩ | ⟨L, rfl⟩
  · -- integer `λ = L`
    have hL1 : 1 ≤ L := by omega
    have hG := Gamma_pos_of_pos (show (0 : ℝ) < L by exact_mod_cast hL1)
    refine ⟨Gamma L * 2 ^ L * ((L : ℝ) + 1) * ((n : ℝ) + 1) ^ (2 * n) / √(π / 2),
      2 * n + 1, fun k => ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs, cfSeriesCoeff,
      show (((L + L : ℕ) : ℝ) / 2) = (L : ℝ) by push_cast; ring]
    have hs : 0 < √(π / 2) := Real.sqrt_pos.2 (by positivity)
    split_ifs with hk
    · have h := sqrt_mul_besselGegenbauerCoeff_nat hL1 (k := k) (n := n)
        (by rw [Nat.even_iff]; omega) (by omega)
      have hc : besselGegenbauerCoeff L n k = Gamma L * 2 ^ L * ((k : ℝ) + L) *
          (((k + n - 1)‼ : ℕ) : ℝ) / (((k + 2 * L - 1 - n)‼ : ℕ) : ℝ) / √(π / 2) := by
        rw [← h]; field_simp
      have hR := doubleFactorial_div_le_pow (A := k + 2 * L - 1 - n) (B := k + n - 1)
        (D := 2 * n) (by omega)
      have hR0 : 0 ≤ (((k + n - 1)‼ : ℕ) : ℝ) / (((k + 2 * L - 1 - n)‼ : ℕ) : ℝ) := by positivity
      have hP := pow_le_mul_pow k n (2 * n)
      rw [hc, abs_of_nonneg (by positivity), pow_succ]
      have hkL : (k : ℝ) + L ≤ ((L : ℝ) + 1) * ((k : ℝ) + 1) := by
        nlinarith [k.cast_nonneg (α := ℝ), L.cast_nonneg (α := ℝ)]
      rw [div_le_iff₀ hs, mul_div_assoc]
      calc Gamma L * 2 ^ L * ((k : ℝ) + L) *
            ((((k + n - 1)‼ : ℕ) : ℝ) / (((k + 2 * L - 1 - n)‼ : ℕ) : ℝ))
          ≤ Gamma L * 2 ^ L * (((L : ℝ) + 1) * ((k : ℝ) + 1)) *
            (((n : ℝ) + 1) ^ (2 * n) * ((k : ℝ) + 1) ^ (2 * n)) := by
            gcongr; exact hR.trans hP
        _ = _ := by field_simp
    · simp only [abs_zero]; positivity
  · -- half-integer `λ = L + 1/2`
    have hG := Gamma_pos_of_pos (show (0 : ℝ) < L + 1 / 2 by positivity)
    refine ⟨Gamma (L + 1 / 2) * 2 ^ ((L : ℝ) + 1 / 2) * ((L : ℝ) + 1) * ((n : ℝ) + 1) ^ (2 * n),
      2 * n + 1, fun k => ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs, cfSeriesCoeff,
      show (((2 * L + 1 : ℕ) : ℝ) / 2) = (L : ℝ) + 1 / 2 by push_cast; ring]
    split_ifs with hk
    · rw [besselGegenbauerCoeff_half (by rw [Nat.even_iff]; omega) (by omega)]
      have hR := doubleFactorial_div_le_pow (A := k + 2 * L - n) (B := k + n - 1)
        (D := 2 * n) (by omega)
      have hP := pow_le_mul_pow k n (2 * n)
      have hkL : (k : ℝ) + (L + 1 / 2) ≤ ((L : ℝ) + 1) * ((k : ℝ) + 1) := by
        nlinarith [k.cast_nonneg (α := ℝ), L.cast_nonneg (α := ℝ)]
      rw [abs_of_nonneg (by positivity), pow_succ, mul_div_assoc]
      calc Gamma (L + 1 / 2) * 2 ^ ((L : ℝ) + 1 / 2) * ((k : ℝ) + (L + 1 / 2)) *
            ((((k + n - 1)‼ : ℕ) : ℝ) / (((k + 2 * L - n)‼ : ℕ) : ℝ))
          ≤ Gamma (L + 1 / 2) * 2 ^ ((L : ℝ) + 1 / 2) * (((L : ℝ) + 1) * ((k : ℝ) + 1)) *
            (((n : ℝ) + 1) ^ (2 * n) * ((k : ℝ) + 1) ^ (2 * n)) := by
            gcongr; exact hR.trans hP
        _ = _ := by ring
    · simp only [abs_zero]; positivity

/-- **`α_k`** of the kernel `a f̃ + b f̂ + (x ∧ y) a g`: `−i a c_{i−1,k} + b c_{i,k}`. -/
def cfAlpha (lam : ℝ) (a b : ℂ) (i k : ℕ) : ℂ :=
  a * (-(i : ℂ)) * (cfSeriesCoeff lam (i - 1) k : ℂ) + b * (cfSeriesCoeff lam i k : ℂ)

/-- **`β_k`** of the kernel: `a c^{λ+1}_{i,k−1}`, `β_0 = 0`. -/
def cfBeta (lam : ℝ) (a : ℂ) (i k : ℕ) : ℂ :=
  if k = 0 then 0 else a * (cfSeriesCoeff (lam + 1) i (k - 1) : ℂ)

private theorem w_mem_Icc {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    ⟪x, y⟫ / (‖x‖ * ‖y‖) ∈ Icc (-1 : ℝ) 1 := by
  have hp : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.2 hx) (norm_pos_iff.2 hy)
  have h := abs_real_inner_le_norm x y
  rw [abs_le] at h
  exact ⟨by rw [le_div_iff₀ hp]; linarith, by rw [div_le_iff₀ hp]; linarith⟩

/-- **The kernel as a Gegenbauer–Bessel kernel**: for `m ≥ 3`, `i ≤ m − 2`, `x, y ≠ 0`,
`a f̃ + b f̂ + (x ∧ y) a g = A(w, z) + (x ∧ y) B(w, z)` with `α = cfAlpha`, `β = cfBeta`. -/
theorem cfClassKernelOf_eq_bgKernel (hm : 3 ≤ m) (a b : ℂ) {i : ℕ} (hi : i ≤ m - 2) {x y : E}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    cfClassKernelOf a b i (((m : ℝ) - 3) / 2) (x, y) =
      bgKernel m (cfAlpha (((m : ℝ) - 2) / 2) a b i) (cfBeta (((m : ℝ) - 2) / 2) a i) (x, y) := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hz : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.2 hx) (norm_pos_iff.2 hy)
  have hw := w_mem_Icc hx hy
  have hzw : ‖x‖ * ‖y‖ * (⟪x, y⟫ / (‖x‖ * ‖y‖)) = ⟪x, y⟫ := by field_simp
  have hq : (‖x‖ * ‖y‖) ^ 2 * (1 - (⟪x, y⟫ / (‖x‖ * ‖y‖)) ^ 2) = wedgeNormSq x y := by
    rw [wedgeNormSq]; field_simp
  have hlam : (0 : ℝ) < ((m : ℝ) - 2) / 2 := by linarith
  have hi' : (i : ℝ) ≤ m - 2 := by
    have : ((m - 2 : ℕ) : ℝ) = m - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [← this]; exact_mod_cast hi
  have h1 := hasSum_besselRatioProfile_cfSeriesCoeff hlam (n := i - 1) (by
    have : ((i - 1 : ℕ) : ℝ) ≤ i := by exact_mod_cast Nat.sub_le i 1
    linarith) hz hw
  have h2 := hasSum_besselRatioProfile_cfSeriesCoeff hlam (n := i) (by linarith) hz hw
  have h3 := hasSum_besselRatioProfile_cfSeriesCoeff (lam := ((m : ℝ) - 2) / 2 + 1)
    (by linarith) (n := i) (by linarith) hz hw
  rw [hzw, hq, show ((m : ℝ) - 2) / 2 - 1 / 2 = ((m : ℝ) - 3) / 2 by ring] at h1 h2
  rw [hzw, hq, show ((m : ℝ) - 2) / 2 + 1 - 1 / 2 = ((m : ℝ) - 3) / 2 + 1 by ring] at h3
  have hA := ((Complex.hasSum_ofReal.2 h1).mul_left (a * (-(i : ℂ)))).add
    ((Complex.hasSum_ofReal.2 h2).mul_left b)
  have hB := (Complex.hasSum_ofReal.2 h3).mul_left a
  rw [bgKernel, cfClassKernelOf]
  dsimp only
  congr 2
  · rw [besselGegenbauerSeries]
    symm
    refine HasSum.tsum_eq ?_
    convert hA using 1
    · funext k
      simp only [cfAlpha]
      push_cast
      ring
    · push_cast
      ring
  · rw [besselGegenbauerSeries, show ((m : ℝ) / 2) = ((m : ℝ) - 2) / 2 + 1 by ring]
    symm
    refine HasSum.tsum_eq ?_
    convert hB using 1
    funext k
    simp only [cfBeta, Nat.add_sub_cancel, add_eq_zero, one_ne_zero, and_false, ↓reduceIte]
    push_cast
    ring

/-! ## Polynomial growth of `α`, `β` -/

private theorem coeffPolyBounded_add {a b : ℕ → ℂ} (ha : CoeffPolyBounded a)
    (hb : CoeffPolyBounded b) : CoeffPolyBounded fun k => a k + b k := by
  obtain ⟨C, N, hC⟩ := ha
  obtain ⟨D, M, hD⟩ := hb
  refine ⟨C + D, N + M, fun k => ?_⟩
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  have hD0 : 0 ≤ D := by simpa using (norm_nonneg _).trans (hD 0)
  have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [k.cast_nonneg (α := ℝ)]
  calc ‖a k + b k‖ ≤ C * ((k : ℝ) + 1) ^ N + D * ((k : ℝ) + 1) ^ M :=
        (norm_add_le _ _).trans (add_le_add (hC k) (hD k))
    _ ≤ C * ((k : ℝ) + 1) ^ (N + M) + D * ((k : ℝ) + 1) ^ (N + M) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) hC0)
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) hD0)
    _ = (C + D) * ((k : ℝ) + 1) ^ (N + M) := by ring

private theorem coeffPolyBounded_const_mul {a : ℕ → ℂ} (ha : CoeffPolyBounded a) (c : ℂ) :
    CoeffPolyBounded fun k => c * a k := by
  obtain ⟨C, N, hC⟩ := ha
  exact ⟨‖c‖ * C, N, fun k => by
    rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hC k) (norm_nonneg _)⟩

theorem coeffPolyBounded_cfAlpha (hm : 3 ≤ m) (a b : ℂ) {i : ℕ} (hi : i ≤ m - 2) :
    CoeffPolyBounded (cfAlpha (((m : ℝ) - 2) / 2) a b i) := by
  have hc : ((m : ℝ) - 2) / 2 = ((m - 2 : ℕ) : ℝ) / 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rw [hc]
  exact coeffPolyBounded_add
    (coeffPolyBounded_const_mul (coeffPolyBounded_cfSeriesCoeff (L₂ := m - 2) (n := i - 1)
      (by omega) (by omega)) (a * (-(i : ℂ))))
    (coeffPolyBounded_const_mul (coeffPolyBounded_cfSeriesCoeff (L₂ := m - 2) (n := i)
      (by omega) hi) b)

theorem coeffPolyBounded_cfBeta (hm : 3 ≤ m) (a : ℂ) {i : ℕ} (hi : i ≤ m - 2) :
    CoeffPolyBounded (cfBeta (((m : ℝ) - 2) / 2) a i) := by
  have hc : ((m : ℝ) - 2) / 2 + 1 = ((m : ℕ) : ℝ) / 2 := by ring
  obtain ⟨C, N, hC⟩ := coeffPolyBounded_const_mul
    (coeffPolyBounded_cfSeriesCoeff (L₂ := m) (n := i) (by omega) (by omega)) a
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine ⟨C, N, fun k => ?_⟩
  rcases k with _ | k
  · simp only [cfBeta, ↓reduceIte, norm_zero]; positivity
  · simp only [cfBeta, add_eq_zero, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, hc]
    refine (hC k).trans ?_
    gcongr
    linarith

/-! ## The action (4.12) on the Clifford–Hermite functions -/

/-- The constant `(2π)^{−m/2} / (Γ(m/2)/(2π^{m/2})) = 2^{1−m/2}/Γ(m/2)` of (4.12). -/
theorem fourierBesselConst_div_bgSphereConst (hm : 1 ≤ m) :
    fourierBesselConst m / bgSphereConst m = 2 ^ (1 - (m : ℝ) / 2) / Gamma ((m : ℝ) / 2) := by
  have hG : 0 < Gamma ((m : ℝ) / 2) := Gamma_pos_of_pos (by positivity)
  rw [bgSphereConst_eq, fourierBesselConst, mul_rpow (by norm_num) pi_pos.le,
    show (1 : ℝ) - (m : ℝ) / 2 = 1 + -((m : ℝ) / 2) by ring, rpow_add (by norm_num), rpow_one,
    rpow_neg pi_pos.le]
  have hp : (0 : ℝ) < π ^ ((m : ℝ) / 2) := rpow_pos_of_pos pi_pos _
  field_simp

/-- The transform `(2π)^{−m/2} ∫ K f` of a kernel equal to `K'` off `x = 0`. -/
private theorem cfClassTransform_eq_bgTransform {K K' : E × E → CliffordCoordVec m} (hm : 2 ≤ m)
    {y : E} (hK : ∀ x, x ≠ 0 → K (x, y) = K' (x, y)) (f : E → CliffordCoordVec m) :
    cfClassTransform m K f y = (fourierBesselConst m / bgSphereConst m) • bgTransform m K' f y := by
  have hS : bgSphereConst m ≠ 0 := by
    rw [bgSphereConst_eq]
    have hG : 0 < Gamma ((m : ℝ) / 2) := Gamma_pos_of_pos (by positivity)
    have hp : (0 : ℝ) < π ^ ((m : ℝ) / 2) := rpow_pos_of_pos pi_pos _
    positivity
  rw [cfClassTransform, bgTransform, smul_smul, div_mul_cancel₀ _ hS]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_notMem_span_singleton hm (0 : E)] with x hx
  have hx0 : x ≠ 0 := fun h => hx (by rw [h]; exact Submodule.zero_mem _)
  rw [hK x hx0]

private theorem cliffordHermiteFunction_two_mul_eq_smul {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (x : E) :
    cliffordHermiteFunction m (2 * p) P x = ((√2 ^ k * (2 ^ p * (p ! : ℝ)) : ℝ) : ℂ) •
      gaussRadialMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k - 1) p) P x := by
  simp only [cliffordHermiteFunction_two_mul_eq hP, gaussRadialMonogenic, hermiteLaguerre,
    Polynomial.eval_mul, Polynomial.eval_C, Complex.coe_smul, smul_smul]
  congr 1; ring

private theorem cliffordHermiteFunction_two_mul_add_one_eq_smul {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (x : E) :
    cliffordHermiteFunction m (2 * p + 1) P x = ((√2 ^ (k + 1) * (2 ^ p * (p ! : ℝ)) : ℝ) : ℂ) •
      gaussRadialVecMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k) p) P x := by
  simp only [cliffordHermiteFunction_two_mul_add_one_eq hP, gaussRadialVecMonogenic,
    hermiteLaguerre, Polynomial.eval_mul, Polynomial.eval_C, Complex.coe_smul, smul_smul]
  congr 1; ring

private theorem order_le {m i : ℕ} (hm : 3 ≤ m) (hi : i ≤ m - 2) :
    -1 / 2 ≤ ((m : ℝ) - 3) / 2 - ((i / 2 : ℕ) : ℝ) := by
  have h1 : ((i / 2 : ℕ) : ℝ) * 2 ≤ i := by exact_mod_cast Nat.div_mul_le_self i 2
  have h2 : (i : ℝ) + 2 ≤ m := by exact_mod_cast (by omega : i + 2 ≤ m)
  linarith

/-- Equality of the transform with a continuous function off `y = 0` extends to `y = 0`. -/
private theorem cfClassTransform_eq_of_ne_zero (hm : 3 ≤ m) (a b : ℂ) {i : ℕ}
    (hi : i ≤ m - 2) (f : CliffordSchwartz m) (c : ℂ)
    (h : ∀ y : E, y ≠ 0 → cfClassTransform m (cfClassKernelOf a b i (((m : ℝ) - 3) / 2)) f y =
      c • f y) :
    cfClassTransform m (cfClassKernelOf a b i (((m : ℝ) - 3) / 2)) f = fun y => c • f y := by
  have hK := hasTemperateGrowth_cfClassKernelOf (m := m) a b (order_le hm hi)
  have hc1 : Continuous (cfClassTransform m (cfClassKernelOf a b i (((m : ℝ) - 3) / 2)) f) :=
    (continuous_kernelIntegral (cliffordCoordMulR m) hK f).const_smul (fourierBesselConst m)
  have hc2 : Continuous fun y => c • f y := f.continuous.const_smul c
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  exact hc1.ext_on (dense_compl_singleton 0) hc2 fun y hy => h y hy

/-- The constant `2^{1−m/2}/Γ(m/2)` of (4.12). -/
def cfEigenConst (m : ℕ) : ℂ := ((2 ^ (1 - (m : ℝ) / 2) / Gamma ((m : ℝ) / 2) : ℝ) : ℂ)

/-- `λ/(λ+k) α_k − k/(2(λ+k)) β_k`, `λ = (m − 2)/2`, the factor of (3.3) on `ψ_{2j,k}`. -/
def cfEigenEvenIdx (m : ℕ) (a b : ℂ) (i k : ℕ) : ℂ :=
  ((((m : ℝ) - 2) / 2 / (((m : ℝ) - 2) / 2 + k) : ℝ) : ℂ) * cfAlpha (((m : ℝ) - 2) / 2) a b i k -
    (((k : ℝ) / (2 * (((m : ℝ) - 2) / 2 + k)) : ℝ) : ℂ) * cfBeta (((m : ℝ) - 2) / 2) a i k

/-- `λ/(λ+k+1) α_{k+1} + (k+1+2λ)/(2(λ+k+1)) β_{k+1}`, the factor of (3.3) on `ψ_{2j+1,k}`. -/
def cfEigenOddIdx (m : ℕ) (a b : ℂ) (i k : ℕ) : ℂ :=
  ((((m : ℝ) - 2) / 2 / (((m : ℝ) - 2) / 2 + k + 1) : ℝ) : ℂ) *
      cfAlpha (((m : ℝ) - 2) / 2) a b i (k + 1) +
    ((((k : ℝ) + 1 + 2 * (((m : ℝ) - 2) / 2)) / (2 * (((m : ℝ) - 2) / 2 + k + 1)) : ℝ) : ℂ) *
      cfBeta (((m : ℝ) - 2) / 2) a i (k + 1)

/-- **(4.12), first display**: for `m ≥ 3`, `i ≤ m − 2`, the transform with the kernel
`a f̃ + b f̂ + (x ∧ y) a g` acts on `φ_{2p,P}` by
`2^{1−m/2}/Γ(m/2) (λ/(λ+k) α_k − k/(2(λ+k)) β_k) (−1)ᵖ`. -/
theorem cfClassTransform_cliffordHermiteFunction_two_mul (hm : 3 ≤ m) (a b : ℂ) {i : ℕ}
    (hi : i ≤ m - 2) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) :
    cfClassTransform m (cfClassKernelOf a b i (((m : ℝ) - 3) / 2))
        (cliffordHermiteFunction m (2 * p) P) = fun y =>
      (cfEigenConst m * cfEigenEvenIdx m a b i k * (-1) ^ p) •
        cliffordHermiteFunction m (2 * p) P y := by
  refine cfClassTransform_eq_of_ne_zero hm a b hi _ _ fun y hy => ?_
  rw [cfClassTransform_eq_bgTransform (by omega) (fun x hx => cfClassKernelOf_eq_bgKernel hm a b
    hi hx hy), fourierBesselConst_div_bgSphereConst (by omega)]
  have hφ : (cliffordHermiteFunction m (2 * p) P : E → CliffordCoordVec m) = fun x =>
      ((√2 ^ k * (2 ^ p * (p ! : ℝ)) : ℝ) : ℂ) •
        gaussRadialMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k - 1) p) P x :=
    funext (cliffordHermiteFunction_two_mul_eq_smul hP p)
  rw [hφ, bgTransform_const_smul, bgTransform_gaussRadialMonogenic hm
    (coeffPolyBounded_cfAlpha hm a b hi) (coeffPolyBounded_cfBeta hm a hi) hP p hy,
    ← Complex.coe_smul (2 ^ (1 - (m : ℝ) / 2) / Gamma ((m : ℝ) / 2))]
  simp only [smul_smul]
  congr 1
  simp only [cfEigenConst, cfEigenEvenIdx]
  push_cast
  ring

/-- **(4.12), second display**: on `φ_{2p+1,P}` the factor is
`2^{1−m/2}/Γ(m/2) (λ/(λ+k+1) α_{k+1} + (k+1+2λ)/(2(λ+k+1)) β_{k+1}) (−1)ᵖ`. -/
theorem cfClassTransform_cliffordHermiteFunction_two_mul_add_one (hm : 3 ≤ m) (a b : ℂ) {i : ℕ}
    (hi : i ≤ m - 2) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) :
    cfClassTransform m (cfClassKernelOf a b i (((m : ℝ) - 3) / 2))
        (cliffordHermiteFunction m (2 * p + 1) P) = fun y =>
      (cfEigenConst m * cfEigenOddIdx m a b i k * (-1) ^ p) •
        cliffordHermiteFunction m (2 * p + 1) P y := by
  refine cfClassTransform_eq_of_ne_zero hm a b hi _ _ fun y hy => ?_
  rw [cfClassTransform_eq_bgTransform (by omega) (fun x hx => cfClassKernelOf_eq_bgKernel hm a b
    hi hx hy), fourierBesselConst_div_bgSphereConst (by omega)]
  have hφ : (cliffordHermiteFunction m (2 * p + 1) P : E → CliffordCoordVec m) = fun x =>
      ((√2 ^ (k + 1) * (2 ^ p * (p ! : ℝ)) : ℝ) : ℂ) •
        gaussRadialVecMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k) p) P x :=
    funext (cliffordHermiteFunction_two_mul_add_one_eq_smul hP p)
  rw [hφ, bgTransform_const_smul, bgTransform_gaussRadialVecMonogenic hm
    (coeffPolyBounded_cfAlpha hm a b hi) (coeffPolyBounded_cfBeta hm a hi) hP p hy,
    ← Complex.coe_smul (2 ^ (1 - (m : ℝ) / 2) / Gamma ((m : ℝ) / 2))]
  simp only [smul_smul]
  congr 1
  simp only [cfEigenConst, cfEigenOddIdx]
  push_cast
  ring

/-! ## The factors in Gamma functions -/

private theorem cfSeriesCoeff_of_ne {lam : ℝ} {n k : ℕ} (h : k % 2 ≠ n % 2) :
    cfSeriesCoeff lam n k = 0 := by simp [cfSeriesCoeff, h]

private theorem cfSeriesCoeff_of_eq {lam : ℝ} {n k : ℕ} (h : k % 2 = n % 2) :
    cfSeriesCoeff lam n k = besselGegenbauerCoeff lam n k := by simp [cfSeriesCoeff, h]

/-- **The factor on `ψ_{2j,k}`, `k ≡ i`**: `b √(2/π) Γ(λ+1) 2ⁱ Γ((k+i+1)/2)/Γ((k−i+1)/2+λ)`. -/
theorem cfEigenEvenIdx_of_eq (hm : 3 ≤ m) (a b : ℂ) {i k : ℕ} (hi : i ≤ m - 2)
    (h : k % 2 = i % 2) :
    cfEigenEvenIdx m a b i k = b * ((√(2 / π) * Gamma ((((m : ℝ) - 2) / 2) + 1) * 2 ^ i *
      Gamma (((k : ℝ) + i + 1) / 2) / Gamma (((k : ℝ) - i + 1) / 2 + ((m : ℝ) - 2) / 2) : ℝ) :
        ℂ) := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hlam : (0 : ℝ) < ((m : ℝ) - 2) / 2 := by linarith
  have hα : (-(i : ℂ)) * (cfSeriesCoeff (((m : ℝ) - 2) / 2) (i - 1) k : ℂ) = 0 := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · rw [cfSeriesCoeff_of_ne (by omega)]; simp
  have hβ : cfBeta (((m : ℝ) - 2) / 2) a i k = 0 := by
    unfold cfBeta
    split_ifs with hk
    · rfl
    · rw [cfSeriesCoeff_of_ne (by omega)]; simp
  have hk : ((m : ℝ) - 2) / 2 + k ≠ 0 := by positivity
  have hD : Gamma (((k : ℝ) - i + 1) / 2 + ((m : ℝ) - 2) / 2) ≠ 0 := by
    refine (Gamma_pos_of_pos ?_).ne'
    have : (i : ℝ) + 2 ≤ m := by exact_mod_cast (by omega : i + 2 ≤ m)
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have key : ((m : ℝ) - 2) / 2 / (((m : ℝ) - 2) / 2 + k) *
      besselGegenbauerCoeff (((m : ℝ) - 2) / 2) i k =
      √(2 / π) * Gamma ((((m : ℝ) - 2) / 2) + 1) * 2 ^ i *
        Gamma (((k : ℝ) + i + 1) / 2) / Gamma (((k : ℝ) - i + 1) / 2 + ((m : ℝ) - 2) / 2) := by
    have h2k : (m : ℝ) - 2 + 2 * k ≠ 0 := by
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      exact ne_of_gt (by linarith)
    rw [besselGegenbauerCoeff, Gamma_add_one hlam.ne']
    field_simp
    ring
  have keyC := congrArg (fun r : ℝ => (r : ℂ)) key
  rw [cfEigenEvenIdx, cfAlpha, mul_assoc a, hα, mul_zero, zero_add, hβ, mul_zero, sub_zero,
    cfSeriesCoeff_of_eq h]
  linear_combination (norm := (push_cast; ring)) b * keyC

/-- **The factor on `ψ_{2j,k}`, `k ≢ i`**: `−a √(2/π) Γ(λ+1) 2ⁱ Γ((k+i)/2+1)/Γ((k−i)/2+λ+1)`. -/
theorem cfEigenEvenIdx_of_ne (hm : 3 ≤ m) (a b : ℂ) {i k : ℕ} (hi : i ≤ m - 2)
    (h : k % 2 ≠ i % 2) :
    cfEigenEvenIdx m a b i k = -a * ((√(2 / π) * Gamma ((((m : ℝ) - 2) / 2) + 1) * 2 ^ i *
      Gamma (((k : ℝ) + i) / 2 + 1) / Gamma (((k : ℝ) - i) / 2 + ((m : ℝ) - 2) / 2 + 1) : ℝ) :
        ℂ) := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hlam : (0 : ℝ) < ((m : ℝ) - 2) / 2 := by linarith
  have hb : (cfSeriesCoeff (((m : ℝ) - 2) / 2) i k : ℂ) = 0 := by
    rw [cfSeriesCoeff_of_ne h]; simp
  have hki : (0 : ℝ) < ((k : ℝ) + i) / 2 := by
    have : 1 ≤ k + i := by omega
    have : (1 : ℝ) ≤ (k : ℝ) + i := by exact_mod_cast this
    linarith
  have hG2 := Gamma_add_one hki.ne'
  -- the `α` term
  have hA : (-(i : ℂ)) * (cfSeriesCoeff (((m : ℝ) - 2) / 2) (i - 1) k : ℂ) =
      ((-(i : ℝ) * (√(2 / π) * Gamma (((m : ℝ) - 2) / 2) * 2 ^ (i - 1) *
        (k + ((m : ℝ) - 2) / 2) * Gamma (((k : ℝ) + i) / 2) /
          Gamma (((k : ℝ) - i) / 2 + ((m : ℝ) - 2) / 2 + 1)) : ℝ) : ℂ) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · rw [cfSeriesCoeff_of_eq (by omega), besselGegenbauerCoeff, Nat.cast_sub hi]
      push_cast
      congr 2
      · congr 1; ring_nf
      · congr 1; ring_nf
  -- the `β` term, with the factor `k`
  have hB : ((k : ℝ) : ℂ) * cfBeta (((m : ℝ) - 2) / 2) a i k =
      a * (((k : ℝ) * (√(2 / π) * Gamma (((m : ℝ) - 2) / 2 + 1) * 2 ^ i *
        (k + ((m : ℝ) - 2) / 2) * Gamma (((k : ℝ) + i) / 2) /
          Gamma (((k : ℝ) - i) / 2 + ((m : ℝ) - 2) / 2 + 1)) : ℝ) : ℂ) := by
    unfold cfBeta
    split_ifs with hk0
    · subst hk0; simp
    · rw [cfSeriesCoeff_of_eq (by omega), besselGegenbauerCoeff, Nat.cast_sub (by omega)]
      push_cast
      have e1 : ((k : ℝ) - 1 + i + 1) / 2 = ((k : ℝ) + i) / 2 := by ring
      have e2 : ((k : ℝ) - 1 - i + 1) / 2 + (((m : ℝ) - 2) / 2 + 1) =
          ((k : ℝ) - i) / 2 + ((m : ℝ) - 2) / 2 + 1 := by ring
      rw [e1, e2]
      ring
  have hk : ((m : ℝ) - 2) / 2 + k ≠ 0 := by positivity
  have hD : Gamma (((k : ℝ) - i) / 2 + ((m : ℝ) - 2) / 2 + 1) ≠ 0 := by
    refine (Gamma_pos_of_pos ?_).ne'
    have : (i : ℝ) + 2 ≤ m := by exact_mod_cast (by omega : i + 2 ≤ m)
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have key : (((m : ℝ) - 2) / 2) / ((((m : ℝ) - 2) / 2) + k) * (-(i : ℝ) * (√(2 / π) * Gamma (((m :
      ℝ) - 2) / 2) * 2 ^ (i - 1) *
        (k + (((m : ℝ) - 2) / 2)) * Gamma (((k : ℝ) + i) / 2) / Gamma (((k : ℝ) - i) / 2 + ((m : ℝ)
            - 2) / 2 + 1))) -
      1 / (2 * ((((m : ℝ) - 2) / 2) + k)) * ((k : ℝ) * (√(2 / π) * Gamma ((((m : ℝ) - 2) / 2) + 1)
          * 2 ^ i *
        (k + (((m : ℝ) - 2) / 2)) * Gamma (((k : ℝ) + i) / 2) / Gamma (((k : ℝ) - i) / 2 + ((m : ℝ)
            - 2) / 2 + 1))) =
      -(√(2 / π) * Gamma ((((m : ℝ) - 2) / 2) + 1) * 2 ^ i * Gamma (((k : ℝ) + i) / 2 + 1) / Gamma
          (((k : ℝ) - i) / 2 + ((m : ℝ) - 2) / 2 + 1)) := by
    have h2k : (m : ℝ) - 2 + 2 * k ≠ 0 := by
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      exact ne_of_gt (by linarith)
    rw [hG2, Gamma_add_one hlam.ne']
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · subst hi0; field_simp; ring
    · rw [show (2 : ℝ) ^ i = 2 * 2 ^ (i - 1) by rw [← pow_succ']; congr 1; omega]
      field_simp
      ring
  have keyC := congrArg (fun r : ℝ => (r : ℂ)) key
  rw [cfEigenEvenIdx, cfAlpha, hb, mul_zero, add_zero, mul_assoc a, hA,
    show (((k : ℝ) / (2 * ((((m : ℝ) - 2) / 2) + k)) : ℝ) : ℂ) * cfBeta (((m : ℝ) - 2) / 2) a i k =
      ((1 / (2 * ((((m : ℝ) - 2) / 2) + k)) : ℝ) : ℂ) * (((k : ℝ) : ℂ) * cfBeta (((m : ℝ) - 2) / 2)
          a i k) by push_cast; ring, hB]
  linear_combination (norm := (push_cast; ring)) a * keyC

/-- **The factor on `ψ_{2j+1,k}`, `k + 1 ≡ i`**:
`b √(2/π) Γ(λ+1) 2ⁱ Γ((k+1+i+1)/2)/Γ((k+1−i+1)/2+λ)`. -/
theorem cfEigenOddIdx_of_eq (hm : 3 ≤ m) (a b : ℂ) {i k : ℕ} (hi : i ≤ m - 2)
    (h : (k + 1) % 2 = i % 2) :
    cfEigenOddIdx m a b i k = b * ((√(2 / π) * Gamma ((((m : ℝ) - 2) / 2) + 1) * 2 ^ i *
      Gamma (((k : ℝ) + 1 + i + 1) / 2) / Gamma (((k : ℝ) + 1 - i + 1) / 2 + ((m : ℝ) - 2) / 2) :
        ℝ) : ℂ) := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hlam : (0 : ℝ) < ((m : ℝ) - 2) / 2 := by linarith
  have hα : (-(i : ℂ)) * (cfSeriesCoeff (((m : ℝ) - 2) / 2) (i - 1) (k + 1) : ℂ) = 0 := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · rw [cfSeriesCoeff_of_ne (by omega)]; simp
  have hβ : cfBeta (((m : ℝ) - 2) / 2) a i (k + 1) = 0 := by
    unfold cfBeta
    rw [ite_eq_right_iff.2 (fun h' => by omega), Nat.add_sub_cancel]
    simp [cfSeriesCoeff_of_ne (show k % 2 ≠ i % 2 by omega)]
  have hk : ((m : ℝ) - 2) / 2 + k + 1 ≠ 0 := by positivity
  have hD : Gamma (((k : ℝ) + 1 - i + 1) / 2 + ((m : ℝ) - 2) / 2) ≠ 0 := by
    refine (Gamma_pos_of_pos ?_).ne'
    have : (i : ℝ) + 2 ≤ m := by exact_mod_cast (by omega : i + 2 ≤ m)
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have key : ((m : ℝ) - 2) / 2 / (((m : ℝ) - 2) / 2 + k + 1) *
      besselGegenbauerCoeff (((m : ℝ) - 2) / 2) i (k + 1) =
      √(2 / π) * Gamma ((((m : ℝ) - 2) / 2) + 1) * 2 ^ i *
        Gamma (((k : ℝ) + 1 + i + 1) / 2) /
          Gamma (((k : ℝ) + 1 - i + 1) / 2 + ((m : ℝ) - 2) / 2) := by
    have h2k : (m : ℝ) + 2 * k ≠ 0 := by
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      exact ne_of_gt (by linarith)
    rw [besselGegenbauerCoeff, Gamma_add_one hlam.ne']
    push_cast
    have hk1 : ((m : ℝ) - 2) / 2 + k + 1 ≠ 0 := hk
    revert hk1 hD
    generalize ((m : ℝ) - 2) / 2 = L
    intro hD hk1
    revert hD
    generalize Gamma (((k : ℝ) + 1 - i + 1) / 2 + L) = G
    intro hD
    field_simp
    ring
  have keyC := congrArg (fun r : ℝ => (r : ℂ)) key
  rw [cfEigenOddIdx, cfAlpha, mul_assoc a, hα, mul_zero, zero_add, hβ, mul_zero, add_zero,
    cfSeriesCoeff_of_eq h]
  linear_combination (norm := (push_cast; ring)) b * keyC

/-- **The factor on `ψ_{2j+1,k}`, `k + 1 ≢ i`**:
`a √(2/π) Γ(λ+1) 2ⁱ Γ((k+1+i)/2)/Γ((k+1−i)/2+λ)`. -/
theorem cfEigenOddIdx_of_ne (hm : 3 ≤ m) (a b : ℂ) {i k : ℕ} (hi : i ≤ m - 2)
    (h : (k + 1) % 2 ≠ i % 2) :
    cfEigenOddIdx m a b i k = a * ((√(2 / π) * Gamma ((((m : ℝ) - 2) / 2) + 1) * 2 ^ i *
      Gamma (((k : ℝ) + 1 + i) / 2) / Gamma (((k : ℝ) + 1 - i) / 2 + ((m : ℝ) - 2) / 2) : ℝ) :
        ℂ) := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hlam : (0 : ℝ) < ((m : ℝ) - 2) / 2 := by linarith
  have hb : (cfSeriesCoeff (((m : ℝ) - 2) / 2) i (k + 1) : ℂ) = 0 := by
    rw [cfSeriesCoeff_of_ne h]; simp
  have hpos : (0 : ℝ) < ((k : ℝ) + 1 - i) / 2 + ((m : ℝ) - 2) / 2 := by
    have : (i : ℝ) + 2 ≤ m := by exact_mod_cast (by omega : i + 2 ≤ m)
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have hG3 := Gamma_add_one hpos.ne'
  have hD0 : Gamma (((k : ℝ) + 1 - i) / 2 + ((m : ℝ) - 2) / 2) ≠ 0 :=
    (Gamma_pos_of_pos hpos).ne'
  have hA : (-(i : ℂ)) * (cfSeriesCoeff (((m : ℝ) - 2) / 2) (i - 1) (k + 1) : ℂ) =
      ((-(i : ℝ) * (√(2 / π) * Gamma (((m : ℝ) - 2) / 2) * 2 ^ (i - 1) *
        ((k : ℝ) + 1 + ((m : ℝ) - 2) / 2) * Gamma (((k : ℝ) + 1 + i) / 2) /
          Gamma (((k : ℝ) + 1 - i) / 2 + ((m : ℝ) - 2) / 2 + 1)) : ℝ) : ℂ) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · rw [cfSeriesCoeff_of_eq (by omega), besselGegenbauerCoeff, Nat.cast_sub hi]
      push_cast
      congr 2
      · congr 1; ring_nf
      · congr 1; ring_nf
  have hB : cfBeta (((m : ℝ) - 2) / 2) a i (k + 1) =
      a * ((√(2 / π) * Gamma (((m : ℝ) - 2) / 2 + 1) * 2 ^ i *
        ((k : ℝ) + 1 + ((m : ℝ) - 2) / 2) * Gamma (((k : ℝ) + 1 + i) / 2) /
          Gamma (((k : ℝ) + 1 - i) / 2 + ((m : ℝ) - 2) / 2 + 1) : ℝ) : ℂ) := by
    unfold cfBeta
    simp only [show k + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
    rw [cfSeriesCoeff_of_eq (by omega), besselGegenbauerCoeff]
    push_cast
    have e1 : ((k : ℝ) + i + 1) / 2 = ((k : ℝ) + 1 + i) / 2 := by ring
    have e2 : ((k : ℝ) - i + 1) / 2 + (((m : ℝ) - 2) / 2 + 1) =
        ((k : ℝ) + 1 - i) / 2 + ((m : ℝ) - 2) / 2 + 1 := by ring
    rw [e1, e2]
    ring
  have key : ((m : ℝ) - 2) / 2 / (((m : ℝ) - 2) / 2 + k + 1) *
        (-(i : ℝ) * (√(2 / π) * Gamma (((m : ℝ) - 2) / 2) * 2 ^ (i - 1) *
          ((k : ℝ) + 1 + ((m : ℝ) - 2) / 2) * Gamma (((k : ℝ) + 1 + i) / 2) /
            Gamma (((k : ℝ) + 1 - i) / 2 + ((m : ℝ) - 2) / 2 + 1))) +
      ((k : ℝ) + 1 + 2 * (((m : ℝ) - 2) / 2)) / (2 * (((m : ℝ) - 2) / 2 + k + 1)) *
        (√(2 / π) * Gamma (((m : ℝ) - 2) / 2 + 1) * 2 ^ i *
          ((k : ℝ) + 1 + ((m : ℝ) - 2) / 2) * Gamma (((k : ℝ) + 1 + i) / 2) /
            Gamma (((k : ℝ) + 1 - i) / 2 + ((m : ℝ) - 2) / 2 + 1)) =
      √(2 / π) * Gamma ((((m : ℝ) - 2) / 2) + 1) * 2 ^ i *
        Gamma (((k : ℝ) + 1 + i) / 2) / Gamma (((k : ℝ) + 1 - i) / 2 + ((m : ℝ) - 2) / 2) := by
    have h2k : (m : ℝ) + 2 * k ≠ 0 := by
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      exact ne_of_gt (by linarith)
    rw [hG3, Gamma_add_one hlam.ne']
    have hc : ((k : ℝ) + 1 - i) / 2 + ((m : ℝ) - 2) / 2 ≠ 0 := hpos.ne'
    have hk1 : ((m : ℝ) - 2) / 2 + k + 1 ≠ 0 := by positivity
    have hl : ((m : ℝ) - 2) / 2 ≠ 0 := hlam.ne'
    have hi2 : (2 : ℝ) ^ i = 2 * 2 ^ (i - 1) ∨ i = 0 := by
      rcases Nat.eq_zero_or_pos i with hi0 | hi0
      · exact Or.inr hi0
      · left; rw [← pow_succ']; congr 1; omega
    revert hc hk1 hl hD0
    generalize ((m : ℝ) - 2) / 2 = L
    intro hD0 hc hk1 hl
    revert hD0 hc
    generalize Gamma (((k : ℝ) + 1 - i) / 2 + L) = G
    generalize hcdef : ((k : ℝ) + 1 - i) / 2 + L = c
    intro hD0 hc
    rcases hi2 with hi2 | hi0
    · rw [hi2]; field_simp; rw [← hcdef]; ring
    · subst hi0; field_simp; rw [← hcdef]; ring
  have keyC := congrArg (fun r : ℝ => (r : ℂ)) key
  rw [cfEigenOddIdx, cfAlpha, hb, mul_zero, add_zero, mul_assoc a, hA, hB]
  linear_combination (norm := (push_cast; ring)) a * keyC

/-! ## Gamma ratios in double factorials -/

/-- Integer `λ = L`, `k ≡ i`: `2ⁱ Γ((k+i+1)/2)/Γ((k−i+1)/2+L) = 2^L (k+i−1)‼/(k+2L−1−i)‼`. -/
private theorem gammaRatio_int_same {L i k : ℕ} (hk : k % 2 = i % 2) (hi : i ≤ k + 2 * L) :
    2 ^ i * Gamma (((k : ℝ) + i + 1) / 2) / Gamma (((k : ℝ) - i + 1) / 2 + L) =
      2 ^ L * (((k + i - 1)‼ : ℕ) : ℝ) / (((k + 2 * L - 1 - i)‼ : ℕ) : ℝ) := by
  obtain ⟨s, hs⟩ : ∃ s, k + i = 2 * s := ⟨(k + i) / 2, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, k + 2 * L = i + 2 * t := ⟨(k + 2 * L - i) / 2, by omega⟩
  rw [show k + i - 1 = 2 * s - 1 by omega, show k + 2 * L - 1 - i = 2 * t - 1 by omega,
    doubleFactorial_two_mul_sub_one_eq, doubleFactorial_two_mul_sub_one_eq]
  have hs' : (k : ℝ) + i = 2 * s := by exact_mod_cast hs
  have ht' : (k : ℝ) + 2 * L = i + 2 * t := by exact_mod_cast ht
  rw [show ((k : ℝ) + i + 1) / 2 = s + 1 / 2 by linarith,
    show ((k : ℝ) - i + 1) / 2 + L = t + 1 / 2 by linarith]
  have hG : Gamma ((t : ℝ) + 1 / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hπ : √π ≠ 0 := (Real.sqrt_pos.2 pi_pos).ne'
  have hp : (2 : ℝ) ^ i * 2 ^ t = 2 ^ L * 2 ^ s := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  field_simp
  linear_combination hp

/-- Integer `λ = L`, `k ≢ i`: `2ⁱ Γ((k+i)/2+1)/Γ((k−i)/2+L+1) = 2^L (k+i)‼/(k+2L−i)‼`. -/
private theorem gammaRatio_int_diff {L i k : ℕ} (hk : k % 2 ≠ i % 2) (hi : i ≤ k + 2 * L) :
    2 ^ i * Gamma (((k : ℝ) + i) / 2 + 1) / Gamma (((k : ℝ) - i) / 2 + L + 1) =
      2 ^ L * (((k + i)‼ : ℕ) : ℝ) / (((k + 2 * L - i)‼ : ℕ) : ℝ) := by
  obtain ⟨s, hs⟩ : ∃ s, k + i = 2 * s + 1 := ⟨(k + i) / 2, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, k + 2 * L + 1 = i + 2 * t := ⟨(k + 2 * L + 1 - i) / 2, by omega⟩
  rw [show k + i = 2 * (s + 1) - 1 by omega, show k + 2 * L - i = 2 * t - 1 by omega,
    doubleFactorial_two_mul_sub_one_eq, doubleFactorial_two_mul_sub_one_eq]
  have hs' : (k : ℝ) + i = 2 * s + 1 := by exact_mod_cast hs
  have ht' : (k : ℝ) + 2 * L + 1 = i + 2 * t := by exact_mod_cast ht
  rw [show ((k : ℝ) + i) / 2 + 1 = ((s + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; linarith,
    show ((k : ℝ) - i) / 2 + L + 1 = t + 1 / 2 by linarith]
  have hG : Gamma ((t : ℝ) + 1 / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hπ : √π ≠ 0 := (Real.sqrt_pos.2 pi_pos).ne'
  have hp : (2 : ℝ) ^ i * 2 ^ t = 2 ^ L * 2 ^ (s + 1) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  field_simp
  linear_combination hp

/-- Half-integer `λ = L + 1/2`, `k ≡ i`:
`2ⁱ Γ((k+i+1)/2)/Γ((k−i+1)/2+L+1/2) = √π 2^L (k+i−1)‼/(k+2L−i)‼`. -/
private theorem gammaRatio_half_same {L i k : ℕ} (hk : k % 2 = i % 2) (hi : i ≤ k + 2 * L) :
    2 ^ i * Gamma (((k : ℝ) + i + 1) / 2) / Gamma (((k : ℝ) - i + 1) / 2 + (L + 1 / 2)) =
      √π * 2 ^ L * (((k + i - 1)‼ : ℕ) : ℝ) / (((k + 2 * L - i)‼ : ℕ) : ℝ) := by
  obtain ⟨s, hs⟩ : ∃ s, k + i = 2 * s := ⟨(k + i) / 2, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, k + 2 * L = i + 2 * t := ⟨(k + 2 * L - i) / 2, by omega⟩
  rw [show k + i - 1 = 2 * s - 1 by omega, show k + 2 * L - i = 2 * t by omega,
    doubleFactorial_two_mul_sub_one_eq, doubleFactorial_two_mul_eq_gamma]
  have hs' : (k : ℝ) + i = 2 * s := by exact_mod_cast hs
  have ht' : (k : ℝ) + 2 * L = i + 2 * t := by exact_mod_cast ht
  rw [show ((k : ℝ) + i + 1) / 2 = s + 1 / 2 by linarith,
    show ((k : ℝ) - i + 1) / 2 + (L + 1 / 2) = t + 1 by linarith]
  have hG : Gamma ((t : ℝ) + 1) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hπ : √π ≠ 0 := (Real.sqrt_pos.2 pi_pos).ne'
  have hp : (2 : ℝ) ^ i * 2 ^ t = 2 ^ L * 2 ^ s := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  field_simp
  linear_combination hp

/-- Half-integer `λ = L + 1/2`, `k ≢ i`:
`2ⁱ Γ((k+i)/2+1)/Γ((k−i)/2+L+1/2+1) = √π 2^L (k+i)‼/(k+2L+1−i)‼`. -/
private theorem gammaRatio_half_diff {L i k : ℕ} (hk : k % 2 ≠ i % 2) (hi : i ≤ k + 2 * L + 1) :
    2 ^ i * Gamma (((k : ℝ) + i) / 2 + 1) / Gamma (((k : ℝ) - i) / 2 + (L + 1 / 2) + 1) =
      √π * 2 ^ L * (((k + i)‼ : ℕ) : ℝ) / (((k + 2 * L + 1 - i)‼ : ℕ) : ℝ) := by
  obtain ⟨s, hs⟩ : ∃ s, k + i = 2 * s + 1 := ⟨(k + i) / 2, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, k + 2 * L + 1 = i + 2 * t := ⟨(k + 2 * L + 1 - i) / 2, by omega⟩
  rw [show k + i = 2 * (s + 1) - 1 by omega, show k + 2 * L + 1 - i = 2 * t by omega,
    doubleFactorial_two_mul_sub_one_eq, doubleFactorial_two_mul_eq_gamma]
  have hs' : (k : ℝ) + i = 2 * s + 1 := by exact_mod_cast hs
  have ht' : (k : ℝ) + 2 * L + 1 = i + 2 * t := by exact_mod_cast ht
  rw [show ((k : ℝ) + i) / 2 + 1 = ((s + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; linarith,
    show ((k : ℝ) - i) / 2 + (L + 1 / 2) + 1 = t + 1 by linarith]
  have hG : Gamma ((t : ℝ) + 1) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hπ : √π ≠ 0 := (Real.sqrt_pos.2 pi_pos).ne'
  have hp : (2 : ℝ) ^ i * 2 ^ t = 2 ^ L * 2 ^ (s + 1) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  field_simp
  linear_combination hp

/-! ## The eigenvalues in double factorials -/

private theorem cast_even (L : ℕ) : (((2 * L + 2 : ℕ) : ℝ) - 2) / 2 = L := by push_cast; ring

private theorem cast_even' (L : ℕ) : ((2 * L + 2 : ℕ) : ℝ) / 2 = L + 1 := by push_cast; ring

private theorem cast_odd (L : ℕ) : (((2 * L + 3 : ℕ) : ℝ) - 2) / 2 = L + 1 / 2 := by
  push_cast; ring

private theorem cast_odd' (L : ℕ) : ((2 * L + 3 : ℕ) : ℝ) / 2 = L + 1 / 2 + 1 := by
  push_cast; ring

private theorem cfEigenConst_even (L : ℕ) :
    cfEigenConst (2 * L + 2) = (((2 ^ L)⁻¹ / Gamma ((L : ℝ) + 1) : ℝ) : ℂ) := by
  rw [cfEigenConst, cast_even', show (1 : ℝ) - (L + 1) = -(L : ℝ) by ring, rpow_neg (by norm_num),
    rpow_natCast]

private theorem cfEigenConst_odd (L : ℕ) :
    cfEigenConst (2 * L + 3) =
      (((2 ^ L * √2)⁻¹ / Gamma ((L : ℝ) + 1 / 2 + 1) : ℝ) : ℂ) := by
  rw [cfEigenConst, cast_odd', show (1 : ℝ) - (L + 1 / 2 + 1) = -((L : ℝ) + 1 / 2) by ring,
    rpow_neg (by norm_num), rpow_add (by norm_num), rpow_natCast, ← Real.sqrt_eq_rpow]

/-- Even `m = 2L + 2`, `k ≡ i`: the eigenvalue on `φ_{2p,P}` is `b √(2/π) (k+i−1)‼/(k+m−3−i)‼`
times `(−1)ᵖ`. -/
theorem cfEigen_even_same {L i k : ℕ} (hL : 1 ≤ L) (a b : ℂ) (hi : i ≤ 2 * L)
    (h : k % 2 = i % 2) :
    cfEigenConst (2 * L + 2) * cfEigenEvenIdx (2 * L + 2) a b i k =
      b * ((√(2 / π) * (((k + i - 1)‼ : ℕ) : ℝ) / (((k + 2 * L - 1 - i)‼ : ℕ) : ℝ) : ℝ) : ℂ) := by
  rw [cfEigenEvenIdx_of_eq (by omega) a b (by omega) h, cfEigenConst_even, cast_even]
  have hr := gammaRatio_int_same (L := L) h (by omega)
  have hG : Gamma ((L : ℝ) + 1) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have key : (2 ^ L)⁻¹ / Gamma ((L : ℝ) + 1) * (√(2 / π) * Gamma ((L : ℝ) + 1) * 2 ^ i *
      Gamma (((k : ℝ) + i + 1) / 2) / Gamma (((k : ℝ) - i + 1) / 2 + L)) =
      √(2 / π) * (((k + i - 1)‼ : ℕ) : ℝ) / (((k + 2 * L - 1 - i)‼ : ℕ) : ℝ) := by
    rw [show √(2 / π) * Gamma ((L : ℝ) + 1) * 2 ^ i * Gamma (((k : ℝ) + i + 1) / 2) /
        Gamma (((k : ℝ) - i + 1) / 2 + L) = √(2 / π) * Gamma ((L : ℝ) + 1) *
        (2 ^ i * Gamma (((k : ℝ) + i + 1) / 2) / Gamma (((k : ℝ) - i + 1) / 2 + L)) by ring, hr]
    field_simp
  have keyC := congrArg (fun r : ℝ => (r : ℂ)) key
  linear_combination (norm := (push_cast; ring)) b * keyC

/-- Even `m = 2L + 2`, `k ≢ i`: `−a √(2/π) (k+i)‼/(k+m−2−i)‼`. -/
theorem cfEigen_even_diff {L i k : ℕ} (hL : 1 ≤ L) (a b : ℂ) (hi : i ≤ 2 * L)
    (h : k % 2 ≠ i % 2) :
    cfEigenConst (2 * L + 2) * cfEigenEvenIdx (2 * L + 2) a b i k =
      -a * ((√(2 / π) * (((k + i)‼ : ℕ) : ℝ) / (((k + 2 * L - i)‼ : ℕ) : ℝ) : ℝ) : ℂ) := by
  rw [cfEigenEvenIdx_of_ne (by omega) a b (by omega) h, cfEigenConst_even, cast_even]
  have hr := gammaRatio_int_diff (L := L) h (by omega)
  have hG : Gamma ((L : ℝ) + 1) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have key : (2 ^ L)⁻¹ / Gamma ((L : ℝ) + 1) * (√(2 / π) * Gamma ((L : ℝ) + 1) * 2 ^ i *
      Gamma (((k : ℝ) + i) / 2 + 1) / Gamma (((k : ℝ) - i) / 2 + L + 1)) =
      √(2 / π) * (((k + i)‼ : ℕ) : ℝ) / (((k + 2 * L - i)‼ : ℕ) : ℝ) := by
    rw [show √(2 / π) * Gamma ((L : ℝ) + 1) * 2 ^ i * Gamma (((k : ℝ) + i) / 2 + 1) /
        Gamma (((k : ℝ) - i) / 2 + L + 1) = √(2 / π) * Gamma ((L : ℝ) + 1) *
        (2 ^ i * Gamma (((k : ℝ) + i) / 2 + 1) / Gamma (((k : ℝ) - i) / 2 + L + 1)) by ring, hr]
    field_simp
  have keyC := congrArg (fun r : ℝ => (r : ℂ)) key
  linear_combination (norm := (push_cast; ring)) -a * keyC

/-- Even `m = 2L + 2`, `k + 1 ≡ i`: the eigenvalue on `φ_{2p+1,P}` is
`b √(2/π) (k+i)‼/(k+m−2−i)‼` times `(−1)ᵖ`. -/
theorem cfEigen_even_odd_same {L i k : ℕ} (hL : 1 ≤ L) (a b : ℂ) (hi : i ≤ 2 * L)
    (h : (k + 1) % 2 = i % 2) :
    cfEigenConst (2 * L + 2) * cfEigenOddIdx (2 * L + 2) a b i k =
      b * ((√(2 / π) * (((k + i)‼ : ℕ) : ℝ) / (((k + 2 * L - i)‼ : ℕ) : ℝ) : ℝ) : ℂ) := by
  rw [cfEigenOddIdx_of_eq (by omega) a b (by omega) h, cfEigenConst_even, cast_even]
  have hr := gammaRatio_int_diff (L := L) (k := k) (i := i) (by omega) (by omega)
  have hG : Gamma ((L : ℝ) + 1) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have key : (2 ^ L)⁻¹ / Gamma ((L : ℝ) + 1) * (√(2 / π) * Gamma ((L : ℝ) + 1) * 2 ^ i *
      Gamma (((k : ℝ) + 1 + i + 1) / 2) / Gamma (((k : ℝ) + 1 - i + 1) / 2 + L)) =
      √(2 / π) * (((k + i)‼ : ℕ) : ℝ) / (((k + 2 * L - i)‼ : ℕ) : ℝ) := by
    rw [show √(2 / π) * Gamma ((L : ℝ) + 1) * 2 ^ i * Gamma (((k : ℝ) + 1 + i + 1) / 2) /
        Gamma (((k : ℝ) + 1 - i + 1) / 2 + L) = √(2 / π) * Gamma ((L : ℝ) + 1) *
        (2 ^ i * Gamma (((k : ℝ) + i) / 2 + 1) / Gamma (((k : ℝ) - i) / 2 + L + 1)) by
          ring_nf, hr]
    field_simp
  have keyC := congrArg (fun r : ℝ => (r : ℂ)) key
  linear_combination (norm := (push_cast; ring)) b * keyC

/-- Even `m = 2L + 2`, `k + 1 ≢ i`: `a √(2/π) (k+i−1)‼/(k+m−3−i)‼`. -/
theorem cfEigen_even_odd_diff {L i k : ℕ} (hL : 1 ≤ L) (a b : ℂ) (hi : i ≤ 2 * L)
    (h : (k + 1) % 2 ≠ i % 2) :
    cfEigenConst (2 * L + 2) * cfEigenOddIdx (2 * L + 2) a b i k =
      a * ((√(2 / π) * (((k + i - 1)‼ : ℕ) : ℝ) / (((k + 2 * L - 1 - i)‼ : ℕ) : ℝ) : ℝ) : ℂ) := by
  rw [cfEigenOddIdx_of_ne (by omega) a b (by omega) h, cfEigenConst_even, cast_even]
  have hr := gammaRatio_int_same (L := L) (k := k) (i := i) (by omega) (by omega)
  have hG : Gamma ((L : ℝ) + 1) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have key : (2 ^ L)⁻¹ / Gamma ((L : ℝ) + 1) * (√(2 / π) * Gamma ((L : ℝ) + 1) * 2 ^ i *
      Gamma (((k : ℝ) + 1 + i) / 2) / Gamma (((k : ℝ) + 1 - i) / 2 + L)) =
      √(2 / π) * (((k + i - 1)‼ : ℕ) : ℝ) / (((k + 2 * L - 1 - i)‼ : ℕ) : ℝ) := by
    rw [show √(2 / π) * Gamma ((L : ℝ) + 1) * 2 ^ i * Gamma (((k : ℝ) + 1 + i) / 2) /
        Gamma (((k : ℝ) + 1 - i) / 2 + L) = √(2 / π) * Gamma ((L : ℝ) + 1) *
        (2 ^ i * Gamma (((k : ℝ) + i + 1) / 2) / Gamma (((k : ℝ) - i + 1) / 2 + L)) by
          ring_nf, hr]
    field_simp
  have keyC := congrArg (fun r : ℝ => (r : ℂ)) key
  linear_combination (norm := (push_cast; ring)) a * keyC

/-- Odd `m = 2L + 3`, `k ≡ i`: `b (k+i−1)‼/(k+m−3−i)‼`. -/
theorem cfEigen_odd_same {L i k : ℕ} (a b : ℂ) (hi : i ≤ 2 * L + 1) (h : k % 2 = i % 2) :
    cfEigenConst (2 * L + 3) * cfEigenEvenIdx (2 * L + 3) a b i k =
      b * (((((k + i - 1)‼ : ℕ) : ℝ) / (((k + 2 * L - i)‼ : ℕ) : ℝ) : ℝ) : ℂ) := by
  rw [cfEigenEvenIdx_of_eq (by omega) a b (by omega) h, cfEigenConst_odd, cast_odd]
  have hr := gammaRatio_half_same (L := L) h (by omega)
  have hG : Gamma ((L : ℝ) + 1 / 2 + 1) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hs : √(2 / π) * √π = √2 := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
  have h2 : √(2 : ℝ) ≠ 0 := by positivity
  have key : (2 ^ L * √2)⁻¹ / Gamma ((L : ℝ) + 1 / 2 + 1) * (√(2 / π) *
      Gamma ((L : ℝ) + 1 / 2 + 1) * 2 ^ i * Gamma (((k : ℝ) + i + 1) / 2) /
        Gamma (((k : ℝ) - i + 1) / 2 + (L + 1 / 2))) =
      (((k + i - 1)‼ : ℕ) : ℝ) / (((k + 2 * L - i)‼ : ℕ) : ℝ) := by
    rw [show √(2 / π) * Gamma ((L : ℝ) + 1 / 2 + 1) * 2 ^ i * Gamma (((k : ℝ) + i + 1) / 2) /
        Gamma (((k : ℝ) - i + 1) / 2 + (L + 1 / 2)) = √(2 / π) * Gamma ((L : ℝ) + 1 / 2 + 1) *
        (2 ^ i * Gamma (((k : ℝ) + i + 1) / 2) / Gamma (((k : ℝ) - i + 1) / 2 + (L + 1 / 2))) by
          ring, hr]
    field_simp
    linear_combination hs
  have keyC := congrArg (fun r : ℝ => (r : ℂ)) key
  linear_combination (norm := (push_cast; ring)) b * keyC

/-- Odd `m = 2L + 3`, `k ≢ i`: `−a (k+i)‼/(k+m−2−i)‼`. -/
theorem cfEigen_odd_diff {L i k : ℕ} (a b : ℂ) (hi : i ≤ 2 * L + 1) (h : k % 2 ≠ i % 2) :
    cfEigenConst (2 * L + 3) * cfEigenEvenIdx (2 * L + 3) a b i k =
      -a * (((((k + i)‼ : ℕ) : ℝ) / (((k + 2 * L + 1 - i)‼ : ℕ) : ℝ) : ℝ) : ℂ) := by
  rw [cfEigenEvenIdx_of_ne (by omega) a b (by omega) h, cfEigenConst_odd, cast_odd]
  have hr := gammaRatio_half_diff (L := L) h (by omega)
  have hG : Gamma ((L : ℝ) + 1 / 2 + 1) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hs : √(2 / π) * √π = √2 := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
  have h2 : √(2 : ℝ) ≠ 0 := by positivity
  have key : (2 ^ L * √2)⁻¹ / Gamma ((L : ℝ) + 1 / 2 + 1) * (√(2 / π) *
      Gamma ((L : ℝ) + 1 / 2 + 1) * 2 ^ i * Gamma (((k : ℝ) + i) / 2 + 1) /
        Gamma (((k : ℝ) - i) / 2 + (L + 1 / 2) + 1)) =
      (((k + i)‼ : ℕ) : ℝ) / (((k + 2 * L + 1 - i)‼ : ℕ) : ℝ) := by
    rw [show √(2 / π) * Gamma ((L : ℝ) + 1 / 2 + 1) * 2 ^ i * Gamma (((k : ℝ) + i) / 2 + 1) /
        Gamma (((k : ℝ) - i) / 2 + (L + 1 / 2) + 1) = √(2 / π) * Gamma ((L : ℝ) + 1 / 2 + 1) *
        (2 ^ i * Gamma (((k : ℝ) + i) / 2 + 1) / Gamma (((k : ℝ) - i) / 2 + (L + 1 / 2) + 1)) by
          ring, hr]
    field_simp
    linear_combination hs
  have keyC := congrArg (fun r : ℝ => (r : ℂ)) key
  linear_combination (norm := (push_cast; ring)) -a * keyC

/-- Odd `m = 2L + 3`, `k + 1 ≡ i`: `b (k+i)‼/(k+m−2−i)‼`. -/
theorem cfEigen_odd_odd_same {L i k : ℕ} (a b : ℂ) (hi : i ≤ 2 * L + 1)
    (h : (k + 1) % 2 = i % 2) :
    cfEigenConst (2 * L + 3) * cfEigenOddIdx (2 * L + 3) a b i k =
      b * (((((k + i)‼ : ℕ) : ℝ) / (((k + 2 * L + 1 - i)‼ : ℕ) : ℝ) : ℝ) : ℂ) := by
  rw [cfEigenOddIdx_of_eq (by omega) a b (by omega) h, cfEigenConst_odd, cast_odd]
  have hr := gammaRatio_half_diff (L := L) (k := k) (i := i) (by omega) (by omega)
  have hG : Gamma ((L : ℝ) + 1 / 2 + 1) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hs : √(2 / π) * √π = √2 := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
  have h2 : √(2 : ℝ) ≠ 0 := by positivity
  have key : (2 ^ L * √2)⁻¹ / Gamma ((L : ℝ) + 1 / 2 + 1) * (√(2 / π) *
      Gamma ((L : ℝ) + 1 / 2 + 1) * 2 ^ i * Gamma (((k : ℝ) + 1 + i + 1) / 2) /
        Gamma (((k : ℝ) + 1 - i + 1) / 2 + (L + 1 / 2))) =
      (((k + i)‼ : ℕ) : ℝ) / (((k + 2 * L + 1 - i)‼ : ℕ) : ℝ) := by
    rw [show √(2 / π) * Gamma ((L : ℝ) + 1 / 2 + 1) * 2 ^ i * Gamma (((k : ℝ) + 1 + i + 1) / 2) /
        Gamma (((k : ℝ) + 1 - i + 1) / 2 + (L + 1 / 2)) = √(2 / π) *
        Gamma ((L : ℝ) + 1 / 2 + 1) * (2 ^ i * Gamma (((k : ℝ) + i) / 2 + 1) /
          Gamma (((k : ℝ) - i) / 2 + (L + 1 / 2) + 1)) by ring_nf, hr]
    field_simp
    linear_combination hs
  have keyC := congrArg (fun r : ℝ => (r : ℂ)) key
  linear_combination (norm := (push_cast; ring)) b * keyC

/-- Odd `m = 2L + 3`, `k + 1 ≢ i`: `a (k+i−1)‼/(k+m−3−i)‼`. -/
theorem cfEigen_odd_odd_diff {L i k : ℕ} (a b : ℂ) (hi : i ≤ 2 * L + 1)
    (h : (k + 1) % 2 ≠ i % 2) :
    cfEigenConst (2 * L + 3) * cfEigenOddIdx (2 * L + 3) a b i k =
      a * (((((k + i - 1)‼ : ℕ) : ℝ) / (((k + 2 * L - i)‼ : ℕ) : ℝ) : ℝ) : ℂ) := by
  rw [cfEigenOddIdx_of_ne (by omega) a b (by omega) h, cfEigenConst_odd, cast_odd]
  have hr := gammaRatio_half_same (L := L) (k := k) (i := i) (by omega) (by omega)
  have hG : Gamma ((L : ℝ) + 1 / 2 + 1) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hs : √(2 / π) * √π = √2 := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
  have h2 : √(2 : ℝ) ≠ 0 := by positivity
  have key : (2 ^ L * √2)⁻¹ / Gamma ((L : ℝ) + 1 / 2 + 1) * (√(2 / π) *
      Gamma ((L : ℝ) + 1 / 2 + 1) * 2 ^ i * Gamma (((k : ℝ) + 1 + i) / 2) /
        Gamma (((k : ℝ) + 1 - i) / 2 + (L + 1 / 2))) =
      (((k + i - 1)‼ : ℕ) : ℝ) / (((k + 2 * L - i)‼ : ℕ) : ℝ) := by
    rw [show √(2 / π) * Gamma ((L : ℝ) + 1 / 2 + 1) * 2 ^ i * Gamma (((k : ℝ) + 1 + i) / 2) /
        Gamma (((k : ℝ) + 1 - i) / 2 + (L + 1 / 2)) = √(2 / π) *
        Gamma ((L : ℝ) + 1 / 2 + 1) * (2 ^ i * Gamma (((k : ℝ) + i + 1) / 2) /
          Gamma (((k : ℝ) - i + 1) / 2 + (L + 1 / 2))) by ring_nf, hr]
    field_simp
    linear_combination hs
  have keyC := congrArg (fun r : ℝ => (r : ℂ)) key
  linear_combination (norm := (push_cast; ring)) a * keyC

/-! ## Theorem 4.3: even `m` -/

private theorem sqrt_pi_half_mul_sqrt : ((√(π / 2) : ℝ) : ℂ) * ((√(2 / π) : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
  rw [show π / 2 * (2 / π) = 1 by field_simp]; simp

private theorem neg_one_pow_add_even {X i : ℕ} (hi : Even i) :
    ((-1 : ℂ)) ^ (X + i) = (-1) ^ X := by
  rw [pow_add, hi.neg_one_pow, mul_one]

private theorem neg_one_pow_add_odd {X i : ℕ} (hi : Odd i) :
    ((-1 : ℂ)) ^ (X + i) = -(-1) ^ X := by
  rw [pow_add, hi.neg_one_pow, mul_neg_one]

/-- **[DBDS11, Theorem 4.3], Case 1 a)**: even `m ≥ 4`, even `i ≤ m − 2`, even `k`:
`F^i_{+,m}[ψ_{2p}] = (−1)^{m/2} (k+i−1)‼/(k−i+m−3)‼ (−1)ᵖ ψ_{2p}` and
`F^i_{+,m}[ψ_{2p+1}] = (k+i−1)‼/(k+m−i−3)‼ (−1)ᵖ ψ_{2p+1}`. -/
theorem cfClassKernelEven_spectrum_even_even (hme : Even m) (hm4 : 4 ≤ m) {i k : ℕ}
    (hi : Even i) (him : i ≤ m - 2) (hk : Even k) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) :
    cfClassTransform m (cfClassKernelEven m i) (cliffordHermiteFunction m (2 * p) P) =
        (fun y => ((-1) ^ (m / 2) * (((k + i - 1)‼ : ℕ) : ℂ) / (((k + m - 3 - i)‼ : ℕ) : ℂ) *
          (-1) ^ p) • cliffordHermiteFunction m (2 * p) P y) ∧
      cfClassTransform m (cfClassKernelEven m i) (cliffordHermiteFunction m (2 * p + 1) P) =
        fun y => ((((k + i - 1)‼ : ℕ) : ℂ) / (((k + m - i - 3)‼ : ℕ) : ℂ) * (-1) ^ p) •
          cliffordHermiteFunction m (2 * p + 1) P y := by
  obtain ⟨L, rfl⟩ : ∃ L, m = 2 * L + 2 := ⟨m / 2 - 1, by obtain ⟨r, hr⟩ := hme; omega⟩
  have hL : 1 ≤ L := by omega
  refine ⟨?_, ?_⟩
  · rw [cfClassKernelEven, cfClassTransform_cliffordHermiteFunction_two_mul (by omega) _ _ him hP p,
      cfEigen_even_same hL _ _ (by omega) (by obtain ⟨r, hr⟩ := hi; obtain ⟨s, hs⟩ := hk; omega)]
    funext y; congr 1
    rw [show k + 2 * L - 1 - i = k + (2 * L + 2) - 3 - i by omega]
    push_cast
    rw [neg_one_pow_add_even hi]
    linear_combination ((-1 : ℂ) ^ ((2 * L + 2) / 2) * (((k + i - 1)‼ : ℕ) : ℂ) /
      (((k + (2 * L + 2) - 3 - i)‼ : ℕ) : ℂ) * (-1) ^ p) * sqrt_pi_half_mul_sqrt
  · rw [cfClassKernelEven, cfClassTransform_cliffordHermiteFunction_two_mul_add_one (by omega) _ _
      him hP p, cfEigen_even_odd_diff hL _ _ (by omega)
        (by obtain ⟨r, hr⟩ := hi; obtain ⟨s, hs⟩ := hk; omega)]
    funext y; congr 1
    rw [show k + 2 * L - 1 - i = k + (2 * L + 2) - i - 3 by omega]
    push_cast
    linear_combination ((((k + i - 1)‼ : ℕ) : ℂ) / (((k + (2 * L + 2) - i - 3)‼ : ℕ) : ℂ) *
      (-1) ^ p) * sqrt_pi_half_mul_sqrt

/-- **[DBDS11, Theorem 4.3], Case 1 b)**: even `m ≥ 4`, even `i ≤ m − 2`, odd `k`:
`F^i_{+,m}[ψ_{2p}] = (k+i)‼/(k+m−i−2)‼ (−1)^{p+1} ψ_{2p}` and
`F^i_{+,m}[ψ_{2p+1}] = (−1)^{m/2} (k+i)‼/(k−i+m−2)‼ (−1)ᵖ ψ_{2p+1}`. -/
theorem cfClassKernelEven_spectrum_even_odd (hme : Even m) (hm4 : 4 ≤ m) {i k : ℕ}
    (hi : Even i) (him : i ≤ m - 2) (hk : Odd k) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) :
    cfClassTransform m (cfClassKernelEven m i) (cliffordHermiteFunction m (2 * p) P) =
        (fun y => ((((k + i)‼ : ℕ) : ℂ) / (((k + m - i - 2)‼ : ℕ) : ℂ) * (-1) ^ (p + 1)) •
          cliffordHermiteFunction m (2 * p) P y) ∧
      cfClassTransform m (cfClassKernelEven m i) (cliffordHermiteFunction m (2 * p + 1) P) =
        fun y => ((-1) ^ (m / 2) * (((k + i)‼ : ℕ) : ℂ) / (((k + m - 2 - i)‼ : ℕ) : ℂ) *
          (-1) ^ p) • cliffordHermiteFunction m (2 * p + 1) P y := by
  obtain ⟨L, rfl⟩ : ∃ L, m = 2 * L + 2 := ⟨m / 2 - 1, by obtain ⟨r, hr⟩ := hme; omega⟩
  have hL : 1 ≤ L := by omega
  refine ⟨?_, ?_⟩
  · rw [cfClassKernelEven, cfClassTransform_cliffordHermiteFunction_two_mul (by omega) _ _ him hP p,
      cfEigen_even_diff hL _ _ (by omega) (by obtain ⟨r, hr⟩ := hi; obtain ⟨s, hs⟩ := hk; omega)]
    funext y; congr 1
    rw [show k + 2 * L - i = k + (2 * L + 2) - i - 2 by omega]
    push_cast
    linear_combination (-((((k + i)‼ : ℕ) : ℂ) / (((k + (2 * L + 2) - i - 2)‼ : ℕ) : ℂ) *
      (-1) ^ p)) * sqrt_pi_half_mul_sqrt
  · rw [cfClassKernelEven, cfClassTransform_cliffordHermiteFunction_two_mul_add_one (by omega) _ _
      him hP p, cfEigen_even_odd_same hL _ _ (by omega)
        (by obtain ⟨r, hr⟩ := hi; obtain ⟨s, hs⟩ := hk; omega)]
    funext y; congr 1
    rw [show k + 2 * L - i = k + (2 * L + 2) - 2 - i by omega]
    push_cast
    rw [neg_one_pow_add_even hi]
    linear_combination ((-1 : ℂ) ^ ((2 * L + 2) / 2) * (((k + i)‼ : ℕ) : ℂ) /
      (((k + (2 * L + 2) - 2 - i)‼ : ℕ) : ℂ) * (-1) ^ p) * sqrt_pi_half_mul_sqrt

/-- **[DBDS11, Theorem 4.3], Case 2 a)**: even `m ≥ 4`, odd `i ≤ m − 3`, even `k`:
`F^i_{+,m}[ψ_{2p}] = (k+i)‼/(k+m−i−2)‼ (−1)^{p+1} ψ_{2p}` and
`F^i_{+,m}[ψ_{2p+1}] = (−1)^{m/2} (k+i)‼/(k+m−i−2)‼ (−1)^{p+1} ψ_{2p+1}`. -/
theorem cfClassKernelEven_spectrum_odd_even (hme : Even m) (hm4 : 4 ≤ m) {i k : ℕ}
    (hi : Odd i) (him : i ≤ m - 3) (hk : Even k) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) :
    cfClassTransform m (cfClassKernelEven m i) (cliffordHermiteFunction m (2 * p) P) =
        (fun y => ((((k + i)‼ : ℕ) : ℂ) / (((k + m - i - 2)‼ : ℕ) : ℂ) * (-1) ^ (p + 1)) •
          cliffordHermiteFunction m (2 * p) P y) ∧
      cfClassTransform m (cfClassKernelEven m i) (cliffordHermiteFunction m (2 * p + 1) P) =
        fun y => ((-1) ^ (m / 2) * (((k + i)‼ : ℕ) : ℂ) / (((k + m - i - 2)‼ : ℕ) : ℂ) *
          (-1) ^ (p + 1)) • cliffordHermiteFunction m (2 * p + 1) P y := by
  obtain ⟨L, rfl⟩ : ∃ L, m = 2 * L + 2 := ⟨m / 2 - 1, by obtain ⟨r, hr⟩ := hme; omega⟩
  have hL : 1 ≤ L := by omega
  refine ⟨?_, ?_⟩
  · rw [cfClassKernelEven, cfClassTransform_cliffordHermiteFunction_two_mul (by omega) _ _
      (by omega) hP p, cfEigen_even_diff hL _ _ (by omega)
        (by obtain ⟨r, hr⟩ := hi; obtain ⟨s, hs⟩ := hk; omega)]
    funext y; congr 1
    rw [show k + 2 * L - i = k + (2 * L + 2) - i - 2 by omega]
    push_cast
    linear_combination (-((((k + i)‼ : ℕ) : ℂ) / (((k + (2 * L + 2) - i - 2)‼ : ℕ) : ℂ) *
      (-1) ^ p)) * sqrt_pi_half_mul_sqrt
  · rw [cfClassKernelEven, cfClassTransform_cliffordHermiteFunction_two_mul_add_one (by omega) _ _
      (by omega) hP p, cfEigen_even_odd_same hL _ _ (by omega)
        (by obtain ⟨r, hr⟩ := hi; obtain ⟨s, hs⟩ := hk; omega)]
    funext y; congr 1
    rw [show k + 2 * L - i = k + (2 * L + 2) - i - 2 by omega]
    push_cast
    rw [neg_one_pow_add_odd hi]
    linear_combination (-((-1 : ℂ) ^ ((2 * L + 2) / 2) * (((k + i)‼ : ℕ) : ℂ) /
      (((k + (2 * L + 2) - i - 2)‼ : ℕ) : ℂ) * (-1) ^ p)) * sqrt_pi_half_mul_sqrt

/-- **[DBDS11, Theorem 4.3], Case 2 b)**: even `m ≥ 4`, odd `i ≤ m − 3`, odd `k`:
`F^i_{+,m}[ψ_{2p}] = (−1)^{m/2} (k+i−1)‼/(k+m−i−3)‼ (−1)^{p+1} ψ_{2p}` and
`F^i_{+,m}[ψ_{2p+1}] = (k+i−1)‼/(k+m−i−3)‼ (−1)ᵖ ψ_{2p+1}`. -/
theorem cfClassKernelEven_spectrum_odd_odd (hme : Even m) (hm4 : 4 ≤ m) {i k : ℕ}
    (hi : Odd i) (him : i ≤ m - 3) (hk : Odd k) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) :
    cfClassTransform m (cfClassKernelEven m i) (cliffordHermiteFunction m (2 * p) P) =
        (fun y => ((-1) ^ (m / 2) * (((k + i - 1)‼ : ℕ) : ℂ) / (((k + m - i - 3)‼ : ℕ) : ℂ) *
          (-1) ^ (p + 1)) • cliffordHermiteFunction m (2 * p) P y) ∧
      cfClassTransform m (cfClassKernelEven m i) (cliffordHermiteFunction m (2 * p + 1) P) =
        fun y => ((((k + i - 1)‼ : ℕ) : ℂ) / (((k + m - i - 3)‼ : ℕ) : ℂ) * (-1) ^ p) •
          cliffordHermiteFunction m (2 * p + 1) P y := by
  obtain ⟨L, rfl⟩ : ∃ L, m = 2 * L + 2 := ⟨m / 2 - 1, by obtain ⟨r, hr⟩ := hme; omega⟩
  have hL : 1 ≤ L := by omega
  refine ⟨?_, ?_⟩
  · rw [cfClassKernelEven, cfClassTransform_cliffordHermiteFunction_two_mul (by omega) _ _
      (by omega) hP p, cfEigen_even_same hL _ _ (by omega)
        (by obtain ⟨r, hr⟩ := hi; obtain ⟨s, hs⟩ := hk; omega)]
    funext y; congr 1
    rw [show k + 2 * L - 1 - i = k + (2 * L + 2) - i - 3 by omega]
    push_cast
    rw [neg_one_pow_add_odd hi]
    linear_combination (-((-1 : ℂ) ^ ((2 * L + 2) / 2) * (((k + i - 1)‼ : ℕ) : ℂ) /
      (((k + (2 * L + 2) - i - 3)‼ : ℕ) : ℂ) * (-1) ^ p)) * sqrt_pi_half_mul_sqrt
  · rw [cfClassKernelEven, cfClassTransform_cliffordHermiteFunction_two_mul_add_one (by omega) _ _
      (by omega) hP p, cfEigen_even_odd_diff hL _ _ (by omega)
        (by obtain ⟨r, hr⟩ := hi; obtain ⟨s, hs⟩ := hk; omega)]
    funext y; congr 1
    rw [show k + 2 * L - 1 - i = k + (2 * L + 2) - i - 3 by omega]
    push_cast
    linear_combination ((((k + i - 1)‼ : ℕ) : ℂ) / (((k + (2 * L + 2) - i - 3)‼ : ℕ) : ℂ) *
      (-1) ^ p) * sqrt_pi_half_mul_sqrt

/-! ## Theorem 5.4: odd `m` -/

/-- **[DBDS11, Theorem 5.4], Case 1 a)**: odd `m ≥ 3`, even `i ≤ m − 3`, even `k`:
`F^i_{+,m}[ψ_{2p}] = I ē_i (−1)^{(m+1)/2} (k+i−1)‼/(k−i+m−3)‼ (−1)ᵖ ψ_{2p}` and
`F^i_{+,m}[ψ_{2p+1}] = e_i (k+i−1)‼/(k+m−i−3)‼ (−1)ᵖ ψ_{2p+1}`. -/
theorem cfClassKernelOdd_spectrum_even_even (hmo : Odd m) (hm3 : 3 ≤ m) {i k : ℕ}
    (hi : Even i) (him : i ≤ m - 3) (hk : Even k) (e : ℂ) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) :
    cfClassTransform m (cfClassKernelOdd m i e) (cliffordHermiteFunction m (2 * p) P) =
        (fun y => (Complex.I * conj e * (-1) ^ ((m + 1) / 2) * (((k + i - 1)‼ : ℕ) : ℂ) /
          (((k + m - 3 - i)‼ : ℕ) : ℂ) * (-1) ^ p) • cliffordHermiteFunction m (2 * p) P y) ∧
      cfClassTransform m (cfClassKernelOdd m i e) (cliffordHermiteFunction m (2 * p + 1) P) =
        fun y => (e * (((k + i - 1)‼ : ℕ) : ℂ) / (((k + m - i - 3)‼ : ℕ) : ℂ) * (-1) ^ p) •
          cliffordHermiteFunction m (2 * p + 1) P y := by
  obtain ⟨L, rfl⟩ : ∃ L, m = 2 * L + 3 := ⟨m / 2 - 1, by obtain ⟨r, hr⟩ := hmo; omega⟩
  refine ⟨?_, ?_⟩
  · rw [cfClassKernelOdd, cfClassTransform_cliffordHermiteFunction_two_mul (by omega) _ _
      (by omega) hP p, cfEigen_odd_same _ _ (by omega)
        (by obtain ⟨r, hr⟩ := hi; obtain ⟨s, hs⟩ := hk; omega)]
    funext y; congr 1
    rw [show k + 2 * L - i = k + (2 * L + 3) - 3 - i by omega]
    push_cast
    rw [neg_one_pow_add_even hi]
    ring
  · rw [cfClassKernelOdd, cfClassTransform_cliffordHermiteFunction_two_mul_add_one (by omega) _ _
      (by omega) hP p, cfEigen_odd_odd_diff _ _ (by omega)
        (by obtain ⟨r, hr⟩ := hi; obtain ⟨s, hs⟩ := hk; omega)]
    funext y; congr 1
    rw [show k + 2 * L - i = k + (2 * L + 3) - i - 3 by omega]
    push_cast
    ring

/-- **[DBDS11, Theorem 5.4], Case 1 b)**: odd `m ≥ 3`, even `i ≤ m − 3`, odd `k`:
`F^i_{+,m}[ψ_{2p}] = e_i (k+i)‼/(k+m−i−2)‼ (−1)^{p+1} ψ_{2p}` and
`F^i_{+,m}[ψ_{2p+1}] = I ē_i (−1)^{(m+1)/2} (k+i)‼/(k−i+m−2)‼ (−1)ᵖ ψ_{2p+1}`. -/
theorem cfClassKernelOdd_spectrum_even_odd (hmo : Odd m) (hm3 : 3 ≤ m) {i k : ℕ}
    (hi : Even i) (him : i ≤ m - 3) (hk : Odd k) (e : ℂ) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) :
    cfClassTransform m (cfClassKernelOdd m i e) (cliffordHermiteFunction m (2 * p) P) =
        (fun y => (e * (((k + i)‼ : ℕ) : ℂ) / (((k + m - i - 2)‼ : ℕ) : ℂ) * (-1) ^ (p + 1)) •
          cliffordHermiteFunction m (2 * p) P y) ∧
      cfClassTransform m (cfClassKernelOdd m i e) (cliffordHermiteFunction m (2 * p + 1) P) =
        fun y => (Complex.I * conj e * (-1) ^ ((m + 1) / 2) * (((k + i)‼ : ℕ) : ℂ) /
          (((k + m - 2 - i)‼ : ℕ) : ℂ) * (-1) ^ p) • cliffordHermiteFunction m (2 * p + 1) P y := by
  obtain ⟨L, rfl⟩ : ∃ L, m = 2 * L + 3 := ⟨m / 2 - 1, by obtain ⟨r, hr⟩ := hmo; omega⟩
  refine ⟨?_, ?_⟩
  · rw [cfClassKernelOdd, cfClassTransform_cliffordHermiteFunction_two_mul (by omega) _ _
      (by omega) hP p, cfEigen_odd_diff _ _ (by omega)
        (by obtain ⟨r, hr⟩ := hi; obtain ⟨s, hs⟩ := hk; omega)]
    funext y; congr 1
    rw [show k + 2 * L + 1 - i = k + (2 * L + 3) - i - 2 by omega]
    push_cast
    ring
  · rw [cfClassKernelOdd, cfClassTransform_cliffordHermiteFunction_two_mul_add_one (by omega) _ _
      (by omega) hP p, cfEigen_odd_odd_same _ _ (by omega)
        (by obtain ⟨r, hr⟩ := hi; obtain ⟨s, hs⟩ := hk; omega)]
    funext y; congr 1
    rw [show k + 2 * L + 1 - i = k + (2 * L + 3) - 2 - i by omega]
    push_cast
    rw [neg_one_pow_add_even hi]
    ring

/-- **[DBDS11, Theorem 5.4], Case 2 a)**: odd `m ≥ 3`, odd `i ≤ m − 2`, even `k`:
`F^i_{+,m}[ψ_{2p}] = e_i (k+i)‼/(k+m−i−2)‼ (−1)^{p+1} ψ_{2p}` and
`F^i_{+,m}[ψ_{2p+1}] = I ē_i (−1)^{(m+1)/2} (k+i)‼/(k+m−i−2)‼ (−1)^{p+1} ψ_{2p+1}`. -/
theorem cfClassKernelOdd_spectrum_odd_even (hmo : Odd m) (hm3 : 3 ≤ m) {i k : ℕ}
    (hi : Odd i) (him : i ≤ m - 2) (hk : Even k) (e : ℂ) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) :
    cfClassTransform m (cfClassKernelOdd m i e) (cliffordHermiteFunction m (2 * p) P) =
        (fun y => (e * (((k + i)‼ : ℕ) : ℂ) / (((k + m - i - 2)‼ : ℕ) : ℂ) * (-1) ^ (p + 1)) •
          cliffordHermiteFunction m (2 * p) P y) ∧
      cfClassTransform m (cfClassKernelOdd m i e) (cliffordHermiteFunction m (2 * p + 1) P) =
        fun y => (Complex.I * conj e * (-1) ^ ((m + 1) / 2) * (((k + i)‼ : ℕ) : ℂ) /
          (((k + m - i - 2)‼ : ℕ) : ℂ) * (-1) ^ (p + 1)) •
            cliffordHermiteFunction m (2 * p + 1) P y := by
  obtain ⟨L, rfl⟩ : ∃ L, m = 2 * L + 3 := ⟨m / 2 - 1, by obtain ⟨r, hr⟩ := hmo; omega⟩
  refine ⟨?_, ?_⟩
  · rw [cfClassKernelOdd, cfClassTransform_cliffordHermiteFunction_two_mul (by omega) _ _
      (by omega) hP p, cfEigen_odd_diff _ _ (by omega)
        (by obtain ⟨r, hr⟩ := hi; obtain ⟨s, hs⟩ := hk; omega)]
    funext y; congr 1
    rw [show k + 2 * L + 1 - i = k + (2 * L + 3) - i - 2 by omega]
    push_cast
    ring
  · rw [cfClassKernelOdd, cfClassTransform_cliffordHermiteFunction_two_mul_add_one (by omega) _ _
      (by omega) hP p, cfEigen_odd_odd_same _ _ (by omega)
        (by obtain ⟨r, hr⟩ := hi; obtain ⟨s, hs⟩ := hk; omega)]
    funext y; congr 1
    rw [show k + 2 * L + 1 - i = k + (2 * L + 3) - i - 2 by omega]
    push_cast
    rw [neg_one_pow_add_odd hi]
    ring

/-- **[DBDS11, Theorem 5.4], Case 2 b)**: odd `m ≥ 3`, odd `i ≤ m − 2`, odd `k`:
`F^i_{+,m}[ψ_{2p}] = I ē_i (−1)^{(m+1)/2} (k−1+i)‼/(k+m−i−3)‼ (−1)^{p+1} ψ_{2p}` and
`F^i_{+,m}[ψ_{2p+1}] = e_i (k+i−1)‼/(k+m−i−3)‼ (−1)ᵖ ψ_{2p+1}`. -/
theorem cfClassKernelOdd_spectrum_odd_odd (hmo : Odd m) (hm3 : 3 ≤ m) {i k : ℕ}
    (hi : Odd i) (him : i ≤ m - 2) (hk : Odd k) (e : ℂ) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) :
    cfClassTransform m (cfClassKernelOdd m i e) (cliffordHermiteFunction m (2 * p) P) =
        (fun y => (Complex.I * conj e * (-1) ^ ((m + 1) / 2) * (((k - 1 + i)‼ : ℕ) : ℂ) /
          (((k + m - i - 3)‼ : ℕ) : ℂ) * (-1) ^ (p + 1)) •
            cliffordHermiteFunction m (2 * p) P y) ∧
      cfClassTransform m (cfClassKernelOdd m i e) (cliffordHermiteFunction m (2 * p + 1) P) =
        fun y => (e * (((k + i - 1)‼ : ℕ) : ℂ) / (((k + m - i - 3)‼ : ℕ) : ℂ) * (-1) ^ p) •
          cliffordHermiteFunction m (2 * p + 1) P y := by
  obtain ⟨L, rfl⟩ : ∃ L, m = 2 * L + 3 := ⟨m / 2 - 1, by obtain ⟨r, hr⟩ := hmo; omega⟩
  refine ⟨?_, ?_⟩
  · rw [cfClassKernelOdd, cfClassTransform_cliffordHermiteFunction_two_mul (by omega) _ _
      (by omega) hP p, cfEigen_odd_same _ _ (by omega)
        (by obtain ⟨r, hr⟩ := hi; obtain ⟨s, hs⟩ := hk; omega)]
    funext y; congr 1
    have hk1 := hk.pos
    rw [show k + i - 1 = k - 1 + i by omega,
      show k + 2 * L - i = k + (2 * L + 3) - i - 3 by omega]
    push_cast
    rw [neg_one_pow_add_odd hi]
    ring
  · rw [cfClassKernelOdd, cfClassTransform_cliffordHermiteFunction_two_mul_add_one (by omega) _ _
      (by omega) hP p, cfEigen_odd_odd_diff _ _ (by omega)
        (by obtain ⟨r, hr⟩ := hi; obtain ⟨s, hs⟩ := hk; omega)]
    funext y; congr 1
    rw [show k + 2 * L - i = k + (2 * L + 3) - i - 3 by omega]
    push_cast
    ring

end CliffordAnalysis

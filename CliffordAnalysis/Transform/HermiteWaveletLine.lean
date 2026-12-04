/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordWaveletNormalization
public import ClassicalAnalysis.Fourier.HermiteWavelet
public import ClassicalAnalysis.HalfSpace.UpperHalfPlaneLog

/-!
# The Hermite wavelets of the line as `ℂ₁`-valued Schwartz wavelets

The continuous wavelet transform on the real line of [BSch, §1.1] is the case `m = 1` of the
Clifford transform of `Transform/CliffordWaveletTransform.lean`, on `ℝ¹ = EuclideanSpace ℝ (Fin 1)`
with `ℂ₁`-valued signals (complex signals are the scalar ones).  The Hermite wavelet
`ψ_n(x) = e^{−x²/2} H_n(x)` of `ClassicalAnalysis/Fourier/HermiteWavelet.lean` enters as the
scalar Schwartz wavelet `x ↦ ψ_n(x₀) · 1` (`hermiteWaveletLine`), the Gaussian times the Clifford
polynomial `1 ⊗ H_n(y₀/√2)` (`gaussPoly`):

* `cliffordHat_hermiteWaveletLine` — its Fourier transform is `ψ̂_n(u₀) · 1`;
* `CliffordWaveletAdmissible.of_hat` — admissibility depends only on `ψ̂ ψ̂†` and `|ψ̂|`;
* `cliffordWaveletAdmissible_hermiteWaveletLine` — `ψ_n` is admissible with the constant
  `C = π (n − 1)!` of the Clifford–Hermite wavelet `ψ_n(x e₁)` for `m = 1`, `n ≥ 1`, whose `ψ̂ ψ̂†`
  and `|ψ̂|` are the same;
* `waveletAdmissibilityConst_hermiteWavelet_eq_two_mul` — the source's constant
  `C_n = ∫ |ψ̂_n(ξ)|²/|ξ| dξ = 2π (n − 1)!` is `2C`, so its Parseval formula, inversion formula and
  reproducing property, stated with `C_n`, fail (`not_forall_cliffordWaveletBracket_hermiteWaveletLine_printed`
  and its two companions).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Polynomial SchwartzMap FourierTransform
open scoped RealInnerProductSpace Nat

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-! ## Admissibility through the Fourier transform -/

section Transfer

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m

/-- **Admissibility depends only on `ψ̂ ψ̂†` and `|ψ̂|`**: if `ŵ ŵ† = ψ̂ ψ̂†` and `|ŵ| = |ψ̂|`, then `w`
is admissible with the constant of `ψ`. -/
theorem CliffordWaveletAdmissible.of_hat {ψ w : 𝓢(E, V)} {C : ℝ} (hψ : CliffordWaveletAdmissible ψ C)
    (hk : ∀ u, cliffordWaveletHatKernel w u = cliffordWaveletHatKernel ψ u)
    (hn : ∀ u, ‖cliffordHat w u‖ = ‖cliffordHat ψ u‖) : CliffordWaveletAdmissible w C := by
  have e : ∀ v, cliffordCoordMul (𝓕 w v) (cliffordDagger m (𝓕 w v)) =
      cliffordCoordMul (𝓕 ψ v) (cliffordDagger m (𝓕 ψ v)) := fun v => by
    rw [fourier_eq_cliffordHat, fourier_eq_cliffordHat]; exact hk _
  have e' : ∀ v, ‖𝓕 w v‖ = ‖𝓕 ψ v‖ := fun v => by
    rw [fourier_eq_cliffordHat, fourier_eq_cliffordHat]; exact hn _
  refine ⟨fun ξ hξ => ?_, fun ξ hξ => ?_, ?_⟩
  · simp_rw [e]; exact hψ.integral_eq ξ hξ
  · simp_rw [e']; exact hψ.integrableOn ξ hξ
  · simp_rw [e']; exact hψ.bounded

end Transfer

/-! ## The scalar Hermite wavelet on the line -/

local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "V₁" => CliffordCoordVec 1

/-- The Clifford polynomial `1 ⊗ H_n(y₀/√2)` on `ℝ¹`. -/
def hermiteLinePolynomial (n : ℕ) : CliffordPolynomial 1 :=
  CliffordPolynomial.tmul 1 (aeval (MvPolynomial.C (√2)⁻¹ * MvPolynomial.X 0) (hermite n))

/-- **The Hermite wavelet `ψ_n` of the line** as the scalar Schwartz wavelet `x ↦ ψ_n(x₀) · 1` of `ℂ₁`. -/
def hermiteWaveletLine (n : ℕ) : 𝓢(E₁, V₁) := gaussPoly 1 (hermiteLinePolynomial n)

theorem hermiteWaveletLine_apply (n : ℕ) (x : E₁) :
    hermiteWaveletLine n x = ((hermiteWavelet n (x 0) : ℝ) : ℂ) • cliffordC 1 1 := by
  rw [hermiteWaveletLine, gaussPoly_apply, hermiteLinePolynomial, cliffordPolynomialRealize_tmul,
    ClassicalAnalysis.norm_sq_line, map_smul, smul_smul, Complex.coe_smul, hermiteWavelet]
  congr 2
  have h : MvPolynomial.eval (fun j : Fin 1 => √2 * x j)
      (aeval (MvPolynomial.C (√2)⁻¹ * MvPolynomial.X 0) (hermite n)) = aeval (x 0) (hermite n) := by
    rw [aeval_def, Polynomial.hom_eval₂, aeval_def]
    congr 1
    · exact RingHom.ext_int _ _
    · simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      field_simp
  rw [h]

/-- `⟨x, u⟩ = x₀ u₀` on `ℝ¹`. -/
theorem inner_euclideanSpace_one (x u : E₁) : ⟪x, u⟫ = x 0 * u 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, mul_comm]

/-- `∫_{ℝ¹} F(x₀) dx = ∫_ℝ F`. -/
theorem integral_euclideanSpace_one {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (F : ℝ → G) :
    ∫ x : E₁, F (x 0) = ∫ t, F t := by
  have h := ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)).integral_comp' F
  exact h

/-- **`ψ̂_n` on the line**: the Fourier transform of `x ↦ ψ_n(x₀) · 1` is `u ↦ ψ̂_n(u₀) · 1`. -/
theorem cliffordHat_hermiteWaveletLine (n : ℕ) (u : E₁) :
    cliffordHat (hermiteWaveletLine n) u =
      waveletFourier (fun x => (hermiteWavelet n x : ℂ)) (u 0) • cliffordC 1 1 := by
  simp only [cliffordHat, hermiteWaveletLine_apply, smul_smul, inner_euclideanSpace_one]
  rw [integral_smul_const, waveletFourier,
    integral_euclideanSpace_one (fun t => Complex.exp (-(Complex.I * ((t * u 0 : ℝ) : ℂ))) *
      (hermiteWavelet n t : ℂ))]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only
  congr 2
  push_cast
  ring

theorem norm_euclideanSpace_one (u : E₁) : ‖u‖ = |u 0| := by
  rw [← Real.sqrt_sq (norm_nonneg u), ClassicalAnalysis.norm_sq_line, Real.sqrt_sq_eq_abs]

/-- `ψ̂_n(u₀) ψ̂_n(u₀)† = 2π |u|^{2n} e^{−|u|²}`, as for the Clifford–Hermite wavelet. -/
theorem cliffordWaveletHatKernel_hermiteWaveletLine (n : ℕ) (u : E₁) :
    cliffordWaveletHatKernel (hermiteWaveletLine n) u =
      cliffordWaveletHatKernel (cliffordHermiteWaveletC 1 n) u := by
  rw [cliffordWaveletHatKernel_cliffordHermiteWaveletC one_pos, cliffordWaveletHatKernel,
    cliffordHat_hermiteWaveletLine, cliffordDagger_smul, cliffordCoordMul_smul_left, cliffordCoordMul_smul_right,
    cliffordDagger_cliffordC, cliffordConj_one, cliffordCoordMul_cliffordC, one_mul, smul_smul,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.coe_smul,
    norm_sq_waveletFourier_hermiteWavelet, norm_euclideanSpace_one, pow_mul, pow_mul, sq_abs, pow_one]
  congr 1
  ring_nf

theorem norm_cliffordHat_hermiteWaveletLine (n : ℕ) (u : E₁) :
    ‖cliffordHat (hermiteWaveletLine n) u‖ = ‖cliffordHat (cliffordHermiteWaveletC 1 n) u‖ := by
  rw [norm_cliffordHat_cliffordHermiteWaveletC one_pos, cliffordHat_hermiteWaveletLine, norm_smul,
    norm_cliffordC_one, mul_one, norm_waveletFourier_hermiteWavelet, norm_euclideanSpace_one, sq_abs,
    show (2 * π) ^ (((1 : ℕ) : ℝ) / 2) = √(2 * π) by rw [Real.sqrt_eq_rpow]; norm_num]
  ring

/-- **The Hermite wavelets of the line are admissible** for `n ≥ 1`, with the constant
`C = π (n − 1)!` of the Clifford–Hermite wavelet for `m = 1`. -/
theorem cliffordWaveletAdmissible_hermiteWaveletLine {n : ℕ} (hn : 1 ≤ n) :
    CliffordWaveletAdmissible (hermiteWaveletLine n) (cliffordHermiteAdmissibility 1 n) :=
  (cliffordWaveletAdmissible_cliffordHermiteWaveletC one_pos hn).of_hat
    (cliffordWaveletHatKernel_hermiteWaveletLine n) (norm_cliffordHat_hermiteWaveletLine n)

/-- `C = π (n − 1)!` for `m = 1`, `n ≥ 1`. -/
theorem cliffordHermiteAdmissibility_one {n : ℕ} (hn : 1 ≤ n) :
    cliffordHermiteAdmissibility 1 n = π * (n - 1)! := by
  rw [cliffordHermiteAdmissibility_eq one_pos hn]; ring

/-- **The source's constant is twice the admissibility constant**:
`C_n = ∫ |ψ̂_n(ξ)|²/|ξ| dξ = 2π (n − 1)! = 2C`, `n ≥ 1`. -/
theorem waveletAdmissibilityConst_hermiteWavelet_eq_two_mul {n : ℕ} (hn : 1 ≤ n) :
    waveletAdmissibilityConst (fun x => (hermiteWavelet n x : ℂ)) = 2 * cliffordHermiteAdmissibility 1 n := by
  rw [waveletAdmissibilityConst_hermiteWavelet hn, cliffordHermiteAdmissibility_one hn]; ring

theorem waveletAdmissibilityConst_hermiteWavelet_ne {n : ℕ} (hn : 1 ≤ n) :
    waveletAdmissibilityConst (fun x => (hermiteWavelet n x : ℂ)) ≠ cliffordHermiteAdmissibility 1 n := by
  rw [waveletAdmissibilityConst_hermiteWavelet_eq_two_mul hn]
  have := cliffordHermiteAdmissibility_pos one_pos hn
  intro h; linarith

/-- **The Parseval formula with the source's constant `C_n` is false**, `n ≥ 1`:
`C_n^{−1} ∫∫ F_n(a, b)† G_n(a, b) da/a² db = ⟨f, g⟩` fails, the integral being `(C_n/2) ⟨f, g⟩`. -/
theorem not_forall_cliffordWaveletBracket_hermiteWaveletLine_printed {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∀ f g : 𝓢(E₁, V₁),
      cliffordWaveletBracket (waveletAdmissibilityConst fun x => (hermiteWavelet n x : ℂ))
        (cliffordWaveletTransform (hermiteWaveletLine n) f) (cliffordWaveletTransform (hermiteWaveletLine n) g) =
        ∫ x, cliffordPairingC 1 (f x) (g x) :=
  not_forall_cliffordWaveletBracket_eq_of_ne (m := 1) one_pos (cliffordWaveletAdmissible_hermiteWaveletLine hn)
    (cliffordHermiteAdmissibility_pos one_pos hn) (waveletAdmissibilityConst_hermiteWavelet_ne hn)

/-- **The inversion formula with the source's constant `C_n` is false**, `n ≥ 1`. -/
theorem not_forall_reconstruction_hermiteWaveletLine_printed {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∀ f g : 𝓢(E₁, V₁), (waveletAdmissibilityConst fun x => (hermiteWavelet n x : ℂ))⁻¹ •
        ∫ b, ∫ a in Set.Ioi (0 : ℝ), ((a ^ (1 + 1))⁻¹ : ℝ) •
          cliffordCoordMul (∫ x, cliffordCoordMul (cliffordDagger 1 (g x)) (cliffordWaveletFamily (hermiteWaveletLine n) a b x))
            (cliffordWaveletTransform (hermiteWaveletLine n) f a b) = ∫ x, cliffordPairingC 1 (g x) (f x) :=
  not_forall_cliffordWaveletReconstruction_of_ne (m := 1) one_pos (cliffordWaveletAdmissible_hermiteWaveletLine hn)
    (cliffordHermiteAdmissibility_pos one_pos hn) (waveletAdmissibilityConst_hermiteWavelet_ne hn)

/-- **The reproducing property with the source's constant `C_n` is false**, `n ≥ 1`. -/
theorem not_forall_reproducing_hermiteWaveletLine_printed {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∀ (f : 𝓢(E₁, V₁)) (a : ℝ), 0 < a → ∀ b : E₁, cliffordWaveletTransform (hermiteWaveletLine n) f a b =
      cliffordWaveletBracket (waveletAdmissibilityConst fun x => (hermiteWavelet n x : ℂ))
        (cliffordWaveletKernelFunction (hermiteWaveletLine n) a b) (cliffordWaveletTransform (hermiteWaveletLine n) f) :=
  not_forall_cliffordWaveletReproducing_of_ne (m := 1) one_pos (cliffordWaveletAdmissible_hermiteWaveletLine hn)
    (cliffordHermiteAdmissibility_pos one_pos hn) (waveletAdmissibilityConst_hermiteWavelet_ne hn)

end CliffordAnalysis

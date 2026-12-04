/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.SphericalMonogenicConvolution
public import ClassicalAnalysis.Fourier.UnitaryFourierDistFunction

/-!
# The Hilbert kernel under the normalized Fourier transform

With the Fourier transform normalized as `𝓕[f](ξ) = (2π)^{−m/2} ∫ e^{−i⟨x, ξ⟩} f(x) dV(x)`
([BDeSS09b, (2.6)]; `unitaryFourierDist` on tempered distributions):

* `isFunctionDist_unitaryFourierDist_hilbertFamily` — **the Hilbert kernel
  `(2/A_{m+1}) Pv x̄/|x|^{m+1}` has the transform `(2π)^{−m/2} iξ/|ξ|`** (read through `ℓ`), from
  `isFunctionDist_fourier_hilbertFamily` (`iξ/|ξ|` for mathlib's transform) and
  `isFunctionDist_unitaryFourierDist`, the symbol being homogeneous of degree `0`; the convolution
  theorem `𝓕[K ∗ f] = (2π)^{m/2} 𝓕[K] 𝓕[f]` then gives `𝓕[H f] = iη 𝓕[f]`;
* `not_forall_unitaryFourierDist_hilbertFamily_printed` — the printed
  `𝓕[(2/A_{m+1}) Pv x̄/|x|^{m+1}](ξ) = iξ/|ξ|` of [BDeSS09b, §2.5, p. 21] fails in that normalization:
  at `m = 1` the two differ by the factor `(2π)^{−1/2}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-- **`𝓕[(2/A_{m+1}) Pv x̄/|x|^{m+1}] = (2π)^{−m/2} iξ/|ξ|`** for the transform normalized by `(2π)^{−m/2}`,
read through `ℓ`. -/
theorem isFunctionDist_unitaryFourierDist_hilbertFamily (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsFunctionDist (unitaryFourierDist _ ℂ (hilbertFamily m ℓ))
      (fun ξ => (((2 * Real.pi) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
        (Complex.I * ((‖ξ‖ : ℂ) ^ (-1 : ℂ) * (ℓ (vecAt m ξ) : ℂ)))) := by
  have h := isFunctionDist_unitaryFourierDist (isFunctionDist_fourier_hilbertFamily hm ℓ)
  rw [finrank_euclideanSpace_fin] at h
  refine h.congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have hc : (0 : ℝ) < (2 * Real.pi)⁻¹ := by positivity
  simp only
  congr 2
  rw [norm_smul, Real.norm_of_nonneg hc.le, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hc.le (norm_nonneg ξ), vecAt, map_smul, map_smul, map_smul,
    smul_eq_mul, Complex.ofReal_mul, Complex.cpow_neg_one, Complex.ofReal_inv, inv_inv]
  have : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  field_simp
  rfl

/-- **The printed transform of the Hilbert kernel fails for the normalized transform**: with
`𝓕 = (2π)^{−m/2} ∫ e^{−i⟨x, ξ⟩}`, `𝓕[(2/A_{m+1}) Pv x̄/|x|^{m+1}](ξ) = iξ/|ξ|` is false; at `m = 1` the
transform is `(2π)^{−1/2} iξ/|ξ|` (`isFunctionDist_unitaryFourierDist_hilbertFamily`). -/
theorem not_forall_unitaryFourierDist_hilbertFamily_printed :
    ¬ ∀ m : ℕ, 0 < m → ∀ ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m),
      IsFunctionDist (unitaryFourierDist _ ℂ (hilbertFamily m ℓ))
        (fun ξ => Complex.I * ((‖ξ‖ : ℂ) ^ (-1 : ℂ) * (ℓ (vecAt m ξ) : ℂ))) := fun h => by
  set ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra 1) := (euclideanCliffordBasis 1).coord {0}
  have : Nontrivial (EuclideanSpace ℝ (Fin 1)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  have hae := (h 1 one_pos ℓ).ae_eq (isFunctionDist_unitaryFourierDist_hilbertFamily one_pos ℓ)
  obtain ⟨ξ, hξ, hξ0⟩ := (hae.and (MeasureTheory.Measure.ae_ne volume 0)).exists
  have hℓ : ℓ (vecAt 1 ξ) = ξ 0 := by
    rw [vecAt, ι_eq_sum_smul_generator, Fin.sum_univ_one, map_smul,
      ← euclideanCliffordBasis_singleton, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
    rfl
  have hξ0' : ξ 0 ≠ 0 := fun h0 => hξ0 (by ext i; fin_cases i; simpa using h0)
  have hpow : (‖ξ‖ : ℂ) ^ (-1 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h' => (norm_ne_zero_iff.2 hξ0) (by exact_mod_cast h'.1)
  have hx : ((ξ 0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hξ0'
  simp only [hℓ] at hξ
  have h1 : (((2 * Real.pi) ^ (-((1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    have hne : Complex.I * ((‖ξ‖ : ℂ) ^ (-1 : ℂ) * (ξ 0 : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (mul_ne_zero hpow hx)
    exact (mul_eq_right₀ hne).1 hξ.symm
  have h2 : (2 * Real.pi) ^ (-((1 : ℕ) : ℝ) / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by linarith [Real.two_le_pi]) (by norm_num)
  exact h2.ne (by exact_mod_cast h1)

end CliffordAnalysis

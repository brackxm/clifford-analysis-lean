/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Riesz.RieszSymbol

/-!
# The two forms of the Riesz kernel `R^{(α)}` for complex `α`

[DSS92, III.5.3, pp. 355–356]: `R^{(α)} = F(α) F⁻¹ρ^α + G(α) ∂ F⁻¹ρ^{α−1}`, with
`F⁻¹ρ^α = 2^α π^{−m/2} Γ((α + m)/2)/Γ(−α/2) |x|^{−α−m}`, and
`∂|x|^{1−α−m} = −(m + α − 1)|x|^{−α−m} x/|x|` give
`R^{(α)}(x) = 2^α π^{−m/2} |x|^{−α−m} [F(α)Γ((m+α)/2)/Γ(−α/2) − G(α)Γ((m+α+1)/2)/Γ((1−α)/2) x/|x|]`.
`Harmonic/Riesz/RieszSymbol.lean` proves the agreement of the two forms for real `α`, where `|x|^s` is
real and the real Dirac operator applies; here `α` is complex, `|x|^{1−α−m}` complex-valued, and
the Dirac operator acts on complex-valued functions into `ℂ ⊗ Cl_{0,m}`.

* `complexScalarDirac` — `∂f = ∑_i ∂_i f ⊗ e_i` for `f : ℝ^m → ℂ`.
* `hasFDerivAt_euclideanNormSq_sum` — the derivative of `|y|²`.
* `fderiv_rieszRadius_cpow_single` — `∂_i |x|^s = s |x|^{s−1} x_i/|x|`.
* `complexScalarDirac_rieszRadius_cpow` — **`∂|x|^s = s |x|^{s−1} |x|⁻¹ x`** at `x ≠ 0`.
* `cliffordRieszKernel_eq_complexScalarDirac` — **the two forms of `R^{(α)}` agree** at `x ≠ 0` for
  every
  complex `α ≠ 1 − m`:
  `R^{(α)}(x) = 2^α π^{−m/2} [F(α)Γ((m+α)/2)/Γ(−α/2) |x|^{−α−m} +
  G(α)Γ((m+α−1)/2)/(2Γ((1−α)/2)) ∂|x|^{1−α−m}]`.

## Deviations from the source

As in `Harmonic/Riesz/RieszSymbol.lean`, the inverse Fourier transforms giving the first form are not
formalized, and the Dirac derivative is taken pointwise at `x ≠ 0`; at `α = 1 − m` the coefficient
`Γ((m+α−1)/2)` has a pole, which the source passes by its Laurent convention.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real TensorProduct

namespace CliffordAnalysis

variable {n : ℕ}

/-- **The Dirac operator on complex-valued functions**: `∂f(x) = ∑_i ∂_i f(x) ⊗ e_i` in
`ℂ ⊗ Cl_{0,n}`. -/
def complexScalarDirac (f : EuclideanPoint n → ℂ) (x : EuclideanPoint n) :
    ℂ ⊗[ℝ] EuclideanCliffordAlgebra n :=
  ∑ i, fderiv ℝ f x (standardBasisVector i) •
    ((1 : ℂ) ⊗ₜ[ℝ] CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i))

/-- The derivative of `|y|²`. -/
theorem hasFDerivAt_euclideanNormSq_sum (x : EuclideanPoint n) :
    HasFDerivAt (euclideanNormSq (n := n))
      (∑ i, (2 • x i ^ (2 - 1)) • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin n => ℝ) i) x :=
  HasFDerivAt.fun_sum (A := fun i (y : EuclideanPoint n) => y i ^ 2) (u := Finset.univ)
    fun i _ => (hasFDerivAt_apply i x).pow 2

/-- **`∂_i |x|^s = s |x|^{s−1} x_i/|x|`** at `x ≠ 0`, `s` complex. -/
theorem fderiv_rieszRadius_cpow_single (s : ℂ) {x : EuclideanPoint n} (hx : x ≠ 0) (i : Fin n) :
    fderiv ℝ (fun y => rieszRadius y ^ s) x (standardBasisVector i) =
      s * rieszRadius x ^ (s - 1) * (rieszRadius x)⁻¹ * (x i : ℂ) := by
  have hpos : 0 < euclideanNormSq x :=
    lt_of_le_of_ne (euclideanNormSq_nonneg x) (euclideanNormSq_ne_zero hx).symm
  have hs : √(euclideanNormSq x) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hρ := (hasFDerivAt_euclideanNormSq_sum x).sqrt hpos.ne'
  have hpow : HasDerivAt (fun t : ℝ => (t : ℂ) ^ s)
      (s * ((√(euclideanNormSq x) : ℝ) : ℂ) ^ (s - 1)) (√(euclideanNormSq x)) :=
    (Complex.hasStrictDerivAt_cpow_const (Complex.ofReal_mem_slitPlane.2
      (Real.sqrt_pos.2 hpos))).hasDerivAt.comp_ofReal
  have h := hpow.hasFDerivAt.comp x hρ
  rw [show (fun y => rieszRadius y ^ s) =
    (fun t : ℝ => (t : ℂ) ^ s) ∘ fun y => √(euclideanNormSq y) from rfl, h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    _root_.smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
    standardBasisVector, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, rieszRadius,
    nsmul_eq_mul]
  have hs' : ((√(euclideanNormSq x) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  rw [Complex.real_smul]
  push_cast
  field_simp

/-- `∑_i x_i ⊗ e_i = 1 ⊗ x`. -/
theorem sum_coord_smul_tmul (x : EuclideanPoint n) :
    ∑ i, (x i : ℂ) •
        ((1 : ℂ) ⊗ₜ[ℝ] CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) =
      (1 : ℂ) ⊗ₜ[ℝ] CliffordAlgebra.ι (euclideanQuadraticForm n) x := by
  have hx : x = ∑ i, x i • standardBasisVector i := by
    simpa [standardBasisVector] using pi_eq_sum_univ' x
  conv_rhs => rw [hx]
  rw [map_sum, tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, tmul_smul]
  exact (algebraMap_smul ℂ (x i) _)

/-- **`∂|x|^s = s |x|^{s−1} |x|⁻¹ x`** at `x ≠ 0`, `s` complex. -/
theorem complexScalarDirac_rieszRadius_cpow (s : ℂ) {x : EuclideanPoint n} (hx : x ≠ 0) :
    complexScalarDirac (fun y => rieszRadius y ^ s) x =
      (s * rieszRadius x ^ (s - 1) * (rieszRadius x)⁻¹) •
        ((1 : ℂ) ⊗ₜ[ℝ] CliffordAlgebra.ι (euclideanQuadraticForm n) x) := by
  rw [complexScalarDirac, ← sum_coord_smul_tmul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_rieszRadius_cpow_single s hx, smul_smul]

/-- **The two forms of `R^{(α)}` agree for complex `α`** [DSS92, III.5.3, p. 356]: at `x ≠ 0`, for
`α ≠ 1 − n`, `R^{(α)}(x)` is
`2^α π^{−n/2} [F(α)Γ((n+α)/2)/Γ(−α/2) |x|^{−α−n} + G(α)Γ((n+α−1)/2)/(2Γ((1−α)/2)) ∂|x|^{1−α−n}]`.
-/
theorem cliffordRieszKernel_eq_complexScalarDirac (a b : ℤ) (α : ℂ) (hα : (n : ℂ) + α - 1 ≠ 0)
    {x : EuclideanPoint n} (hx : x ≠ 0) :
    cliffordRieszKernel a b α x =
      ((2 : ℂ) ^ α * (π : ℂ) ^ (-(n : ℂ) / 2)) •
        ((rieszF a b α * Complex.Gamma ((n + α) / 2) / Complex.Gamma (-α / 2) *
            rieszRadius x ^ (-α - n)) • 1 +
          (rieszG a b α * Complex.Gamma ((n + α - 1) / 2) /
              (2 * Complex.Gamma ((1 - α) / 2))) •
            complexScalarDirac (fun y => rieszRadius y ^ (1 - α - n)) x) := by
  have hγ := gamma_div_mul_cliffordRieszKernel (n := n) α hα
  rw [complexScalarDirac_rieszRadius_cpow _ hx, smul_smul,
    show 1 - α - (n : ℂ) - 1 = -α - n by ring]
  have hc : rieszG a b α * Complex.Gamma ((n + α - 1) / 2) / (2 * Complex.Gamma ((1 - α) / 2)) *
      ((1 - α - n) * rieszRadius x ^ (-α - n) * (rieszRadius x)⁻¹) =
      rieszRadius x ^ (-α - n) *
        -(rieszG a b α * Complex.Gamma ((n + α + 1) / 2) / Complex.Gamma ((1 - α) / 2) *
          (rieszRadius x)⁻¹) := by
    linear_combination (rieszG a b α * rieszRadius x ^ (-α - n) * (rieszRadius x)⁻¹) * hγ
  rw [hc, cliffordRieszKernel]
  module

@[deprecated (since := "2026-11-18")] alias rieszKernel_eq_complexScalarDirac :=
  cliffordRieszKernel_eq_complexScalarDirac

end CliffordAnalysis

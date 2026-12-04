/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordWaveletRotationParseval
public import CliffordAnalysis.Transform.CliffordWaveletSpin

/-!
# The Clifford–Morlet wavelets

[BS02b, §2.3] modulates the Clifford–Hermite wavelets `ψ_n` of [BS00] by a plane wave with wave
vector `ξ₀ ∈ ℝᵐ`: the **Clifford–Morlet wavelets**

`Ψ_n(x) = e^{in⟨ξ₀, x⟩} ψ_n(x) = (−1)ⁿ e^{in⟨ξ₀, x⟩} ∂ⁿ e^{−|x|²/2} = e^{in⟨ξ₀, x⟩} e^{−|x|²/2} H_n(x)`

(`cliffordMorletWavelet`), named after the Morlet wavelet of the plane, which `Ψ₁` resembles up to
the anisotropy matrix and the factor `x`.

## Main results

* `cliffordVecCL` — the embedding `x ↦ x` of `ℝᵐ` into `ℂ_m`, with `|x| = ‖x‖` and `x† = −x`;
* `cliffordHermiteWaveletC_one` — `ψ₁(x) = e^{−|x|²/2} x`;
* `cliffordSpinRotate_cliffordHermiteWaveletC` — `s ψ_n(s̄ x s) s̄ = ψ_n(x)`, so that the family
  `ψ_n^{a,b,s}` does not depend on `s` (`cliffordSpinWaveletFamily_cliffordHermiteWaveletC`);
* `cliffordSpinRotate_mul` — `H(s)[f](x) = s f(s̄ x s) s̄` is a representation, `H(st) = H(s) H(t)`;
* `cliffordMorletWavelet_eq` — the three forms of `Ψ_n`, and `cliffordMorletWavelet_one`,
  `Ψ₁(x) = e^{i⟨ξ₀, x⟩} e^{−|x|²/2} x`;
* `cliffordHat_cliffordMorletWavelet` — `Ψ̂_n(ξ) = ψ̂_n(ξ − nξ₀) =
  (2π)^{m/2} (−i)ⁿ (ξ − nξ₀)ⁿ e^{−|ξ−nξ₀|²/2}`, with norm
  `(2π)^{m/2} |ξ − nξ₀|ⁿ e^{−|ξ−nξ₀|²/2}` (`norm_cliffordHat_cliffordMorletWavelet`);
* `cliffordHat_cliffordMorletWavelet_zero_ne_zero` — `Ψ̂_n(0) ≠ 0` for `ξ₀ ≠ 0`, so that `Ψ_n` is not
  admissible: `∫ |Ψ̂_n(u)|²/|u|ᵐ du = ∞` (`not_integrable_cliffordMorletWavelet`);
* `cliffordSpinRotate_cliffordMorletWavelet` — `s Ψ_n(s̄ x s) s̄` is the Clifford–Morlet wavelet with
  the wave vector `ξ₁ = s ξ₀ s̄`, and the family `Ψ_1^{a,b,s}(x) =
  a^{−m/2} e^{i⟨ξ₁, (x−b)/a⟩} e^{−|x−b|²/(2a²)} (x − b)/a` (`cliffordSpinWaveletFamily_cliffordMorletWavelet_one`),
  `⟨ξ₀, s̄ y s⟩ = ⟨ξ₁, y⟩` (`inner_spinSandwich_star`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "Spin" => spinGroup (euclideanQuadraticForm m)

/-! ## Vectors in `ℂ_m` -/

variable (m) in
/-- The embedding `x ↦ x = ∑ⱼ eⱼxⱼ` of `ℝᵐ` into `ℂ_m`. -/
def cliffordVecCL : E →L[ℝ] V :=
  LinearMap.toContinuousLinearMap ((cliffordC m) ∘ₗ (ιₘ ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap))

theorem cliffordVecCL_apply (x : E) : cliffordVecCL m x = cliffordC m (euclideanVec x) := rfl

/-- The basis vector `e_i` of `ℝᵐ` is the generator `e_i` of `ℂ_m`. -/
theorem cliffordVecCL_single (i : Fin m) :
    cliffordVecCL m (EuclideanSpace.single i 1) = cliffordC m (euclideanCliffordGenerator i) := rfl

/-- `|x| = ‖x‖` in `ℂ_m`. -/
theorem norm_cliffordVecCL (x : E) : ‖cliffordVecCL m x‖ = ‖x‖ := by
  rw [cliffordVecCL_apply, euclideanVec, ← pow_one (ιₘ _), norm_cliffordC_ι_pow, pow_one,
    ← euclideanNorm_euclideanSpaceEquiv]
  rfl

/-- `x† = −x` for a vector `x`. -/
theorem cliffordDagger_cliffordVecCL (x : E) : cliffordDagger m (cliffordVecCL m x) = -cliffordVecCL m x := by
  rw [cliffordVecCL_apply, cliffordDagger_cliffordC, euclideanVec, cliffordConj_ι, map_neg]

/-! ## The Clifford–Hermite wavelets -/

/-- **`ψ₁(x) = e^{−|x|²/2} x`**. -/
theorem cliffordHermiteWaveletC_one (x : E) :
    cliffordHermiteWaveletC m 1 x = Real.exp (-‖x‖ ^ 2 / 2) • cliffordVecCL m x := by
  rw [cliffordHermiteWaveletC_apply, cliffordHermiteWavelet, (cliffordHermiteRadial_le_four _).2.1, map_smul,
    norm_sq_eq_euclideanNormSq_ofLp]
  rfl

/-- **The Clifford–Hermite wavelets are `Spin(m)`-invariant**: `s ψ_n(s̄ x s) s̄ = ψ_n(x)`. -/
theorem cliffordSpinRotate_cliffordHermiteWaveletC (n : ℕ) (s : Spin) :
    cliffordSpinRotate s (cliffordHermiteWaveletC m n) = cliffordHermiteWaveletC m n := by
  funext y
  rw [cliffordSpinRotate, cliffordHermiteWaveletC_apply, cliffordSpinConj_cliffordC, cliffordHermiteWaveletC_apply]
  congr 1
  obtain ⟨x, rfl⟩ : ∃ x, y = spinSandwich s x := ⟨(spinSandwich s).symm y, by simp⟩
  rw [LinearIsometryEquiv.symm_apply_apply, cliffordHermiteWavelet_spinSandwich]

/-- The family `ψ_n^{a,b,s} = ψ_n^{a,b}` does not depend on `s ∈ Spin(m)`. -/
theorem cliffordSpinWaveletFamily_cliffordHermiteWaveletC (n : ℕ) (a : ℝ) (b : E) (s : Spin) (x : E) :
    cliffordSpinWaveletFamily (cliffordHermiteWaveletC m n) a b s x =
      cliffordWaveletFamily (cliffordHermiteWaveletC m n) a b x := by
  rw [cliffordSpinWaveletFamily, cliffordSpinRotate_cliffordHermiteWaveletC]

/-! ## The Clifford–Morlet wavelets -/

variable (m) in
/-- **The Clifford–Morlet wavelet** `Ψ_n(x) = e^{in⟨ξ₀, x⟩} ψ_n(x)` with wave vector `ξ₀`. -/
def cliffordMorletWavelet (n : ℕ) (ξ₀ : E) (x : E) : V :=
  Complex.exp (n * ⟪ξ₀, x⟫ * Complex.I) • cliffordHermiteWaveletC m n x

/-- **The three forms** `Ψ_n(x) = e^{in⟨ξ₀, x⟩} ψ_n(x) = (−1)ⁿ e^{in⟨ξ₀, x⟩} ∂ⁿ e^{−|x|²/2}
= e^{in⟨ξ₀, x⟩} e^{−|x|²/2} H_n(x)`. -/
theorem cliffordMorletWavelet_eq (n : ℕ) (ξ₀ x : E) :
    cliffordMorletWavelet m n ξ₀ x = Complex.exp (n * ⟪ξ₀, x⟫ * Complex.I) •
        cliffordC m (((-1 : ℝ) ^ n) • smoothDirac^[n]
          (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m)) (WithLp.ofLp x)) ∧
      cliffordMorletWavelet m n ξ₀ x = Complex.exp (n * ⟪ξ₀, x⟫ * Complex.I) •
        cliffordC m (Real.exp (-euclideanNormSq (WithLp.ofLp x) / 2) •
          cliffordHermiteRadial m 0 n (WithLp.ofLp x)) := by
  refine ⟨?_, ?_⟩ <;> rw [cliffordMorletWavelet, cliffordHermiteWaveletC_apply]
  · rw [cliffordHermiteWavelet_eq_iterate_smoothDirac]
  · rfl

/-- **`Ψ₁(x) = e^{i⟨ξ₀, x⟩} e^{−|x|²/2} x`**. -/
theorem cliffordMorletWavelet_one (ξ₀ x : E) :
    cliffordMorletWavelet m 1 ξ₀ x =
      (Complex.exp (⟪ξ₀, x⟫ * Complex.I) * (Real.exp (-‖x‖ ^ 2 / 2) : ℂ)) • cliffordVecCL m x := by
  rw [cliffordMorletWavelet, cliffordHermiteWaveletC_one, Nat.cast_one, one_mul, mul_smul, Complex.coe_smul]

theorem continuous_cliffordMorletWavelet (n : ℕ) (ξ₀ : E) : Continuous (cliffordMorletWavelet m n ξ₀) := by
  unfold cliffordMorletWavelet
  exact (Complex.continuous_exp.comp (by fun_prop)).smul (cliffordHermiteWaveletC m n).continuous

/-- **The Fourier transform is shifted**: `Ψ̂_n(ξ) = ψ̂_n(ξ − nξ₀)`. -/
theorem cliffordHat_cliffordMorletWavelet_eq_shift (n : ℕ) (ξ₀ u : E) :
    cliffordHat (cliffordMorletWavelet m n ξ₀) u = cliffordHat (cliffordHermiteWaveletC m n) (u - (n : ℝ) • ξ₀) := by
  rw [cliffordHat, cliffordHat]
  congr 1; funext x
  rw [cliffordMorletWavelet, smul_smul, ← Complex.exp_add, inner_sub_right, real_inner_smul_right,
    real_inner_comm ξ₀ x]
  congr 2
  push_cast
  ring

/-- **`Ψ̂_n(ξ) = (2π)^{m/2} (−i)ⁿ (ξ − nξ₀)ⁿ e^{−|ξ−nξ₀|²/2}`**. -/
theorem cliffordHat_cliffordMorletWavelet (hm : 0 < m) (n : ℕ) (ξ₀ u : E) :
    cliffordHat (cliffordMorletWavelet m n ξ₀) u =
      (((2 * π) ^ ((m : ℝ) / 2) : ℝ) * (-Complex.I) ^ n *
          (Real.exp (-‖u - (n : ℝ) • ξ₀‖ ^ 2 / 2) : ℂ)) •
        cliffordC m (ιₘ (WithLp.ofLp (u - (n : ℝ) • ξ₀)) ^ n) := by
  rw [cliffordHat_cliffordMorletWavelet_eq_shift, cliffordHat_cliffordHermiteWaveletC hm,
    norm_sq_eq_euclideanNormSq_ofLp]

/-- **`|Ψ̂_n(ξ)| = (2π)^{m/2} |ξ − nξ₀|ⁿ e^{−|ξ−nξ₀|²/2}`**. -/
theorem norm_cliffordHat_cliffordMorletWavelet (hm : 0 < m) (n : ℕ) (ξ₀ u : E) :
    ‖cliffordHat (cliffordMorletWavelet m n ξ₀) u‖ =
      (2 * π) ^ ((m : ℝ) / 2) * ‖u - (n : ℝ) • ξ₀‖ ^ n * Real.exp (-‖u - (n : ℝ) • ξ₀‖ ^ 2 / 2) := by
  rw [cliffordHat_cliffordMorletWavelet_eq_shift, norm_cliffordHat_cliffordHermiteWaveletC hm]
  ring

/-- **`Ψ̂_n(0) ≠ 0`** for a wave vector `ξ₀ ≠ 0`. -/
theorem cliffordHat_cliffordMorletWavelet_zero_ne_zero (hm : 0 < m) (n : ℕ) {ξ₀ : E} (hξ : ξ₀ ≠ 0) :
    cliffordHat (cliffordMorletWavelet m n ξ₀) 0 ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_cliffordHat_cliffordMorletWavelet hm]
  refine mul_ne_zero (mul_ne_zero (by positivity) ?_) (Real.exp_pos _).ne'
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine pow_ne_zero _ (norm_ne_zero_iff.2 ?_)
    rw [zero_sub, neg_ne_zero]
    exact smul_ne_zero (Nat.cast_ne_zero.2 hn.ne') hξ

/-- **The Clifford–Morlet wavelets are not admissible**: for `ξ₀ ≠ 0`, `|Ψ̂_n(u)|²/|u|ᵐ` is not
integrable, `Ψ̂_n(0) ≠ 0`. -/
theorem not_integrable_cliffordMorletWavelet (hm : 0 < m) (n : ℕ) {ξ₀ : E} (hξ : ξ₀ ≠ 0) :
    ¬ Integrable fun u : E => ‖cliffordHat (cliffordMorletWavelet m n ξ₀) u‖ ^ 2 / ‖u‖ ^ m := by
  intro hii
  refine cliffordHat_cliffordMorletWavelet_zero_ne_zero hm n hξ
    (cliffordHat_zero_eq_zero_of_integrable hm ?_ hii)
  have h : cliffordHat (cliffordMorletWavelet m n ξ₀) =
      fun u => cliffordHat (cliffordHermiteWaveletC m n) (u - (n : ℝ) • ξ₀) :=
    funext (cliffordHat_cliffordMorletWavelet_eq_shift n ξ₀)
  rw [h]
  exact ((continuous_cliffordHat _).comp (continuous_id.sub continuous_const)).continuousAt

/-- **The rotated Clifford–Morlet wavelet** `s Ψ_n(s̄ x s) s̄` is the Clifford–Morlet wavelet with the
rotated wave vector `ξ₁ = s ξ₀ s̄`. -/
theorem cliffordSpinRotate_cliffordMorletWavelet (n : ℕ) (ξ₀ : E) (s : Spin) :
    cliffordSpinRotate s (cliffordMorletWavelet m n ξ₀) = cliffordMorletWavelet m n (spinSandwich s ξ₀) := by
  funext y
  have h := congrFun (cliffordSpinRotate_cliffordHermiteWaveletC (m := m) n s) y
  rw [cliffordSpinRotate] at h
  rw [cliffordSpinRotate, cliffordMorletWavelet, map_smul, h, cliffordMorletWavelet,
    LinearIsometryEquiv.inner_map_eq_flip]

/-- **The family of the Clifford–Morlet wavelet of order one**:
`Ψ_1^{a,b,s}(x) = a^{−m/2} e^{i⟨ξ₁, (x−b)/a⟩} e^{−|x−b|²/(2a²)} (x − b)/a`, `ξ₁ = s ξ₀ s̄`. -/
theorem cliffordSpinWaveletFamily_cliffordMorletWavelet_one (ξ₀ : E) (a : ℝ) (b : E) (s : Spin) (x : E) :
    cliffordSpinWaveletFamily (cliffordMorletWavelet m 1 ξ₀) a b s x =
      (a ^ (-(m : ℝ) / 2)) • ((Complex.exp (⟪spinSandwich s ξ₀, a⁻¹ • (x - b)⟫ * Complex.I) *
        (Real.exp (-‖a⁻¹ • (x - b)‖ ^ 2 / 2) : ℂ)) • cliffordVecCL m (a⁻¹ • (x - b))) := by
  rw [cliffordSpinWaveletFamily, cliffordSpinRotate_cliffordMorletWavelet, cliffordWaveletFamily,
    cliffordMorletWavelet_one]

/-- **The family of the Clifford–Hermite wavelet of order one**:
`ψ_1^{a,b,s}(x) = a^{−m/2} e^{−|x−b|²/(2a²)} (x − b)/a`, for every `s ∈ Spin(m)`. -/
theorem cliffordSpinWaveletFamily_cliffordHermiteWaveletC_one (a : ℝ) (b : E) (s : Spin) (x : E) :
    cliffordSpinWaveletFamily (cliffordHermiteWaveletC m 1) a b s x =
      (a ^ (-(m : ℝ) / 2)) • (Real.exp (-‖a⁻¹ • (x - b)‖ ^ 2 / 2) • cliffordVecCL m (a⁻¹ • (x - b))) := by
  rw [cliffordSpinWaveletFamily_cliffordHermiteWaveletC, cliffordWaveletFamily, cliffordHermiteWaveletC_one]

/-! ## The representation `H(s)` -/

/-- `(st) λ (st)‾ = s (t λ t̄) s̄` on `ℂ_m`. -/
theorem cliffordSpinConj_mul (s t : Spin) (v : V) :
    cliffordSpinConj (s * t) v = cliffordSpinConj s (cliffordSpinConj t v) := by
  simp only [cliffordSpinConj_eq_cliffordCoordMul, Submonoid.coe_mul, star_mul, ← cliffordCoordMul_cliffordC,
    cliffordCoordMul_assoc]

/-- **`H(s)[f](x) = s f(s̄ x s) s̄` is a representation of `Spin(m)`**: `H(st) = H(s) H(t)`. -/
theorem cliffordSpinRotate_mul (s t : Spin) (ψ : E → V) :
    cliffordSpinRotate (s * t) ψ = cliffordSpinRotate s (cliffordSpinRotate t ψ) := by
  funext y
  rw [cliffordSpinRotate, cliffordSpinRotate, cliffordSpinRotate, cliffordSpinConj_mul, ← spinSandwich_star_apply,
    ← spinSandwich_star_apply, ← spinSandwich_star_apply, star_mul, spinSandwich_mul]

/-- `⟨ξ₀, s̄ y s⟩ = ⟨s ξ₀ s̄, y⟩`: the wave vector seen by the rotated wavelet is `ξ₁ = s ξ₀ s̄`. -/
theorem inner_spinSandwich_star (s : Spin) (ξ y : E) : ⟪ξ, spinSandwich (star s) y⟫ = ⟪spinSandwich s ξ, y⟫ := by
  rw [spinSandwich_star_apply, LinearIsometryEquiv.inner_map_eq_flip]

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordJacobiFourier
public import CliffordAnalysis.Transform.CliffordJacobiAxial
public import CliffordAnalysis.Transform.CliffordRadialKernelTransform

/-!
# The Clifford–Jacobi continuous wavelet transform

[BDeSS06d, §4.3]: for `0 < t < (−2β − m)/2`, `m ≥ 2`, the Fourier transform of the Clifford–Jacobi wavelet `ψ_{t,β}` is
of axial type, `ψ̂(u) = φ⁺(|u|) P⁺ + φ⁻(|u|) P⁻` with

`φ^σ(r) = (−i)^t (2π)^{m/2} 2^{β+t+1}/Γ(−β − t) r^{−m/2−β−t} (−σir)^t (K_ν(r) − σK_{ν+1}(r))`,  `ν = m/2 + β + t`

(`jacobiHatSymbol`, `cliffordHat_cliffordJacobiWavelet_radial`).  Hence `ψ̂ ψ̂†` is the axial function `|φ⁺|² P⁺ + |φ⁻|² P⁻`,
whose vector part does not vanish ((4.2), `cliffordHat_mul_dagger_cliffordJacobiWavelet`): the wavelets are not
admissible in the sense of the paper's reference [5] (`not_forall_cliffordHat_mul_dagger_real`).  On the Hardy spaces, however, the
Clifford–Heaviside projections `P^± f̂` see only `φ^±`: the "half" transforms

`F^±(a, b) = ⟨ψ^{a,b}, f^±⟩ = a^{m/2}(2π)^{−m} ∫ e^{i⟨b, ξ⟩} ψ̂(aξ)† P^± f̂(ξ) dξ`  ((4.3), `jacobiHalfCWT`)

are radial-kernel transforms with kernel `φ^±` (`jacobiHalfCWT_eq_radialKernelTransform`), and satisfy the Parseval
formulas with **the two admissibility constants** `C^± = (2π)^m (c₁ ∓ ic₂) = ∫₀^∞ |φ^±(r)|²/r dr`
(`jacobiAdmissibility_eq`, `cliffordWaveletBracket_jacobiHalfCWT`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Set Polynomial ClassicalAnalysis Metric
open scoped RealInnerProductSpace ContDiff
open SchwartzMap

namespace CliffordAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## The axial form of `ψ̂` -/

theorem cliffordC_ι_pow_eq_vecPowC (u : E) (j : ℕ) : cliffordC m (ιₘ (WithLp.ofLp u) ^ j) = vecPowC m u j := by
  induction j with
  | zero => simp [vecPowC]
  | succ j ih => rw [vecPowC, ← ih, cliffordVecCL_apply, euclideanVec, cliffordCoordMul_cliffordC, pow_succ']

variable (m) in
/-- **The axial components of `ψ̂_{t,β}`**: `φ^σ(r) = (−i)^t (2π)^{m/2} 2^{β+t+1}/Γ(−β − t) r^{−m/2−β−t} (−σir)^t
(K_ν(r) − σK_{ν+1}(r))` for `r > 0`, `ν = m/2 + β + t`, and `0` for `r ≤ 0`. -/
def jacobiHatSymbol (σ : ℝ) (t : ℕ) (β r : ℝ) : ℂ :=
  if 0 < r then (-Complex.I) ^ t * (((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (β + t + 1) / Gamma (-β - t) *
    r ^ (-(m : ℝ) / 2 - β - t) : ℝ) : ℂ) * (-(σ : ℂ) * Complex.I * r) ^ t *
      ((macdonaldK (m / 2 + β + t) r : ℂ) - σ * macdonaldK (m / 2 + β + t + 1) r)
  else 0

/-- **`ψ̂_{t,β}(u) = φ⁺(|u|) P⁺ + φ⁻(|u|) P⁻`**, `u ≠ 0`, `0 < t < (−2β − m)/2`, `m ≥ 2`. -/
theorem cliffordHat_cliffordJacobiWavelet_radial (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) {u : E} (hu : u ≠ 0) :
    cliffordHat (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) u =
      axialC m (jacobiHatSymbol m 1 t β ‖u‖) (jacobiHatSymbol m (-1) t β ‖u‖) u := by
  have hρ : 0 < ‖u‖ := norm_pos_iff.2 hu
  have h := cliffordHat_cliffordJacobiWavelet hm ofClifford_one_mem_homogeneousCliffordSubmodule
    polynomialMonogenic_ofClifford_one ht (β := β) (by push_cast; linarith) hu
  simp only [cliffordPolynomialRealize_ofClifford_one, mul_one, Nat.cast_zero, add_zero, sub_zero] at h
  rw [h, ← pow_succ, cliffordC_ι_pow_eq_vecPowC, cliffordC_ι_pow_eq_vecPowC, vecPowC_eq_axialC hu,
    vecPowC_eq_axialC hu, axialC_smul, axialC_smul, axialC_sub, axialC_smul, jacobiHatSymbol, jacobiHatSymbol]
  simp only [hρ, ↓reduceIte]
  have hρc : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  congr 1
  · push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  · push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring


/-! ## `ψ̂ ψ̂†`, (4.2) -/

/-- `(uP⁺ + vP⁻)(uP⁺ + vP⁻)† = |u|² P⁺ + |v|² P⁻`, `x ≠ 0`. -/
theorem cliffordCoordMul_axialC_dagger {x : E} (hx : x ≠ 0) (u v : ℂ) :
    cliffordCoordMul (axialC m u v x) (cliffordDagger m (axialC m u v x)) =
      axialC m ((‖u‖ ^ 2 : ℝ) : ℂ) ((‖v‖ ^ 2 : ℝ) : ℂ) x := by
  rw [cliffordDagger_axialC, axialC_mul hx, Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq]

/-- `|φ^σ(r)|² = (2π)^m (2^{β+t+1}/Γ(−β − t))² r^{−m−2β} (K_ν(r) − σK_{ν+1}(r))²`, `r > 0`, `σ² = 1`. -/
theorem norm_sq_jacobiHatSymbol {σ : ℝ} (hσ : |σ| = 1) (t : ℕ) (β : ℝ) {r : ℝ} (hr : 0 < r) :
    ‖jacobiHatSymbol m σ t β r‖ ^ 2 = (2 * π) ^ m * (2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 *
      r ^ (-(m : ℝ) - 2 * β) * (macdonaldK (m / 2 + β + t) r - σ * macdonaldK (m / 2 + β + t + 1) r) ^ 2 := by
  rw [jacobiHatSymbol]
  simp only [hr, ↓reduceIte]
  set X : ℝ := (2 * π) ^ ((m : ℝ) / 2) * 2 ^ (β + t + 1) / Gamma (-β - t)
  set Y : ℝ := macdonaldK (m / 2 + β + t) r - σ * macdonaldK (m / 2 + β + t + 1) r
  have h1 : (((macdonaldK (m / 2 + β + t) r : ℂ) - σ * macdonaldK (m / 2 + β + t + 1) r)) = (Y : ℂ) := by
    simp only [Y]; push_cast; ring
  have hn : ‖-(σ : ℂ) * Complex.I * r‖ = r := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, hσ, abs_of_pos hr, one_mul, one_mul]
  rw [h1, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul, hn,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hpi : ((2 * π) ^ ((m : ℝ) / 2)) ^ 2 = (2 * π) ^ m := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (2 * π) m]
    congr 1; push_cast; ring
  have hr2 : (r ^ (-(m : ℝ) / 2 - β - t)) ^ 2 * (r ^ t) ^ 2 = r ^ (-(m : ℝ) - 2 * β) := by
    rw [← Real.rpow_natCast (r ^ _) 2, ← Real.rpow_mul hr.le, ← pow_mul, ← Real.rpow_natCast r (t * 2),
      ← Real.rpow_add hr]
    congr 1; push_cast; ring
  have hX : X ^ 2 = (2 * π) ^ m * (2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 := by
    simp only [X]; rw [mul_div_assoc, mul_pow, hpi]
  rw [mul_pow, mul_pow, sq_abs, sq_abs]
  linear_combination Y ^ 2 * (r ^ (-(m : ℝ) / 2 - β - t)) ^ 2 * (r ^ t) ^ 2 * hX +
    (2 * π) ^ m * (2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 * Y ^ 2 * hr2

/-- **(4.2)** [BDeSS06d, p. 194]: with the normalized Fourier transform `𝓕 = (2π)^{−m/2} ̂`, for `u ≠ 0`,
`𝓕[ψ](u) 𝓕[ψ](u)† = c² |u|^{−m−2β}(K_ν² + K_{ν+1}²) − 2i c² |u|^{−m−2β} K_{ν+1} K_ν u/|u|`,
`c = 2^{β+t+1}/Γ(−β − t)`, `ν = m/2 + β + t`. -/
theorem cliffordHat_mul_dagger_cliffordJacobiWavelet (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) {u : E} (hu : u ≠ 0) :
    (((2 * π) ^ m)⁻¹ : ℝ) • cliffordCoordMul
        (cliffordHat (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) u)
        (cliffordDagger m (cliffordHat (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) u)) =
      (((2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 * ‖u‖ ^ (-(m : ℝ) - 2 * β) *
          (macdonaldK (m / 2 + β + t) ‖u‖ ^ 2 + macdonaldK (m / 2 + β + t + 1) ‖u‖ ^ 2) : ℝ) : ℂ) • cliffordC m 1 -
        (2 * Complex.I * (((2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 * ‖u‖ ^ (-(m : ℝ) - 2 * β) *
          macdonaldK (m / 2 + β + t + 1) ‖u‖ * macdonaldK (m / 2 + β + t) ‖u‖ / ‖u‖ : ℝ) : ℂ)) •
          cliffordVecCL m u := by
  have hρ : 0 < ‖u‖ := norm_pos_iff.2 hu
  rw [cliffordHat_cliffordJacobiWavelet_radial hm ht htβ hu, cliffordCoordMul_axialC_dagger hu,
    norm_sq_jacobiHatSymbol (by norm_num) t β hρ, norm_sq_jacobiHatSymbol (by norm_num) t β hρ, axialC_eq]
  have hρc : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have h2 : ((2 * π) ^ m : ℝ) ≠ 0 := by positivity
  rw [show ∀ A B : V, A - B = A + (-1 : ℂ) • B from fun A B => by rw [neg_one_smul, sub_eq_add_neg],
    smul_smul, smul_add, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul]
  congr 2
  · push_cast; field_simp; ring
  · push_cast; field_simp; ring

/-- **`ψ̂ψ̂†` is not radially symmetric** [BDeSS06d, p. 194]: `ψ̂(u)ψ̂(u)† ≠ ψ̂(−u)ψ̂(−u)†` for `u ≠ 0`. -/
theorem cliffordHat_mul_dagger_cliffordJacobiWavelet_neg_ne (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) {u : E} (hu : u ≠ 0) :
    cliffordCoordMul (cliffordHat (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) u)
        (cliffordDagger m (cliffordHat (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) u)) ≠
      cliffordCoordMul (cliffordHat (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) (-u))
        (cliffordDagger m (cliffordHat (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) (-u))) := by
  intro h
  have h1 := cliffordHat_mul_dagger_cliffordJacobiWavelet hm ht htβ hu
  have h2 := cliffordHat_mul_dagger_cliffordJacobiWavelet hm ht htβ (neg_ne_zero.2 hu)
  rw [h, h2, norm_neg, map_neg] at h1
  have hρ : 0 < ‖u‖ := norm_pos_iff.2 hu
  set c : ℝ := (2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 * ‖u‖ ^ (-(m : ℝ) - 2 * β) *
    macdonaldK (m / 2 + β + t + 1) ‖u‖ * macdonaldK (m / 2 + β + t) ‖u‖ / ‖u‖ with hc
  have hc0 : c ≠ 0 := by
    have := Real.Gamma_pos_of_pos (show 0 < -β - t by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith)
    have := macdonaldK_pos (m / 2 + β + t + 1) hρ
    have := macdonaldK_pos (m / 2 + β + t) hρ
    rw [hc]; positivity
  have h3 := sub_right_injective h1
  rw [smul_neg] at h3
  have hv : (2 * Complex.I * (c : ℂ)) • cliffordVecCL m u = 0 := by
    have h4 : (2 : ℂ) • ((2 * Complex.I * (c : ℂ)) • cliffordVecCL m u) = 0 := by
      rw [two_smul]; nth_rewrite 1 [← h3]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
  rcases smul_eq_zero.1 hv with h0 | h0
  · simp [Complex.I_ne_zero, hc0] at h0
  · have := cliffordVecCL_mul_self (m := m) u
    rw [h0, cliffordCoordMul, map_zero] at this
    have h5 := congrArg (fun v : V => v ∅) this
    simp only [PiLp.zero_apply, PiLp.smul_apply, cliffordC_one_empty, smul_eq_mul, mul_one] at h5
    have : ‖u‖ ^ 2 = 0 := by exact_mod_cast neg_eq_zero.1 h5.symm
    exact hρ.ne' (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- `c • x ≠ 0` for `c ≠ 0`, `u ≠ 0`, `x` the vector `u` in `ℂ_m`. -/
theorem smul_cliffordVecCL_ne_zero {c : ℂ} (hc : c ≠ 0) {u : E} (hu : u ≠ 0) : c • cliffordVecCL m u ≠ 0 := by
  intro h0
  rcases smul_eq_zero.1 h0 with h | h
  · exact hc h
  · have := cliffordVecCL_mul_self (m := m) u
    rw [h, cliffordCoordMul, map_zero] at this
    have h5 := congrArg (fun v : V => v ∅) this
    simp only [PiLp.zero_apply, PiLp.smul_apply, cliffordC_one_empty, smul_eq_mul, mul_one] at h5
    have : ‖u‖ ^ 2 = 0 := by exact_mod_cast neg_eq_zero.1 h5.symm
    exact hu (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))

/-- **The Clifford–Jacobi wavelets are not admissible in the sense of the paper's reference [5]** [BDeSS06d, p. 194]: `ψ̂ ψ̂†` is not
real valued, `m ≥ 2`, `0 < t < (−2β − m)/2`. -/
theorem not_forall_cliffordHat_mul_dagger_real (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) :
    ¬ ∀ u : E, ∃ r : ℝ, cliffordCoordMul
        (cliffordHat (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) u)
        (cliffordDagger m (cliffordHat (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) u)) =
          (r : ℂ) • cliffordC m 1 := by
  intro h
  obtain ⟨u, hu⟩ : ∃ u : E, u ≠ 0 := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  have hρ : 0 < ‖u‖ := norm_pos_iff.2 hu
  obtain ⟨r₁, h₁⟩ := h u
  obtain ⟨r₂, h₂⟩ := h (-u)
  have e₁ := cliffordHat_mul_dagger_cliffordJacobiWavelet hm ht htβ hu
  have e₂ := cliffordHat_mul_dagger_cliffordJacobiWavelet hm ht htβ (neg_ne_zero.2 hu)
  rw [h₁] at e₁
  rw [h₂, norm_neg, map_neg, smul_neg, sub_neg_eq_add] at e₂
  set c : ℝ := (2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 * ‖u‖ ^ (-(m : ℝ) - 2 * β) *
    macdonaldK (m / 2 + β + t + 1) ‖u‖ * macdonaldK (m / 2 + β + t) ‖u‖ / ‖u‖ with hc
  have hcpos : 0 < c := by
    have := Real.Gamma_pos_of_pos (show 0 < -β - t by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith)
    have := macdonaldK_pos (m / 2 + β + t + 1) hρ
    have := macdonaldK_pos (m / 2 + β + t) hρ
    rw [hc]; positivity
  have hc0 : (2 * Complex.I * (c : ℂ)) * 2 ≠ 0 := by
    simp [Complex.I_ne_zero, hcpos.ne']
  apply smul_cliffordVecCL_ne_zero hc0 hu
  set A : ℂ := (((2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 * ‖u‖ ^ (-(m : ℝ) - 2 * β) *
    (macdonaldK (m / 2 + β + t) ‖u‖ ^ 2 + macdonaldK (m / 2 + β + t + 1) ‖u‖ ^ 2) : ℝ) : ℂ)
  have e₃ : (((2 * π) ^ m)⁻¹ : ℝ) • (((r₂ - r₁ : ℝ) : ℂ) • cliffordC m 1) =
      ((2 * Complex.I * (c : ℂ)) * 2) • cliffordVecCL m u := by
    have : (((2 * π) ^ m)⁻¹ : ℝ) • (((r₂ - r₁ : ℝ) : ℂ) • cliffordC m 1) =
        (((2 * π) ^ m)⁻¹ : ℝ) • ((r₂ : ℂ) • cliffordC m 1) - (((2 * π) ^ m)⁻¹ : ℝ) • ((r₁ : ℂ) • cliffordC m 1) := by
      push_cast; rw [sub_smul, smul_sub]
    rw [this, e₁, e₂]; module
  have e₅ := congrArg (fun v : V => v ∅) e₃
  simp only [PiLp.smul_apply, cliffordC_one_empty, cliffordVecCL_apply, cliffordC_euclideanVec_empty,
    smul_eq_mul, mul_one, mul_zero] at e₅
  have hr : ((r₂ - r₁ : ℝ) : ℂ) = 0 := by
    have h2 : ((((2 * π) ^ m)⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (inv_pos.2 (by positivity : (0 : ℝ) < (2 * π) ^ m)).ne'
    rw [Complex.real_smul] at e₅
    exact (mul_eq_zero.1 e₅).resolve_left h2
  rw [← e₃, hr, zero_smul, smul_zero]

/-! ## The symbols as radial kernels -/

theorem heavisideC_inv_norm_smul_eq_axialC (σ : ℝ) (ξ : E) :
    heavisideC m σ (‖ξ‖⁻¹ • ξ) = axialC m ((1 + σ) / 2) ((1 - σ) / 2) ξ := by
  rw [axialC_eq, heavisideC, ← cliffordVecCL_apply, cliffordVecCL_real_smul]
  rcases eq_or_ne ‖ξ‖ 0 with h | h
  · have hξ : ξ = 0 := norm_eq_zero.1 h
    subst hξ
    simp only [map_zero, smul_zero, add_zero, norm_zero, Complex.ofReal_zero, mul_zero, div_zero]
    congr 1; ring
  · have hc : (‖ξ‖ : ℂ) ≠ 0 := by exact_mod_cast h
    rw [smul_add, smul_smul, smul_smul, smul_smul]
    congr 2
    · ring
    · push_cast; field_simp; ring

theorem heavisideC_ne_zero (σ : ℝ) (w : E) : heavisideC m σ w ≠ 0 := by
  intro h
  have := congrArg (fun v : V => v ∅) h
  simp [heavisideC, cliffordC_one_empty, cliffordC_euclideanVec_empty] at this

theorem axialC_scale {a : ℝ} (ha : 0 < a) (u v : ℂ) (ξ : E) : axialC m u v (a • ξ) = axialC m u v ξ := by
  rw [axialC, axialC, heavisidePos, heavisidePos, heavisideNeg, heavisideNeg, norm_smul, Real.norm_of_nonneg ha.le,
    smul_smul]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · have : (a * ‖ξ‖)⁻¹ * a = ‖ξ‖⁻¹ := by field_simp
    rw [this]

/-- **The pairing with a Hardy projection sees one component**: for `ξ ≠ 0`, `σ = ±1`,
`(pP⁺ + qP⁻)(ξ)† P^σ(ξ) y = φ̄ P^σ(ξ) y` with `φ = p` for `σ = 1`, `φ = q` for `σ = −1`. -/
theorem cliffordPairingC_axialC_heavisideC {ξ : E} (hξ : ξ ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p q : ℂ) (y : V) :
    cliffordPairingC m (axialC m p q ξ) (cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) y) =
      starRingEnd ℂ (if σ = 1 then p else q) • cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) y := by
  rw [cliffordPairingC_apply, ← cliffordCoordMul_assoc, cliffordDagger_axialC, heavisideC_inv_norm_smul_eq_axialC,
    axialC_mul hξ, ← cliffordCoordMul_smul_left, axialC_smul]
  rcases hσ with rfl | rfl <;> norm_num

theorem jacobiHatSymbol_one_neg (t : ℕ) (β r : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (if σ = 1 then jacobiHatSymbol m 1 t β r else jacobiHatSymbol m (-1) t β r) = jacobiHatSymbol m σ t β r := by
  rcases hσ with rfl | rfl <;> norm_num

/-- `|φ^σ(r)| ≤ ‖·‖ ∫ |ψ|`: the symbols are bounded. -/
theorem exists_norm_jacobiHatSymbol_le (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ B, ∀ r, ‖jacobiHatSymbol m σ t β r‖ ≤ B := by
  set ψ := cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)
  refine ⟨‖cliffordCoordMulL m‖ * ∫ x, ‖ψ x‖, fun r => ?_⟩
  have hB : 0 ≤ ‖cliffordCoordMulL m‖ * ∫ x, ‖ψ x‖ := by
    have : 0 ≤ ∫ x, ‖ψ x‖ := integral_nonneg fun x => norm_nonneg _
    positivity
  rcases le_or_gt r 0 with hr | hr
  · rw [jacobiHatSymbol]; simp only [show ¬ 0 < r by linarith, ↓reduceIte, norm_zero]; exact hB
  set e : E := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  set u : E := r • e
  have hu : ‖u‖ = r := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr.le]
  have hu0 : u ≠ 0 := by rw [← norm_pos_iff, hu]; exact hr
  have key : cliffordCoordMul (cliffordHat ψ u) (heavisideC m σ (‖u‖⁻¹ • u)) =
      (if σ = 1 then jacobiHatSymbol m 1 t β r else jacobiHatSymbol m (-1) t β r) • heavisideC m σ (‖u‖⁻¹ • u) := by
    rw [cliffordHat_cliffordJacobiWavelet_radial hm ht htβ hu0, heavisideC_inv_norm_smul_eq_axialC, axialC_mul hu0,
      axialC_smul, hu]
    rcases hσ with rfl | rfl <;> norm_num
  rw [jacobiHatSymbol_one_neg t β r hσ] at key
  have hP : 0 < ‖heavisideC m σ (‖u‖⁻¹ • u)‖ := norm_pos_iff.2 (heavisideC_ne_zero σ _)
  have h1 := (cliffordCoordMulL m).le_opNorm₂ (cliffordHat ψ u) (heavisideC m σ (‖u‖⁻¹ • u))
  change ‖cliffordCoordMul _ _‖ ≤ _ at h1
  rw [key, norm_smul] at h1
  have h2 := norm_cliffordHat_le_integral_norm ψ u
  have h3 : ‖jacobiHatSymbol m σ t β r‖ ≤ ‖cliffordCoordMulL m‖ * ‖cliffordHat ψ u‖ :=
    le_of_mul_le_mul_right (by linarith) hP
  exact h3.trans (by gcongr)

/-- `|φ^σ(r)|²/r = (2π)^m (2^{β+t+1}/Γ(−β − t))² r^{−m−2β−1} (K_ν(r) − σK_{ν+1}(r))²`, `r > 0`. -/
theorem norm_sq_jacobiHatSymbol_div {σ : ℝ} (hσ : |σ| = 1) (t : ℕ) (β : ℝ) {r : ℝ} (hr : 0 < r) :
    ‖jacobiHatSymbol m σ t β r‖ ^ 2 / r = (2 * π) ^ m * (2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 *
      (r ^ (-(m : ℝ) - 2 * β - 1) * (macdonaldK (m / 2 + β + t) r - σ * macdonaldK (m / 2 + β + t + 1) r) ^ 2) := by
  rw [norm_sq_jacobiHatSymbol hσ t β hr, Real.rpow_sub_one hr.ne']; ring

theorem integrableOn_rpow_mul_macdonaldK_mul (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) :
    IntegrableOn (fun r => r ^ (-(m : ℝ) - 2 * β - 1) * macdonaldK (m / 2 + β + t) r ^ 2) (Ioi 0) ∧
      IntegrableOn (fun r => r ^ (-(m : ℝ) - 2 * β - 1) * macdonaldK (m / 2 + β + t + 1) r ^ 2) (Ioi 0) := by
  have h1t : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨integrableOn_rpow_mul_macdonaldK_sq (by rw [abs_of_neg (by linarith)]; linarith),
    integrableOn_rpow_mul_macdonaldK_sq ?_⟩
  rcases le_or_gt 0 (m / 2 + β + t + 1 : ℝ) with h | h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_neg h]; linarith

theorem integrableOn_rpow_mul_macdonald_sub_sq (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) {σ : ℝ} (hσ : |σ| = 1) :
    IntegrableOn (fun r => r ^ (-(m : ℝ) - 2 * β - 1) *
      (macdonaldK (m / 2 + β + t) r - σ * macdonaldK (m / 2 + β + t + 1) r) ^ 2) (Ioi 0) := by
  obtain ⟨i1, i2⟩ := integrableOn_rpow_mul_macdonaldK_mul hm ht htβ
  have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  refine ((i1.add i2).const_mul 2).mono' ?_ ?_
  · exact (((measurable_id.pow_const _).mul (((measurable_macdonaldK _).sub
      (measurable_const.mul (measurable_macdonaldK _))).pow_const 2))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have hp := Real.rpow_pos_of_pos hr (-(m : ℝ) - 2 * β - 1)
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    nlinarith [mul_nonneg hp.le (sq_nonneg (macdonaldK (m / 2 + β + t) r + σ * macdonaldK (m / 2 + β + t + 1) r)),
      mul_nonneg hp.le (sq_nonneg (macdonaldK (m / 2 + β + t + 1) r))]

theorem measurable_jacobiHatSymbol (σ : ℝ) (t : ℕ) (β : ℝ) : Measurable (jacobiHatSymbol m σ t β) := by
  unfold jacobiHatSymbol
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact ((measurable_const.mul (Complex.measurable_ofReal.comp (measurable_const.mul
    (measurable_id.pow_const _)))).mul ((measurable_const.mul Complex.measurable_ofReal).pow_const t)).mul
    ((Complex.measurable_ofReal.comp (measurable_macdonaldK _)).sub
      (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_macdonaldK _))))

/-- **The symbols `φ^±` are radial kernels**: measurable, bounded, with `∫₀^∞ |φ^±(r)|²/r dr < ∞` (the finiteness of the
admissibility constants, [BDeSS06d, pp. 195–196]). -/
theorem radialKernel_jacobiHatSymbol (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : RadialKernel (jacobiHatSymbol m σ t β) := by
  have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨measurable_jacobiHatSymbol σ t β, exists_norm_jacobiHatSymbol_le hm ht htβ hσ, ?_⟩
  refine IntegrableOn.congr_fun ((integrableOn_rpow_mul_macdonald_sub_sq hm ht htβ hσ').const_mul
    ((2 * π) ^ m * (2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2)) (fun r (hr : 0 < r) => ?_) measurableSet_Ioi
  rw [norm_sq_jacobiHatSymbol_div hσ' t β hr]

/-! ## The half transforms -/

variable (m) in
/-- **The Hardy components** `f^σ = P^σ[f]`, `σ = ±1`, in frequency space:
`f^σ(x) = (2π)^{−m} ∫ e^{i⟨x, ξ⟩} P^σ(ξ) f̂(ξ) dξ`, the Clifford–Heaviside symbol `P^σ(ξ) = ½(1 + σiξ/|ξ|)`. -/
def hardyPart (σ : ℝ) (f : E → V) (x : E) : V :=
  (((2 * π) ^ m)⁻¹ : ℝ) • ∫ ξ, Complex.exp (Complex.I * ⟪x, ξ⟫) •
    cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) (cliffordHat f ξ)

/-- **`f = f⁺ + f⁻`** [BDeSS06d, p. 194] for a Schwartz signal `f`. -/
theorem hardyPart_add (f : 𝓢(E, V)) (x : E) : hardyPart m 1 f x + hardyPart m (-1) f x = f x := by
  rw [hardyPart, hardyPart, ← smul_add, ← integral_add (integrable_cexp_smul_of_integrable
    (integrable_symbol_cliffordHat (continuous_heavisideC 1) f) x) (integrable_cexp_smul_of_integrable
    (integrable_symbol_cliffordHat (continuous_heavisideC (-1)) f) x)]
  have hpt : ∀ ξ : E, Complex.exp (Complex.I * ⟪x, ξ⟫) • cliffordCoordMul (heavisideC m 1 (‖ξ‖⁻¹ • ξ)) (cliffordHat f ξ) +
      Complex.exp (Complex.I * ⟪x, ξ⟫) • cliffordCoordMul (heavisideC m (-1) (‖ξ‖⁻¹ • ξ)) (cliffordHat f ξ) =
        Complex.exp (Complex.I * ⟪ξ, x⟫) • cliffordHat f ξ := fun ξ => by
    rw [← smul_add, ← cliffordCoordMul_add_left, heavisideC_add, cliffordCoordMul_cliffordC_one_left, real_inner_comm]
  simp_rw [hpt]
  rw [integral_cexp_smul_cliffordHat, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- `⟨f^σ, g^σ⟩ = (2π)^{−m} ∫ (P^σ f̂)† P^σ ĝ` (Plancherel). -/
theorem integral_cliffordPairingC_hardyPart (σ : ℝ) (f g : 𝓢(E, V)) :
    ∫ x, cliffordPairingC m (hardyPart m σ f x) (hardyPart m σ g x) =
      (((2 * π) ^ m)⁻¹ : ℝ) • ∫ ξ, cliffordPairingC m (cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) (cliffordHat f ξ))
        (cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) (cliffordHat g ξ)) := by
  have he := continuous_heavisideC (m := m) σ
  simp only [hardyPart, cliffordPairingC_real_smul]
  rw [integral_smul, integral_cliffordPairingC_integral_cexp_smul (measurable_symbol_cliffordHat he f)
    (integrable_symbol_cliffordHat he f) (memLp_two_symbol_cliffordHat he f) (measurable_symbol_cliffordHat he g)
    (integrable_symbol_cliffordHat he g) (memLp_two_symbol_cliffordHat he g), smul_smul]
  congr 1
  have : (0 : ℝ) < (2 * π) ^ m := by positivity
  field_simp

variable (m) in
/-- **The "half" Clifford–Jacobi CWT** [BDeSS06d, (4.3)]: `F^σ(a, b) = a^{m/2}(2π)^{−m} ∫ e^{i⟨b, ξ⟩} ψ̂(aξ)† P^σ(ξ) f̂(ξ) dξ`,
`σ = ±1`, the paper's `(2π)^{m/2} a^{m/2} 𝓕[𝓕[ψ](aξ)† 𝓕[f^±](ξ)](−b)` in the unnormalized transform. -/
def jacobiHalfCWT (σ : ℝ) (t : ℕ) (β : ℝ) (f : E → V) (a : ℝ) (b : E) : V :=
  (a ^ ((m : ℝ) / 2) / (2 * π) ^ m : ℝ) • ∫ ξ, Complex.exp (Complex.I * ⟪b, ξ⟫) •
    cliffordPairingC m (cliffordHat (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) (a • ξ))
      (cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) (cliffordHat f ξ))

/-- **The half transforms are radial-kernel transforms** with kernel `φ^σ`, for `a > 0`. -/
theorem jacobiHalfCWT_eq_radialKernelTransform (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (f : E → V) {a : ℝ} (ha : 0 < a) (b : E) :
    jacobiHalfCWT m σ t β f a b = radialKernelTransform m (jacobiHatSymbol m σ t β)
      (fun ξ => cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) (cliffordHat f ξ)) a b := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  rw [jacobiHalfCWT, radialKernelTransform]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(volume : Measure E).ae_ne 0] with ξ hξ
  have haξ : a • ξ ≠ 0 := smul_ne_zero ha.ne' hξ
  rw [cliffordHat_cliffordJacobiWavelet_radial hm ht htβ haξ, axialC_scale ha, cliffordPairingC_axialC_heavisideC hξ hσ,
    jacobiHatSymbol_one_neg t β _ hσ, norm_smul, Real.norm_of_nonneg ha.le]

variable (m) in
/-- **The admissibility constants** `C^σ = ∫₀^∞ |φ^σ(r)|²/r dr` of the half transforms [BDeSS06d, p. 196]. -/
def jacobiAdmissibility (σ : ℝ) (t : ℕ) (β : ℝ) : ℝ := radialKernelConst (jacobiHatSymbol m σ t β)

/-- **The unnormalized Parseval identity of the half transforms** [BDeSS06d, (4.4), p. 196]: for Schwartz `f`, `g`,
`∫_{ℝᵐ} ∫₀^∞ F^σ(a, b)† G^σ(a, b) da/a^{m+1} dV(b) = C^σ ⟨f^σ, g^σ⟩`. -/
theorem integral_integral_jacobiHalfCWT_pairing (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (f g : 𝓢(E, V)) :
    ∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) •
      cliffordPairingC m (jacobiHalfCWT m σ t β f a b) (jacobiHalfCWT m σ t β g a b) =
      jacobiAdmissibility m σ t β • ∫ x, cliffordPairingC m (hardyPart m σ f x) (hardyPart m σ g x) := by
  have he := continuous_heavisideC (m := m) σ
  have hφ := radialKernel_jacobiHatSymbol hm ht htβ hσ
  have h := integral_integral_radialKernelTransform_pairing (by omega) hφ (measurable_symbol_cliffordHat he f)
    (integrable_symbol_cliffordHat he f) (memLp_two_symbol_cliffordHat he f) (measurable_symbol_cliffordHat he g)
    (integrable_symbol_cliffordHat he g) (memLp_two_symbol_cliffordHat he g)
  rw [integral_cliffordPairingC_hardyPart, smul_smul, jacobiAdmissibility, mul_comm, ← h]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) => ?_
  rw [jacobiHalfCWT_eq_radialKernelTransform hm ht htβ hσ f ha, jacobiHalfCWT_eq_radialKernelTransform hm ht htβ hσ g ha]

/-- **The Parseval formulas** [BDeSS06d, p. 196]: `[F^σ, G^σ] = ⟨f^σ, g^σ⟩` with
`[F, G] = (C^σ)^{−1} ∫_{ℝᵐ} ∫₀^∞ F(a, b)† G(a, b) da/a^{m+1} dV(b)`, for Schwartz signals and `C^σ ≠ 0`. -/
theorem cliffordWaveletBracket_jacobiHalfCWT (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hC : jacobiAdmissibility m σ t β ≠ 0)
    (f g : 𝓢(E, V)) :
    cliffordWaveletBracket (jacobiAdmissibility m σ t β) (jacobiHalfCWT m σ t β f) (jacobiHalfCWT m σ t β g) =
      ∫ x, cliffordPairingC m (hardyPart m σ f x) (hardyPart m σ g x) := by
  rw [cliffordWaveletBracket, integral_integral_jacobiHalfCWT_pairing hm ht htβ hσ f g, smul_smul,
    inv_mul_cancel₀ hC, one_smul]

/-- **The admissibility constants**, the paper's (17): `C^σ = (2π)^m (2^{β+t+1}/Γ(−β − t))²
∫₀^∞ r^{−m−2β−1} (K_ν(r)² + K_{ν+1}(r)² − σ 2 K_{ν+1}(r) K_ν(r)) dr`, `ν = m/2 + β + t`. -/
theorem jacobiAdmissibility_eq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (t : ℕ) (β : ℝ) :
    jacobiAdmissibility m σ t β = (2 * π) ^ m * (2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 *
      ∫ r in Ioi (0 : ℝ), r ^ (-(m : ℝ) - 2 * β - 1) * (macdonaldK (m / 2 + β + t) r ^ 2 +
        macdonaldK (m / 2 + β + t + 1) r ^ 2 - σ * (2 * macdonaldK (m / 2 + β + t + 1) r * macdonaldK (m / 2 + β + t) r)) := by
  have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ', one_pow]
  rw [jacobiAdmissibility, radialKernelConst, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  rw [norm_sq_jacobiHatSymbol_div hσ' t β hr]
  linear_combination ((2 * π) ^ m * (2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 * r ^ (-(m : ℝ) - 2 * β - 1) *
    macdonaldK (m / 2 + β + t + 1) r ^ 2) * hσ2

variable (m) in
/-- **`c₁`** [BDeSS06d, p. 195]: `c₁ = (2^{β+t+1}/Γ(−β − t))² ∫₀^∞ r^{−m−2β−1}(K_ν(r)² + K_{ν+1}(r)²) dr`. -/
def jacobiC1 (t : ℕ) (β : ℝ) : ℂ :=
  (((2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 * ∫ r in Ioi (0 : ℝ), r ^ (-(m : ℝ) - 2 * β - 1) *
    (macdonaldK (m / 2 + β + t) r ^ 2 + macdonaldK (m / 2 + β + t + 1) r ^ 2) : ℝ) : ℂ)

variable (m) in
/-- **`c₂`** [BDeSS06d, p. 195]: `c₂ = −2i (2^{β+t+1}/Γ(−β − t))² ∫₀^∞ r^{−m−2β−1} K_{ν+1}(r) K_ν(r) dr`. -/
def jacobiC2 (t : ℕ) (β : ℝ) : ℂ :=
  -2 * Complex.I * (((2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 * ∫ r in Ioi (0 : ℝ), r ^ (-(m : ℝ) - 2 * β - 1) *
    (macdonaldK (m / 2 + β + t + 1) r * macdonaldK (m / 2 + β + t) r) : ℝ) : ℂ)

theorem integrableOn_rpow_mul_macdonaldK_mul_macdonaldK (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) :
    IntegrableOn (fun r => r ^ (-(m : ℝ) - 2 * β - 1) *
      (macdonaldK (m / 2 + β + t + 1) r * macdonaldK (m / 2 + β + t) r)) (Ioi 0) := by
  obtain ⟨i1, i2⟩ := integrableOn_rpow_mul_macdonaldK_mul hm ht htβ
  refine (i1.add i2).mono' ?_ ?_
  · exact ((measurable_id.pow_const _).mul ((measurable_macdonaldK _).mul
      (measurable_macdonaldK _))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have hp := Real.rpow_pos_of_pos hr (-(m : ℝ) - 2 * β - 1)
    have h1 := macdonaldK_pos (m / 2 + β + t + 1) hr
    have h2 := macdonaldK_pos (m / 2 + β + t) hr
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    nlinarith [mul_nonneg hp.le (sq_nonneg (macdonaldK (m / 2 + β + t + 1) r - macdonaldK (m / 2 + β + t) r))]

/-- **`C^± = (2π)^m (c₁ ∓ i c₂)`** [BDeSS06d, p. 196]. -/
theorem jacobiAdmissibility_eq_c (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (jacobiAdmissibility m σ t β : ℂ) = (2 * π) ^ m * (jacobiC1 m t β - σ * Complex.I * jacobiC2 m t β) := by
  obtain ⟨i1, i2⟩ := integrableOn_rpow_mul_macdonaldK_mul hm ht htβ
  have i3 := integrableOn_rpow_mul_macdonaldK_mul_macdonaldK hm ht htβ
  rw [jacobiAdmissibility_eq hσ t β, jacobiC1, jacobiC2]
  have e : ∫ r in Ioi (0 : ℝ), r ^ (-(m : ℝ) - 2 * β - 1) * (macdonaldK (m / 2 + β + t) r ^ 2 +
        macdonaldK (m / 2 + β + t + 1) r ^ 2 - σ * (2 * macdonaldK (m / 2 + β + t + 1) r * macdonaldK (m / 2 + β + t) r)) =
      (∫ r in Ioi (0 : ℝ), r ^ (-(m : ℝ) - 2 * β - 1) * (macdonaldK (m / 2 + β + t) r ^ 2 +
        macdonaldK (m / 2 + β + t + 1) r ^ 2)) - 2 * σ * ∫ r in Ioi (0 : ℝ), r ^ (-(m : ℝ) - 2 * β - 1) *
        (macdonaldK (m / 2 + β + t + 1) r * macdonaldK (m / 2 + β + t) r) := by
    rw [← integral_const_mul, ← integral_sub ((i1.add i2).congr_fun (fun r _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi)
      (i3.const_mul _)]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ => by ring
  rw [e]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ## The half transforms as inner products -/

/-- **`∫ w† ((2π)^{−m} ∫ e^{i⟨x, ξ⟩} h) = (2π)^{−m} ∫ ŵ† h`** for integrable `w` and `h`. -/
theorem integral_cliffordPairingC_integral_cexp_eq {w h : E → V} (hw : Integrable w) (hh : Integrable h) :
    ∫ x, cliffordPairingC m (w x) ((((2 * π) ^ m)⁻¹ : ℝ) • ∫ ξ, Complex.exp (Complex.I * ⟪x, ξ⟫) • h ξ) =
      (((2 * π) ^ m)⁻¹ : ℝ) • ∫ ξ, cliffordPairingC m (cliffordHat w ξ) (h ξ) := by
  have hdw : AEStronglyMeasurable (fun x => cliffordDagger m (w x)) volume :=
    (cliffordDaggerCLE m).continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable
  have hpt : ∀ x, cliffordPairingC m (w x) ((((2 * π) ^ m)⁻¹ : ℝ) • ∫ ξ, Complex.exp (Complex.I * ⟪x, ξ⟫) • h ξ) =
      (((2 * π) ^ m)⁻¹ : ℝ) • ∫ ξ, Complex.exp (Complex.I * ⟪x, ξ⟫) • (cliffordCoordMulL m) (cliffordDagger m (w x)) (h ξ) := by
    intro x
    rw [cliffordPairingC_apply]
    change (cliffordCoordMulL m) _ _ = _
    rw [ContinuousLinearMap.map_smul_of_tower, ← ((cliffordCoordMulL m) (cliffordDagger m (w x))).integral_comp_comm
      (integrable_cexp_smul_of_integrable hh x)]
    simp only [map_smul]
  have hint : Integrable (fun p : E × E => Complex.exp (Complex.I * ⟪p.1, p.2⟫) •
      (cliffordCoordMulL m) (cliffordDagger m (w p.1)) (h p.2)) ((volume : Measure E).prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : E × E => Complex.exp (Complex.I * ⟪p.1, p.2⟫) •
        (cliffordCoordMulL m) (cliffordDagger m (w p.1)) (h p.2)) ((volume : Measure E).prod volume) := by
      refine ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_fst.inner continuous_snd)))).aestronglyMeasurable).smul ?_
      have hc : Continuous fun q : V × V => cliffordCoordMulL m q.1 q.2 := (cliffordCoordMulL m).continuous₂
      exact hc.comp_aestronglyMeasurable (f := fun p : E × E => (cliffordDagger m (w p.1), h p.2))
        (hdw.comp_fst.prodMk hh.aestronglyMeasurable.comp_snd)
    refine Integrable.mono' ((hw.norm.mul_prod hh.norm).const_mul ‖cliffordCoordMulL m‖) hmeas
      (Eventually.of_forall fun p => ?_)
    rw [norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul]
    calc ‖(cliffordCoordMulL m) (cliffordDagger m (w p.1)) (h p.2)‖
        ≤ ‖cliffordCoordMulL m‖ * ‖cliffordDagger m (w p.1)‖ * ‖h p.2‖ := (cliffordCoordMulL m).le_opNorm₂ _ _
      _ = ‖cliffordCoordMulL m‖ * (‖w p.1‖ * ‖h p.2‖) := by rw [norm_cliffordDagger]; ring
  simp_rw [hpt]
  rw [integral_smul, integral_integral_swap hint]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have hi : Integrable fun x => Complex.exp (Complex.I * ⟪x, ξ⟫) • cliffordDagger m (w x) :=
    Integrable.mono' hw.norm (((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).aestronglyMeasurable).smul hdw)
      (Eventually.of_forall fun x => by rw [norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul, norm_cliffordDagger])
  have hdag : cliffordDagger m (cliffordHat w ξ) = ∫ x, Complex.exp (Complex.I * ⟪x, ξ⟫) • cliffordDagger m (w x) := by
    rw [cliffordHat, cliffordDagger_integral]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [cliffordDagger_smul, ← Complex.exp_conj]
    congr 2
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]
  dsimp only
  rw [cliffordPairingC_apply, hdag]
  change _ = (cliffordCoordMulL m) (∫ x, _) (h ξ)
  rw [← ContinuousLinearMap.flip_apply, ← ((cliffordCoordMulL m).flip (h ξ)).integral_comp_comm hi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [map_smul, ContinuousLinearMap.flip_apply]

theorem integrable_cliffordWaveletFamily {ψ : E → V} (hψ : Integrable ψ) {a : ℝ} (ha : 0 < a) (b : E) :
    Integrable (cliffordWaveletFamily ψ a b) :=
  ((hψ.comp_smul (inv_ne_zero ha.ne')).comp_sub_right b).smul (a ^ (-(m : ℝ) / 2))

/-- **The half transforms are the inner products** `F^σ(a, b) = ⟨ψ^{a,b}, f^σ⟩ = ∫ (ψ^{a,b})† f^σ dV`
[BDeSS06d, p. 194], `a > 0`. -/
theorem cliffordWaveletTransform_hardyPart (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) (σ : ℝ) (f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (b : E) :
    cliffordWaveletTransform (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β))
      (hardyPart m σ f) a b = jacobiHalfCWT m σ t β f a b := by
  have hψ := (integrable_cliffordJacobiWaveletC hm ofClifford_one_mem_homogeneousCliffordSubmodule ht
    (β := β) (by push_cast; linarith)).1
  rw [cliffordWaveletTransform]
  simp only [hardyPart]
  rw [integral_cliffordPairingC_integral_cexp_eq
    (integrable_cliffordWaveletFamily hψ ha b) (integrable_symbol_cliffordHat (continuous_heavisideC σ) f),
    jacobiHalfCWT, ← integral_smul, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [(cliffordHat_cliffordWaveletFamily _ ha b ξ).2, cliffordPairingC_real_smul_left]
  rw [show cliffordPairingC m (Complex.exp (-(Complex.I * ⟪b, ξ⟫)) •
      cliffordHat (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) (a • ξ))
      (cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) (cliffordHat f ξ)) =
      Complex.exp (Complex.I * ⟪b, ξ⟫) • cliffordPairingC m
        (cliffordHat (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) (a • ξ))
        (cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) (cliffordHat f ξ)) by
    rw [map_smulₛₗ, smul_apply, ← Complex.exp_conj]
    congr 2
    simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]]
  rw [smul_smul, show (((2 * π) ^ m)⁻¹ : ℝ) * a ^ ((m : ℝ) / 2) = a ^ ((m : ℝ) / 2) / (2 * π) ^ m by ring]

/-- **The complete transform is the sum of the half transforms** [BDeSS06d, p. 196]: `T f = F⁺ + F⁻`, i.e.
`⟨ψ^{a,b}, f⟩ = ⟨ψ^{a,b}, f⁺⟩ + ⟨ψ^{a,b}, f⁻⟩`, for Schwartz `f` and `a > 0`. -/
theorem cliffordWaveletTransform_eq_jacobiHalfCWT_add (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) (f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (b : E) :
    cliffordWaveletTransform (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) f a b =
      jacobiHalfCWT m 1 t β f a b + jacobiHalfCWT m (-1) t β f a b := by
  have hψ := (integrable_cliffordJacobiWaveletC hm ofClifford_one_mem_homogeneousCliffordSubmodule ht
    (β := β) (by push_cast; linarith)).1
  rw [← cliffordWaveletTransform_hardyPart hm ht htβ 1 f ha, ← cliffordWaveletTransform_hardyPart hm ht htβ (-1) f ha,
    cliffordWaveletTransform, cliffordWaveletTransform, cliffordWaveletTransform]
  simp only [hardyPart]
  rw [integral_cliffordPairingC_integral_cexp_eq (integrable_cliffordWaveletFamily hψ ha b)
      (integrable_symbol_cliffordHat (continuous_heavisideC 1) f),
    integral_cliffordPairingC_integral_cexp_eq (integrable_cliffordWaveletFamily hψ ha b)
      (integrable_symbol_cliffordHat (continuous_heavisideC (-1)) f), ← smul_add]
  have hf : ∀ x, f x = (((2 * π) ^ m)⁻¹ : ℝ) • ∫ ξ, Complex.exp (Complex.I * ⟪x, ξ⟫) • cliffordHat f ξ := fun x => by
    have h := integral_cexp_smul_cliffordHat f x
    simp_rw [real_inner_comm x] at h ⊢
    rw [h, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  simp_rw [hf]
  rw [integral_cliffordPairingC_integral_cexp_eq (integrable_cliffordWaveletFamily hψ ha b) (integrable_cliffordHat f)]
  congr 1
  have hc : Continuous (cliffordHat (cliffordWaveletFamily (cliffordCFun
      (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) a b)) :=
    continuous_cliffordHat_of_integrable (integrable_cliffordWaveletFamily hψ ha b)
  have hb : ∀ σ : ℝ, Integrable fun ξ => cliffordPairingC m (cliffordHat (cliffordWaveletFamily (cliffordCFun
      (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) a b) ξ)
        (cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) (cliffordHat f ξ)) := fun σ => by
    refine Integrable.mono' ((integrable_symbol_cliffordHat (continuous_heavisideC σ) f).norm.const_mul
      (‖cliffordPairingC m‖ * ∫ x, ‖cliffordWaveletFamily (cliffordCFun
        (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) a b x‖))
      (measurable_cliffordPairingC_comp hc.measurable
        (measurable_symbol_cliffordHat (continuous_heavisideC σ) f)).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    refine ((cliffordPairingC m).le_opNorm₂ _ _).trans ?_
    rw [mul_assoc, mul_assoc]
    gcongr
    exact norm_cliffordHat_le_integral_norm _ ξ
  rw [← integral_add (hb 1) (hb (-1))]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [← map_add, ← cliffordCoordMul_add_left, heavisideC_add, cliffordCoordMul_cliffordC_one_left]

/-- **`η F[g^±] = ∓i F[g^±]`** [BDeSS06d, p. 196]: `(ξ/|ξ|) P^σ(ξ) y = −σi P^σ(ξ) y`, `ξ ≠ 0`, `σ = ±1`. -/
theorem cliffordCoordMul_unit_heavisideC {ξ : E} (hξ : ξ ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (y : V) :
    cliffordCoordMul (cliffordVecCL m (‖ξ‖⁻¹ • ξ)) (cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) y) =
      (-σ * Complex.I) • cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) y := by
  have hρ : (‖ξ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hξ
  rw [← cliffordCoordMul_assoc, cliffordVecCL_real_smul, cliffordVecCL_eq_axialC hξ, axialC_smul,
    heavisideC_inv_norm_smul_eq_axialC, axialC_mul hξ, ← cliffordCoordMul_smul_left, axialC_smul]
  congr 2 <;> rcases hσ with rfl | rfl <;> push_cast <;> field_simp <;> ring

/-! ## The integral over the scales, `c₁ + c₂η` -/

/-- **The substitution `r = a|ξ|`**: `∫₀^∞ a⁻¹ G(aξ) da = ∫₀^∞ r⁻¹ G(rη) dr`, `η = ξ/|ξ|`, `ξ ≠ 0`. -/
theorem integral_Ioi_inv_smul_comp_smul (G : E → V) {ξ : E} (hξ : ξ ≠ 0) :
    ∫ a in Ioi (0 : ℝ), a⁻¹ • G (a • ξ) = ∫ r in Ioi (0 : ℝ), r⁻¹ • G (r • (‖ξ‖⁻¹ • ξ)) := by
  have hρ : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have h := integral_comp_mul_right_Ioi (fun r => r⁻¹ • G (r • (‖ξ‖⁻¹ • ξ))) 0 hρ
  rw [zero_mul] at h
  have h' : ‖ξ‖⁻¹ • ∫ a in Ioi (0 : ℝ), a⁻¹ • G (a • ξ) = ‖ξ‖⁻¹ • ∫ r in Ioi (0 : ℝ), r⁻¹ • G (r • (‖ξ‖⁻¹ • ξ)) := by
    rw [← h, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) => ?_
    rw [smul_smul, smul_smul, mul_inv_rev, mul_assoc, mul_inv_cancel₀ hρ.ne', mul_one]
  exact smul_right_injective V (inv_ne_zero hρ.ne') h'

theorem integral_Ioi_inv_mul_comp_mul {h : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ a in Ioi (0 : ℝ), a⁻¹ * h (a * ρ) = ∫ r in Ioi (0 : ℝ), r⁻¹ * h r := by
  have e := integral_comp_mul_right_Ioi (fun r => r⁻¹ * h r) 0 hρ
  rw [zero_mul, smul_eq_mul] at e
  rw [← mul_inv_cancel_left₀ hρ.ne' (∫ r in Ioi (0 : ℝ), r⁻¹ * h r), ← e, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) => ?_
  field_simp

theorem integrableOn_inv_mul_comp_mul {h : ℝ → ℝ} (hh : IntegrableOn (fun r => r⁻¹ * h r) (Ioi 0)) {ρ : ℝ}
    (hρ : 0 < ρ) : IntegrableOn (fun a => a⁻¹ * h (a * ρ)) (Ioi 0) := by
  have e := (integrableOn_Ioi_comp_mul_right_iff (fun r => r⁻¹ * h r) 0 hρ).2 (by rw [zero_mul]; exact hh)
  refine IntegrableOn.congr_fun (e.const_mul ρ) (fun a (ha : 0 < a) => ?_) measurableSet_Ioi
  field_simp

/-- **`∫₀^∞ 𝓕[ψ](aξ) 𝓕[ψ](aξ)† da/a = c₁ + c₂ η`** [BDeSS06d, p. 195], `η = ξ/|ξ|`, `ξ ≠ 0`, with the normalized
transform `𝓕 = (2π)^{−m/2} ̂`. -/
theorem integral_cliffordHat_mul_dagger_cliffordJacobiWavelet (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) {ξ : E} (hξ : ξ ≠ 0) :
    ∫ a in Ioi (0 : ℝ), (a⁻¹ * ((2 * π) ^ m)⁻¹ : ℝ) • cliffordCoordMul
        (cliffordHat (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) (a • ξ))
        (cliffordDagger m (cliffordHat (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) (a • ξ))) =
      jacobiC1 m t β • cliffordC m 1 + jacobiC2 m t β • cliffordVecCL m (‖ξ‖⁻¹ • ξ) := by
  have hρ : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  obtain ⟨i1, i2⟩ := integrableOn_rpow_mul_macdonaldK_mul hm ht htβ
  have i3 := integrableOn_rpow_mul_macdonaldK_mul_macdonaldK hm ht htβ
  set C : ℝ := (2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2
  set g₁ : ℝ → ℝ := fun r => C * (r ^ (-(m : ℝ) - 2 * β) *
    (macdonaldK (m / 2 + β + t) r ^ 2 + macdonaldK (m / 2 + β + t + 1) r ^ 2))
  set g₂ : ℝ → ℝ := fun r => C * (r ^ (-(m : ℝ) - 2 * β) *
    (macdonaldK (m / 2 + β + t + 1) r * macdonaldK (m / 2 + β + t) r))
  have hg : ∀ r : ℝ, 0 < r → r⁻¹ * (r ^ (-(m : ℝ) - 2 * β)) = r ^ (-(m : ℝ) - 2 * β - 1) := fun r hr => by
    rw [Real.rpow_sub_one hr.ne']; ring
  have ig₁ : IntegrableOn (fun r => r⁻¹ * g₁ r) (Ioi 0) :=
    IntegrableOn.congr_fun ((i1.add i2).const_mul C) (fun r (hr : 0 < r) => by
      simp only [g₁, Pi.add_apply]; rw [← hg r hr]; ring) measurableSet_Ioi
  have ig₂ : IntegrableOn (fun r => r⁻¹ * g₂ r) (Ioi 0) :=
    IntegrableOn.congr_fun (i3.const_mul C) (fun r (hr : 0 < r) => by
      simp only [g₂]; rw [← hg r hr]; ring) measurableSet_Ioi
  have hpt : ∀ a ∈ Ioi (0 : ℝ), (a⁻¹ * ((2 * π) ^ m)⁻¹ : ℝ) • cliffordCoordMul
      (cliffordHat (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) (a • ξ))
      (cliffordDagger m (cliffordHat (cliffordCFun (cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β)) (a • ξ))) =
        ((a⁻¹ * g₁ (a * ‖ξ‖) : ℝ) : ℂ) • cliffordC m 1 +
          (-2 * Complex.I * ((a⁻¹ * g₂ (a * ‖ξ‖) : ℝ) : ℂ)) • cliffordVecCL m (‖ξ‖⁻¹ • ξ) := by
    intro a (ha : 0 < a)
    have hρc : (‖ξ‖ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have haξ : a • ξ ≠ 0 := smul_ne_zero ha.ne' hξ
    have hn : ‖a • ξ‖ = a * ‖ξ‖ := by rw [norm_smul, Real.norm_of_nonneg ha.le]
    rw [mul_smul, cliffordHat_mul_dagger_cliffordJacobiWavelet hm ht htβ haξ, hn,
      show cliffordVecCL m (a • ξ) = ((a * ‖ξ‖ : ℝ) : ℂ) • cliffordVecCL m (‖ξ‖⁻¹ • ξ) by
        rw [map_smul, map_smul, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul]; congr 1; push_cast; field_simp]
    have han : 0 < a * ‖ξ‖ := mul_pos ha hρ
    rw [smul_sub, ← Complex.coe_smul a⁻¹, ← Complex.coe_smul a⁻¹, smul_smul, smul_smul, smul_smul, sub_eq_add_neg,
      ← neg_smul]
    simp only [g₁, g₂, C]
    congr 2
    · push_cast; ring
    · have : ((a * ‖ξ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast han.ne'
      push_cast; field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_add, integral_smul_const, integral_smul_const,
    integral_const_mul, integral_complex_ofReal, integral_complex_ofReal, integral_Ioi_inv_mul_comp_mul hρ,
    integral_Ioi_inv_mul_comp_mul hρ, jacobiC1, jacobiC2]
  · congr 2
    · congr 1
      simp only [g₁, C]
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
      rw [← hg r hr]; ring
    · congr 2
      simp only [g₂, C]
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
      rw [← hg r hr]; ring
  · exact (integrableOn_inv_mul_comp_mul ig₁ hρ).ofReal.smul_const _
  · exact ((integrableOn_inv_mul_comp_mul ig₂ hρ).ofReal.const_mul _).smul_const _

/-! ## The admissibility constants -/

/-- **`C⁻ > 0`**: the constant of `H²(ℝᵐ)^⊥` is positive. -/
theorem jacobiAdmissibility_neg_pos (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m) :
    0 < jacobiAdmissibility m (-1) t β := by
  have hφ := radialKernel_jacobiHatSymbol hm ht htβ (Or.inr rfl)
  rw [jacobiAdmissibility, radialKernelConst, integral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) => by positivity) hφ.integrableOn]
  refine lt_of_lt_of_le ?_ (measure_mono (μ := volume.restrict (Ioi (0 : ℝ))) (show Ioi (0 : ℝ) ⊆ _ from
    fun r (hr : 0 < r) => ?_))
  · rw [Measure.restrict_apply_self, Real.volume_Ioi]; exact ENNReal.zero_lt_top
  · rw [Function.mem_support, norm_sq_jacobiHatSymbol_div (by norm_num) t β hr]
    have := Real.Gamma_pos_of_pos (show 0 < -β - t by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith)
    have := macdonaldK_pos (m / 2 + β + t + 1) hr
    have := macdonaldK_pos (m / 2 + β + t) hr
    have := Real.rpow_pos_of_pos hr (-(m : ℝ) - 2 * β - 1)
    have : 0 < macdonaldK (m / 2 + β + t) r - (-1) * macdonaldK (m / 2 + β + t + 1) r := by linarith
    positivity

/-- **`C⁺ = 0` for `m/2 + β + t = −1/2`**: then `K_ν = K_{−ν} = K_{ν+1}` and the symbol `φ⁺` vanishes identically. -/
theorem jacobiAdmissibility_pos_eq_zero {t : ℕ} {β : ℝ} (hν : (m : ℝ) / 2 + β + t = -1 / 2) :
    jacobiAdmissibility m 1 t β = 0 := by
  rw [jacobiAdmissibility, radialKernelConst]
  have h0 : ∀ r ∈ Ioi (0 : ℝ), ‖jacobiHatSymbol m 1 t β r‖ ^ 2 / r = 0 := fun r (hr : 0 < r) => by
    rw [norm_sq_jacobiHatSymbol_div (by norm_num) t β hr, hν, show (-1 / 2 : ℝ) + 1 = -(-1 / 2) by norm_num,
      macdonaldK_neg]
    simp
  rw [setIntegral_congr_fun measurableSet_Ioi h0]
  simp

/-! ## The degenerate constant `C⁺ = 0` -/

/-- For `m/2 + β + t = −1/2` the symbol `φ⁺` vanishes identically. -/
theorem jacobiHatSymbol_pos_eq_zero {t : ℕ} {β : ℝ} (hν : (m : ℝ) / 2 + β + t = -1 / 2) (r : ℝ) :
    jacobiHatSymbol m 1 t β r = 0 := by
  rw [jacobiHatSymbol, hν, show (-1 / 2 : ℝ) + 1 = -(-1 / 2) by norm_num, macdonaldK_neg]
  simp

/-- **For `m/2 + β + t = −1/2` the half transform `T⁺` vanishes**: `F⁺(a, b) = 0`, `a > 0`. -/
theorem jacobiHalfCWT_pos_eq_zero (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m)
    (hν : (m : ℝ) / 2 + β + t = -1 / 2) (f : E → V) {a : ℝ} (ha : 0 < a) (b : E) :
    jacobiHalfCWT m 1 t β f a b = 0 := by
  rw [jacobiHalfCWT_eq_radialKernelTransform hm ht htβ (Or.inl rfl) f ha, radialKernelTransform]
  simp [jacobiHatSymbol_pos_eq_zero hν]

/-- The Clifford-valued Gaussian `e^{−|x|²/2}` in `𝓢(ℝᵐ; ℂ_m)`. -/
def cliffordGaussian : 𝓢(E, V) :=
  postcompCLM (𝕜 := ℝ) ((1 : ℝ →L[ℝ] ℝ).smulRight (cliffordC m 1)) (gaussianSchwartz E)

theorem cliffordHat_cliffordGaussian (ξ : E) :
    cliffordHat (cliffordGaussian (m := m)) ξ =
      (∫ x : E, Complex.exp (-(Complex.I * ⟪x, ξ⟫)) * (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ)) • cliffordC m 1 := by
  rw [cliffordHat, ← integral_smul_const]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [cliffordGaussian, postcompCLM_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, gaussianSchwartz_apply, mul_smul]
  rw [Complex.coe_smul]

/-- **The Hardy components of the Gaussian do not vanish**: `⟨f^σ, f^σ⟩ ≠ 0` for the Gaussian `f`, `σ = ±1`. -/
theorem integral_cliffordPairingC_hardyPart_cliffordGaussian_ne_zero (σ : ℝ) :
    ∫ x, cliffordPairingC m (hardyPart m σ (cliffordGaussian (m := m)) x)
      (hardyPart m σ (cliffordGaussian (m := m)) x) ≠ 0 := by
  have he := continuous_heavisideC (m := m) σ
  set Q : E → V := fun ξ => cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) (cliffordHat (cliffordGaussian (m := m)) ξ)
  have hQ2 : MemLp Q 2 := memLp_two_symbol_cliffordHat he cliffordGaussian
  have hI : Integrable fun ξ => cliffordPairingC m (Q ξ) (Q ξ) := integrable_cliffordPairingC_of_memLp hQ2 hQ2
  have hsq : Integrable fun ξ => ‖Q ξ‖ ^ 2 := (memLp_two_iff_integrable_sq_norm hQ2.aestronglyMeasurable).1 hQ2
  intro h0
  rw [integral_cliffordPairingC_hardyPart, smul_eq_zero] at h0
  rcases h0 with h0 | h0
  · exact (inv_ne_zero (by positivity : ((2 * π) ^ m : ℝ) ≠ 0)) h0
  have h1 := congrArg (fun v : V => v ∅) h0
  simp only at h1
  rw [← cliffordEmptyCoordL_apply, ← (cliffordEmptyCoordL m).integral_comp_comm hI] at h1
  simp_rw [cliffordEmptyCoordL_apply, cliffordPairingC_self_empty] at h1
  rw [integral_complex_ofReal, PiLp.zero_apply, Complex.ofReal_eq_zero] at h1
  set U : Set E := {ξ | cliffordHat (cliffordGaussian (m := m)) ξ ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun (continuous_cliffordHat _) continuous_const
  have h0U : (0 : E) ∈ U := by
    show cliffordHat (cliffordGaussian (m := m)) 0 ≠ 0
    rw [cliffordHat_cliffordGaussian]
    refine smul_ne_zero ?_ fun h1 => by simpa [cliffordC_one_empty] using congrArg (fun v : V => v ∅) h1
    simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul]
    rw [integral_complex_ofReal, Complex.ofReal_ne_zero]
    exact (integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos _).le)
      (gaussianSchwartz E).integrable).2 (by
          rw [Function.support_eq_univ fun x => (Real.exp_pos _).ne', Measure.measure_univ_pos]
          exact NeZero.ne _) |>.ne'
  have hpos := (integral_pos_iff_support_of_nonneg (fun ξ => by positivity) hsq).2
    (lt_of_lt_of_le (hU.measure_pos volume ⟨0, h0U⟩) (measure_mono fun ξ (hξ : _ ≠ 0) => ?_))
  · exact hpos.ne' h1
  · rw [Function.mem_support]
    obtain ⟨z, hz⟩ : ∃ z : ℂ, cliffordHat (cliffordGaussian (m := m)) ξ = z • cliffordC m 1 :=
      ⟨_, cliffordHat_cliffordGaussian ξ⟩
    have hz0 : z ≠ 0 := by rintro rfl; exact hξ (by rw [hz, zero_smul])
    simp only [Q, hz, cliffordCoordMul_smul_right, cliffordCoordMul_cliffordC_one_right]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (smul_ne_zero hz0 (heavisideC_ne_zero σ _)))

/-- **`T⁺` is not an isometry for `m = 3`, `t = 1`, `β = −3`** (the parameters satisfy `0 < t < (−2β − m)/2`):
there is no constant `C ≠ 0` with `∫∫ (F⁺)† G⁺ da/a^{m+1} dV(b) = C ⟨f⁺, g⁺⟩` for all Schwartz `f`, `g`. -/
theorem not_exists_jacobiHalfCWT_pos_isometry :
    ¬ ∃ C : ℝ, C ≠ 0 ∧ ∀ f g : 𝓢(EuclideanSpace ℝ (Fin 3), CliffordCoordVec 3),
      ∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (3 + 1))⁻¹ : ℝ) •
        cliffordPairingC 3 (jacobiHalfCWT 3 1 1 (-3) f a b) (jacobiHalfCWT 3 1 1 (-3) g a b) =
        C • ∫ x, cliffordPairingC 3 (hardyPart 3 1 f x) (hardyPart 3 1 g x) := by
  rintro ⟨C, hC, h⟩
  have hν : ((3 : ℕ) : ℝ) / 2 + (-3) + ((1 : ℕ) : ℝ) = -1 / 2 := by norm_num
  have h1 := h cliffordGaussian cliffordGaussian
  rw [integral_integral_jacobiHalfCWT_pairing (by norm_num) one_pos (by norm_num) (Or.inl rfl),
    jacobiAdmissibility_pos_eq_zero hν, zero_smul, eq_comm, smul_eq_zero] at h1
  exact h1.elim hC (integral_cliffordPairingC_hardyPart_cliffordGaussian_ne_zero 1)

/-! ## The Hardy decomposition -/

/-- `(P⁺y)† P⁻z = 0` for `ξ ≠ 0`. -/
theorem cliffordPairingC_heavisideC_one_neg {ξ : E} (hξ : ξ ≠ 0) (y z : V) :
    cliffordPairingC m (cliffordCoordMul (heavisideC m 1 (‖ξ‖⁻¹ • ξ)) y)
      (cliffordCoordMul (heavisideC m (-1) (‖ξ‖⁻¹ • ξ)) z) = 0 := by
  rw [cliffordPairingC_apply, cliffordDagger_mul, cliffordCoordMul_assoc (cliffordDagger m y),
    ← cliffordCoordMul_assoc (cliffordDagger m (heavisideC m 1 (‖ξ‖⁻¹ • ξ))),
    heavisideC_inv_norm_smul_eq_axialC,
    heavisideC_inv_norm_smul_eq_axialC, cliffordDagger_axialC, axialC_mul hξ]
  norm_num [axialC_zero]
  rw [← cliffordCoordMulL_apply, ← cliffordCoordMulL_apply, map_zero, zero_apply,
    map_zero]

/-- **`H²(ℝᵐ) ⊥ H²(ℝᵐ)^⊥`** [BDeSS06d, p. 189]: `⟨f⁺, g⁻⟩ = 0` for Schwartz `f`, `g`. -/
theorem integral_cliffordPairingC_hardyPart_one_neg (hm : 0 < m) (f g : 𝓢(E, V)) :
    ∫ x, cliffordPairingC m (hardyPart m 1 f x) (hardyPart m (-1) g x) = 0 := by
  simp only [hardyPart, cliffordPairingC_real_smul]
  rw [integral_smul, integral_cliffordPairingC_integral_cexp_smul
    (measurable_symbol_cliffordHat (continuous_heavisideC 1) f)
    (integrable_symbol_cliffordHat (continuous_heavisideC 1) f)
    (memLp_two_symbol_cliffordHat (continuous_heavisideC 1) f)
    (measurable_symbol_cliffordHat (continuous_heavisideC (-1)) g)
    (integrable_symbol_cliffordHat (continuous_heavisideC (-1)) g)
    (memLp_two_symbol_cliffordHat (continuous_heavisideC (-1)) g)]
  have h0 : ∫ ξ, cliffordPairingC m (cliffordCoordMul (heavisideC m 1 (‖ξ‖⁻¹ • ξ)) (cliffordHat f ξ))
      (cliffordCoordMul (heavisideC m (-1) (‖ξ‖⁻¹ • ξ)) (cliffordHat g ξ)) = 0 := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [(volume : Measure E).ae_ne 0] with ξ hξ
    exact cliffordPairingC_heavisideC_one_neg hξ _ _
  rw [h0, smul_zero, smul_zero]

/-- **`P⁺[f] − P⁻[f] = H[f]`** [BDeSS06d, p. 190], in frequency space: `f⁺ − f⁻ = (2π)^{−m} ∫ e^{i⟨x, ξ⟩} iη f̂(ξ) dξ`,
`η = ξ/|ξ|`, for Schwartz `f`. -/
theorem hardyPart_sub (f : 𝓢(E, V)) (x : E) :
    hardyPart m 1 f x - hardyPart m (-1) f x = (((2 * π) ^ m)⁻¹ : ℝ) • ∫ ξ, Complex.exp (Complex.I * ⟪x, ξ⟫) •
      cliffordCoordMul (Complex.I • cliffordC m (euclideanVec (‖ξ‖⁻¹ • ξ))) (cliffordHat f ξ) := by
  rw [hardyPart, hardyPart, ← smul_sub, ← integral_sub (integrable_cexp_smul_of_integrable
    (integrable_symbol_cliffordHat (continuous_heavisideC 1) f) x) (integrable_cexp_smul_of_integrable
    (integrable_symbol_cliffordHat (continuous_heavisideC (-1)) f) x)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [← smul_sub, ← cliffordCoordMul_sub_left, heavisideC_sub]

/-- **(2.3)** [BDeSS06d, p. 190]: `ξ P^± = ∓i|ξ| P^±`, acting on `y`, `ξ ≠ 0`, `σ = ±1`. -/
theorem cliffordCoordMul_vec_heavisideC {ξ : E} (hξ : ξ ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (y : V) :
    cliffordCoordMul (cliffordVecCL m ξ) (cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) y) =
      (-σ * Complex.I * ‖ξ‖) • cliffordCoordMul (heavisideC m σ (‖ξ‖⁻¹ • ξ)) y := by
  have hρ : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
  have hv : cliffordVecCL m ξ = ((‖ξ‖ : ℝ) : ℂ) • cliffordVecCL m (‖ξ‖⁻¹ • ξ) := by
    rw [cliffordVecCL_real_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hρ,
      Complex.ofReal_one, one_smul]
  rw [hv, cliffordCoordMul_smul_left, cliffordCoordMul_unit_heavisideC hξ hσ, smul_smul]
  congr 1; ring

end CliffordAnalysis

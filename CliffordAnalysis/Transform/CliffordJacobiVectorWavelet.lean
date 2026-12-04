/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordJacobiCWT

/-!
# The vector part of the Clifford–Jacobi wavelets

[BDeSS06d, Remark 5.2] (preprint, pp. 27–28): the Clifford–Jacobi wavelet splits as
`ψ_{t,β} = (−1)^t ∂^t(1 + |x|²)^{β+t} + (−1)^t ∂^t(x(1 + |x|²)^{β+t}) = ψ^{G}_{t,β} + ψ_{t,1,β}`
(`cliffordJacobiWavelet_radial_eq_add`), and the second piece

`ψ_{t,1,β}(x) = (−1)^t ∂^t(x(1 + |x|²)^{β+t}) = −ψ^{G}_{t+1,β}/(2(β + t + 1))`

(`cliffordJacobiVectorWavelet`, `cliffordJacobiVectorWavelet_eq`) is, for `0 < t < (−2β − m)/2`, a `Spin(m)`-invariant
`L¹ ∩ L²`-function whose Fourier transform

`𝓕[ψ_{t,1,β}](ξ) = (−i)^{t+1} 2^{β+t+1}/Γ(−β − t) |ξ|^{−m/2−β−t−1} K_{m/2+β+t+1}(|ξ|) ξ^{t+1}`

(`cliffordHat_cliffordJacobiVectorWavelet`, with the factor `(2π)^{m/2}` of the unnormalized transform written out)
gives the radial `𝓕[ψ] 𝓕[ψ]† = (2^{β+t+1}/Γ(−β − t))² |ξ|^{−m−2β} K_{m/2+β+t+1}(|ξ|)²`
(`cliffordHat_mul_dagger_cliffordJacobiVectorWavelet`).  So `ψ_{t,1,β}` is a Clifford wavelet in the sense of the
preprint's reference [7] (`cliffordHatAdmissible_cliffordJacobiVectorWavelet`), with the admissibility constant

`C_{t,1,β} = (2π)^m/A_m ∫ 𝓕ψ 𝓕ψ†/|ξ|ᵐ dV(ξ) = (2π)^m 2^{2β+2t+2}/Γ(−β − t)² ∫₀^∞ ρ^{−m−2β−1} K_{m/2+β+t+1}(ρ)² dρ`

(`jacobiVectorAdmissibility_eq_integral`, `jacobiVectorAdmissibility_eq`), finite and positive, and the transform
`T_{t,1,β}[f](a, b) = ⟨ψ^{a,b}_{t,1,β}, f⟩` is an isometry: the Parseval formula `[F, G] = ⟨f, g⟩`
(`cliffordWaveletBracket_jacobiVectorCWT`).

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
local notation "Spin" => spinGroup (euclideanQuadraticForm m)

/-! ## The wavelet and its Rodrigues form -/

variable (m) in
/-- **The wavelet `ψ_{t,1,β}`** [BDeSS06d, Remark 5.2] (preprint, p. 27): `ψ_{t,1,β} = −ψ^{G}_{t+1,β}/(2(β + t + 1))`,
the Clifford–Gegenbauer wavelet `ψ^{G}_{n,β} = (−1)ⁿ ∂ⁿ(1 + |x|²)^{β+n}`; its Rodrigues form is
`cliffordJacobiVectorWavelet_eq`. -/
def cliffordJacobiVectorWavelet (t : ℕ) (β : ℝ) (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  (-(1 / (2 * (β + t + 1)))) • cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 (t + 1) β x

/-- The weighted sequence of the seed `X`: `p_t = −G_{t+1,γ+1}/(2(γ + 1))`, since `X = −G_{1,γ+1}/(2(γ + 1))`. -/
theorem weightedVectorSeq_X_eq_gegenbauer (μ : ℝ) {γ : ℝ} (hγ : γ + 1 ≠ 0) (t : ℕ) :
    weightedVectorSeq μ γ X t = C (-(1 / (2 * (γ + 1)))) * gegenbauerVector μ (γ + 1) (t + 1) := by
  have h1 := weightedVectorSeq_shift μ γ 1 t
  rw [weightedVectorSeq_one, weightedVectorSeq_one, gegenbauerVector_one, weightedVectorSeq_C_mul] at h1
  rw [h1, ← mul_assoc, ← C_mul, show -(1 / (2 * (γ + 1))) * (-2 * (γ + 1)) = 1 by field_simp, C_1, one_mul]

/-- **The Rodrigues form** [BDeSS06d, Remark 5.2] (preprint, p. 27): for `β + t + 1 ≠ 0`,
`ψ_{t,1,β}(x) = (−1)^t ∂^t(x(1 + |x|²)^{β+t})`. -/
theorem cliffordJacobiVectorWavelet_eq (t : ℕ) {β : ℝ} (hβ : β + t + 1 ≠ 0) (x : EuclideanPoint m) :
    cliffordJacobiVectorWavelet m t β x =
      (-1 : ℝ) ^ t • smoothDirac^[t] (fun y => gegenbauerWeight (β + t) y • ιₘ y) x := by
  have h := congrFun (iterate_neg_smoothDirac_gegenbauerWeight_vecPolyAct
    (ofClifford_one_mem_homogeneousCliffordSubmodule (m := m)) polynomialMonogenic_ofClifford_one (β + t) X t) x
  have hX : (fun y => gegenbauerWeight (β + t) y •
      cliffordPolynomialRealize m (vecPolyAct X (CliffordPolynomial.ofClifford 1)) y) =
      fun y => gegenbauerWeight (β + t) y • ιₘ y := by
    funext y
    rw [cliffordPolynomialRealize_vecPolyAct, cliffordPolynomialRealize_ofClifford_one, aeval_X, mul_one]
  rw [hX, CliffordAnalysis.iterate_neg_smoothDirac, Pi.smul_apply,
    weightedVectorSeq_X_eq_gegenbauer _ (γ := β + t) hβ, vecPolyAct_C_mul, map_smul, Pi.smul_apply,
    cliffordPolynomialRealize_vecPolyAct_gegenbauer (k := 0)] at h
  rw [h, cliffordJacobiVectorWavelet, cliffordGegenbauerWavelet, smul_comm, add_sub_cancel_right]
  congr 3
  push_cast; ring_nf

/-- **`ψ_{t,β} = ψ^{G}_{t,β} + ψ_{t,1,β}`** [BDeSS06d, Remark 5.2] (preprint, p. 27), for `β + t + 1 ≠ 0`. -/
theorem cliffordJacobiWavelet_radial_eq_add (t : ℕ) {β : ℝ} (hβ : β + t + 1 ≠ 0) (x : EuclideanPoint m) :
    cliffordJacobiWavelet m (CliffordPolynomial.ofClifford 1) 0 t β x =
      cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t β x + cliffordJacobiVectorWavelet m t β x := by
  rw [cliffordJacobiWavelet_eq_gegenbauer _ 0 t hβ, cliffordJacobiVectorWavelet, neg_smul, sub_eq_add_neg]

/-! ## `Spin(m)`-invariance and `L¹ ∩ L²` -/

theorem cliffordCFun_cliffordJacobiVectorWavelet (t : ℕ) (β : ℝ) :
    cliffordCFun (cliffordJacobiVectorWavelet m t β) =
      ((-(1 / (2 * (β + t + 1))) : ℝ) : ℂ) • cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0
        (t + 1) β) := by
  funext x
  rw [Pi.smul_apply, cliffordCFun_apply, cliffordCFun_apply, cliffordJacobiVectorWavelet, map_smul, Complex.coe_smul]

/-- **`ψ_{t,1,β}` is `Spin(m)`-invariant** [BDeSS06d, Remark 5.2] (preprint, p. 28): `s ψ_{t,1,β}(s̄ x s) s̄ = ψ_{t,1,β}(x)`. -/
theorem cliffordSpinRotate_cliffordJacobiVectorWavelet (t : ℕ) (β : ℝ) (s : Spin) :
    cliffordSpinRotate s (cliffordCFun (cliffordJacobiVectorWavelet m t β)) =
      cliffordCFun (cliffordJacobiVectorWavelet m t β) := by
  have h := cliffordSpinRotate_cliffordGegenbauerWavelet_radial (m := m) (t + 1) β s
  rw [cliffordCFun_cliffordJacobiVectorWavelet]
  funext y
  have hy := congrFun h y
  simp only [cliffordSpinRotate, Pi.smul_apply, map_smul] at hy ⊢
  rw [hy]

/-- **`ψ_{t,1,β}` is an `L¹ ∩ L²`-function** [BDeSS06d, Remark 5.2] (preprint, p. 28), for `2t < −2β − m`, `t ≥ 1`. -/
theorem integrable_cliffordJacobiVectorWaveletC {t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m) :
    Integrable (cliffordCFun (cliffordJacobiVectorWavelet m t β)) ∧
      MemLp (cliffordCFun (cliffordJacobiVectorWavelet m t β)) 2 := by
  have h1t : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h := integrable_cliffordGegenbauerWaveletC (ofClifford_one_mem_homogeneousCliffordSubmodule (m := m))
    (t := t + 1) (α := β) (by push_cast; linarith)
  rw [cliffordCFun_cliffordJacobiVectorWavelet]
  exact ⟨h.1.smul _, h.2.const_smul _⟩

/-! ## The Fourier transform -/

/-- **The Fourier transform of `ψ_{t,1,β}`** [BDeSS06d, Remark 5.2] (preprint, p. 28): for `0 < t < (−2β − m)/2`,
`m ≥ 2`, `u ≠ 0`, in the unnormalized transform `ψ̂ = (2π)^{m/2} 𝓕[ψ]`,
`ψ̂_{t,1,β}(u) = (−i)^{t+1} (2π)^{m/2} 2^{β+t+1}/Γ(−β − t) |u|^{−m/2−β−t−1} K_{m/2+β+t+1}(|u|) u^{t+1}`. -/
theorem cliffordHat_cliffordJacobiVectorWavelet (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) {u : E} (hu : u ≠ 0) :
    cliffordHat (cliffordCFun (cliffordJacobiVectorWavelet m t β)) u =
      ((-Complex.I) ^ (t + 1) * (((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (β + t + 1) / Gamma (-β - t) *
        ‖u‖ ^ (-(m : ℝ) / 2 - β - t - 1) * macdonaldK (m / 2 + β + t + 1) ‖u‖ : ℝ) : ℂ)) •
        cliffordC m (ιₘ (WithLp.ofLp u) ^ (t + 1)) := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1t : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hβ1 : β + t + 1 < 0 := add_add_one_neg (k := 0) hm (by push_cast; linarith)
  have hsmul : ∀ (c : ℂ) (f : E → V), cliffordHat (c • f) u = c • cliffordHat f u := fun c f => by
    rw [cliffordHat, cliffordHat, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply]
    rw [smul_comm]
  rw [cliffordCFun_cliffordJacobiVectorWavelet, hsmul,
    cliffordHat_cliffordGegenbauerWavelet_of_two_le hm ofClifford_one_mem_homogeneousCliffordSubmodule
      polynomialMonogenic_ofClifford_one (n := t + 1) (by omega) (α := β) (by push_cast; linarith) hu,
    cliffordPolynomialRealize_ofClifford_one, mul_one, smul_smul]
  congr 1
  have hG : Gamma (-β - t) = (-β - t - 1) * Gamma (-β - t - 1) := by
    have h := Real.Gamma_add_one (s := -β - t - 1) (by linarith)
    rwa [show -β - (t : ℝ) - 1 + 1 = -β - t by ring] at h
  have hG0 : 0 < Gamma (-β - t - 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [show -β - ((t + 1 : ℕ) : ℝ) = -β - t - 1 by push_cast; ring, hG,
    show β + ((t + 1 : ℕ) : ℝ) + 1 = (β + t + 1) + 1 by push_cast; ring,
    show (m : ℝ) / 2 + β + ((t + 1 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) = m / 2 + β + t + 1 by push_cast; ring,
    show -(m : ℝ) / 2 - β - ((t + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = -(m : ℝ) / 2 - β - t - 1 by push_cast; ring,
    Real.rpow_add_one two_ne_zero, Nat.add_zero]
  have hb : β + (t : ℝ) + 1 ≠ 0 := hβ1.ne
  have hbc : (β : ℂ) + t + 1 ≠ 0 := by exact_mod_cast hb
  have hbc' : -(β : ℂ) - t - 1 ≠ 0 := by
    intro h; apply hbc; linear_combination -h
  have hGc : (Gamma (-β - t - 1) : ℂ) ≠ 0 := by exact_mod_cast hG0.ne'
  push_cast
  field_simp
  ring

/-- `(z uⁿ)(z uⁿ)† = |z|² |u|^{2n}`. -/
theorem cliffordCoordMul_smul_cliffordC_ι_pow_dagger (z : ℂ) (x : EuclideanPoint m) (n : ℕ) :
    cliffordCoordMul (z • cliffordC m (ιₘ x ^ n)) (cliffordDagger m (z • cliffordC m (ιₘ x ^ n))) =
      ((‖z‖ ^ 2 * euclideanNormSq x ^ n : ℝ) : ℂ) • cliffordC m 1 := by
  rw [cliffordDagger_smul_cliffordC, cliffordCoordMul_smul_left, cliffordCoordMul_smul_right,
    cliffordCoordMul_cliffordC, smul_smul, Complex.mul_conj', cliffordConj_ι_pow_eq_neg_pow,
    ((Commute.refl (ιₘ x)).neg_right.pow_pow n n).eq, ← cliffordConj_ι_pow_eq_neg_pow, cliffordConj_ι_pow_mul_ι_pow,
    map_smul, ← Complex.coe_smul, smul_smul]
  push_cast; ring_nf

/-- `|z uⁿ|² = |z|² |u|^{2n}`. -/
theorem norm_sq_smul_cliffordC_ι_pow (z : ℂ) (x : EuclideanPoint m) (n : ℕ) :
    ‖z • cliffordC m (ιₘ x ^ n)‖ ^ 2 = ‖z‖ ^ 2 * euclideanNormSq x ^ n := by
  have h := norm_sq_cliffordC_ι_pow_mul x n 1
  rw [mul_one, norm_cliffordC_one_sq, mul_one] at h
  rw [norm_smul, mul_pow, h]

variable (m) in
/-- The modulus `|ψ̂_{t,1,β}(u)|² = (2π)^m (2^{β+t+1}/Γ(−β − t))² r^{−m−2β} K_{m/2+β+t+1}(r)²`, `r = |u|`. -/
def jacobiVectorHatNormSq (t : ℕ) (β r : ℝ) : ℝ :=
  (2 * π) ^ m * (2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 * r ^ (-(m : ℝ) - 2 * β) * macdonaldK (m / 2 + β + t + 1) r ^ 2

theorem cliffordHat_cliffordJacobiVectorWavelet_coeff_sq {t : ℕ} {β : ℝ} {u : E} (hu : u ≠ 0) :
    ‖(-Complex.I) ^ (t + 1) * (((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (β + t + 1) / Gamma (-β - t) *
        ‖u‖ ^ (-(m : ℝ) / 2 - β - t - 1) * macdonaldK (m / 2 + β + t + 1) ‖u‖ : ℝ) : ℂ)‖ ^ 2 *
      euclideanNormSq (WithLp.ofLp u) ^ (t + 1) = jacobiVectorHatNormSq m t β ‖u‖ := by
  have hρ : 0 < ‖u‖ := norm_pos_iff.2 hu
  rw [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    euclideanNormSq_ofLp, jacobiVectorHatNormSq]
  have hpi : ((2 * π) ^ ((m : ℝ) / 2)) ^ 2 = (2 * π) ^ m := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (2 * π) m]
    congr 1; push_cast; ring
  have hr : (‖u‖ ^ (-(m : ℝ) / 2 - β - t - 1)) ^ 2 * (‖u‖ ^ 2) ^ (t + 1) = ‖u‖ ^ (-(m : ℝ) - 2 * β) := by
    rw [← Real.rpow_natCast (‖u‖ ^ _) 2, ← Real.rpow_mul hρ.le, ← pow_mul, ← Real.rpow_natCast ‖u‖ (2 * (t + 1)),
      ← Real.rpow_add hρ]
    congr 1; push_cast; ring
  calc ((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (β + t + 1) / Gamma (-β - t) * ‖u‖ ^ (-(m : ℝ) / 2 - β - t - 1) *
        macdonaldK (m / 2 + β + t + 1) ‖u‖) ^ 2 * (‖u‖ ^ 2) ^ (t + 1)
      = ((2 * π) ^ ((m : ℝ) / 2)) ^ 2 * (2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 *
          ((‖u‖ ^ (-(m : ℝ) / 2 - β - t - 1)) ^ 2 * (‖u‖ ^ 2) ^ (t + 1)) * macdonaldK (m / 2 + β + t + 1) ‖u‖ ^ 2 := by
        ring
    _ = _ := by rw [hpi, hr]

/-- `|ψ̂_{t,1,β}(u)|² = (2π)^m (2^{β+t+1}/Γ(−β − t))² |u|^{−m−2β} K_{m/2+β+t+1}(|u|)²`, `u ≠ 0`. -/
theorem norm_sq_cliffordHat_cliffordJacobiVectorWavelet (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) {u : E} (hu : u ≠ 0) :
    ‖cliffordHat (cliffordCFun (cliffordJacobiVectorWavelet m t β)) u‖ ^ 2 = jacobiVectorHatNormSq m t β ‖u‖ := by
  rw [cliffordHat_cliffordJacobiVectorWavelet hm ht htβ hu, norm_sq_smul_cliffordC_ι_pow,
    cliffordHat_cliffordJacobiVectorWavelet_coeff_sq hu]

/-- **`𝓕[ψ] 𝓕[ψ]†` is radial** [BDeSS06d, Remark 5.2] (preprint, p. 28): with the normalized transform
`𝓕 = (2π)^{−m/2} ̂`, for `u ≠ 0`, `𝓕[ψ_{t,1,β}](u) 𝓕[ψ_{t,1,β}](u)† = (2^{β+t+1}/Γ(−β − t))² |u|^{−m−2β}
K_{m/2+β+t+1}(|u|)²`, a real multiple of `1`. -/
theorem cliffordHat_mul_dagger_cliffordJacobiVectorWavelet (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) {u : E} (hu : u ≠ 0) :
    (((2 * π) ^ m)⁻¹ : ℝ) • cliffordCoordMul (cliffordHat (cliffordCFun (cliffordJacobiVectorWavelet m t β)) u)
        (cliffordDagger m (cliffordHat (cliffordCFun (cliffordJacobiVectorWavelet m t β)) u)) =
      (((2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 * ‖u‖ ^ (-(m : ℝ) - 2 * β) *
        macdonaldK (m / 2 + β + t + 1) ‖u‖ ^ 2 : ℝ) : ℂ) • cliffordC m 1 := by
  rw [cliffordHat_cliffordJacobiVectorWavelet hm ht htβ hu, cliffordCoordMul_smul_cliffordC_ι_pow_dagger,
    cliffordHat_cliffordJacobiVectorWavelet_coeff_sq hu, ← Complex.coe_smul, smul_smul, jacobiVectorHatNormSq]
  congr 1
  have : (0 : ℝ) < (2 * π) ^ m := by positivity
  push_cast
  field_simp

/-! ## Admissibility -/

theorem integrable_jacobiVectorHatNormSq_div (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) :
    Integrable fun u : E => jacobiVectorHatNormSq m t β ‖u‖ / ‖u‖ ^ m := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  refine (integrable_fun_norm_addHaar (μ := (volume : Measure E))
    (f := fun r => jacobiVectorHatNormSq m t β r / r ^ m)).2 ?_
  rw [finrank_euclideanSpace_fin]
  refine IntegrableOn.congr_fun (((integrableOn_rpow_mul_macdonaldK_mul hm ht htβ).2).const_mul
    ((2 * π) ^ m * (2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2)) (fun r (hr : 0 < r) => ?_) measurableSet_Ioi
  rw [smul_eq_mul, jacobiVectorHatNormSq]
  have e : r ^ (m - 1) * r ^ (-(m : ℝ) - 2 * β) / r ^ m = r ^ (-(m : ℝ) - 2 * β - 1) := by
    rw [← Real.rpow_natCast r (m - 1), ← Real.rpow_natCast r m, Nat.cast_sub (by omega)]
    simp only [Real.rpow_def_of_pos hr, ← Real.exp_add, ← Real.exp_sub]
    congr 1; push_cast; ring
  rw [← e]
  ring

/-- **The admissibility integrand is integrable**: `|ψ̂_{t,1,β}(u)|²/|u|ᵐ ∈ L¹`. -/
theorem integrable_norm_sq_cliffordHat_cliffordJacobiVectorWavelet_div (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) :
    Integrable fun u : E => ‖cliffordHat (cliffordCFun (cliffordJacobiVectorWavelet m t β)) u‖ ^ 2 / ‖u‖ ^ m := by
  refine (integrable_jacobiVectorHatNormSq_div hm ht htβ).congr ?_
  filter_upwards [CliffordAnalysis.ae_ne_zero (m := m) (by omega)] with u hu
  rw [norm_sq_cliffordHat_cliffordJacobiVectorWavelet hm ht htβ hu]

/-- **`ψ_{t,1,β}` is admissible** [BDeSS06d, Remark 5.2] (preprint, p. 28): a Clifford wavelet in the sense of the
preprint's reference [7], `0 < t < (−2β − m)/2`, `m ≥ 2`. -/
theorem cliffordHatAdmissible_cliffordJacobiVectorWavelet (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) : CliffordHatAdmissible (cliffordCFun (cliffordJacobiVectorWavelet m t β)) := by
  have hm0 : 0 < m := by omega
  have hint := (integrable_cliffordJacobiVectorWaveletC (m := m) ht htβ).1
  have hdiv := integrable_norm_sq_cliffordHat_cliffordJacobiVectorWavelet_div hm ht htβ
  refine ⟨hint, fun u => ?_, hdiv⟩
  rcases eq_or_ne u 0 with rfl | hu
  · refine ⟨0, ?_⟩
    rw [cliffordHat_zero_eq_zero_of_integrable hm0 (continuous_cliffordHat_of_integrable hint).continuousAt hdiv]
    simp [cliffordCoordMul]
  · refine ⟨jacobiVectorHatNormSq m t β ‖u‖, ?_⟩
    rw [cliffordHat_cliffordJacobiVectorWavelet hm ht htβ hu, cliffordCoordMul_smul_cliffordC_ι_pow_dagger,
      cliffordHat_cliffordJacobiVectorWavelet_coeff_sq hu]

variable (m) in
/-- **The admissibility constant** `C_{t,1,β} = (2π)^m/A_m ∫ 𝓕ψ 𝓕ψ†/|ξ|ᵐ dV(ξ) = A_m^{−1} ∫ |ψ̂(ξ)|²/|ξ|ᵐ dV(ξ)`
[BDeSS06d, Remark 5.2] (preprint, p. 28), `A_m` the area of `S^{m−1}`. -/
def jacobiVectorAdmissibility (t : ℕ) (β : ℝ) : ℝ :=
  (sphereArea m)⁻¹ * cliffordHatAdmissibility m (cliffordCFun (cliffordJacobiVectorWavelet m t β))

/-- **`C_{t,1,β} = (2π)^m/A_m ∫ 𝓕ψ 𝓕ψ†/|ξ|ᵐ dV(ξ)`** [BDeSS06d, Remark 5.2] (preprint, p. 28), a real multiple of `1`,
with `𝓕ψ 𝓕ψ† = (2π)^{−m} ψ̂ ψ̂†`. -/
theorem jacobiVectorAdmissibility_eq_integral (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) :
    (jacobiVectorAdmissibility m t β : ℂ) • cliffordC m 1 = ((2 * π) ^ m / sphereArea m : ℝ) •
      ∫ u : E, (‖u‖ ^ m)⁻¹ • ((((2 * π) ^ m)⁻¹ : ℝ) • cliffordCoordMul
        (cliffordHat (cliffordCFun (cliffordJacobiVectorWavelet m t β)) u)
        (cliffordDagger m (cliffordHat (cliffordCFun (cliffordJacobiVectorWavelet m t β)) u))) := by
  have h2 : (0 : ℝ) < (2 * π) ^ m := by positivity
  simp_rw [smul_comm (‖_‖ ^ m)⁻¹ (((2 * π) ^ m)⁻¹ : ℝ)]
  rw [integral_smul, integral_cliffordHat_mul_dagger_eq (cliffordHatAdmissible_cliffordJacobiVectorWavelet hm ht htβ).real,
    ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, jacobiVectorAdmissibility]
  congr 1
  push_cast
  field_simp

/-- **The admissibility constant in spherical coordinates** [BDeSS06d, Remark 5.2] (preprint, p. 28):
`C_{t,1,β} = (2π)^m 2^{2β+2t+2}/Γ(−β − t)² ∫₀^∞ ρ^{−m−2β−1} K_{m/2+β+t+1}(ρ)² dρ`. -/
theorem jacobiVectorAdmissibility_eq (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m) :
    jacobiVectorAdmissibility m t β = (2 * π) ^ m * 2 ^ (2 * β + 2 * t + 2) / Gamma (-β - t) ^ 2 *
      ∫ ρ in Ioi (0 : ℝ), ρ ^ (-(m : ℝ) - 2 * β - 1) * macdonaldK (m / 2 + β + t + 1) ρ ^ 2 := by
  have hm0 : 0 < m := by omega
  have hA := sphereArea_pos (n := m) hm0
  have hI : cliffordHatAdmissibility m (cliffordCFun (cliffordJacobiVectorWavelet m t β)) =
      ∫ u : E, jacobiVectorHatNormSq m t β ‖u‖ / ‖u‖ ^ m := by
    refine integral_congr_ae ?_
    filter_upwards [CliffordAnalysis.ae_ne_zero (m := m) hm0] with u hu
    rw [norm_sq_cliffordHat_cliffordJacobiVectorWavelet hm ht htβ hu]
  rw [jacobiVectorAdmissibility, hI, integral_norm_eq_sphereArea_mul hm0
    (fun ρ => jacobiVectorHatNormSq m t β ρ / ρ ^ m), ← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) => ?_
  have e : ρ ^ (m - 1) * ρ ^ (-(m : ℝ) - 2 * β) / ρ ^ m = ρ ^ (-(m : ℝ) - 2 * β - 1) := by
    rw [← Real.rpow_natCast ρ (m - 1), ← Real.rpow_natCast ρ m, Nat.cast_sub (by omega)]
    simp only [Real.rpow_def_of_pos hρ, ← Real.exp_add, ← Real.exp_sub]
    congr 1; push_cast; ring
  have e2 : (2 ^ (β + t + 1) / Gamma (-β - t)) ^ 2 = (2 : ℝ) ^ (2 * β + 2 * t + 2) / Gamma (-β - t) ^ 2 := by
    rw [div_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
    congr 2; push_cast; ring
  rw [jacobiVectorHatNormSq, ← e, e2]
  ring

/-- **The admissibility constant is finite** [BDeSS06d, Remark 5.2] (preprint, p. 28): the radial integrand is
integrable on `(0, ∞)`. -/
theorem integrableOn_jacobiVectorAdmissibility (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) :
    IntegrableOn (fun ρ => ρ ^ (-(m : ℝ) - 2 * β - 1) * macdonaldK (m / 2 + β + t + 1) ρ ^ 2) (Ioi 0) :=
  (integrableOn_rpow_mul_macdonaldK_mul hm ht htβ).2

/-- **The admissibility constant is positive**. -/
theorem jacobiVectorAdmissibility_pos (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ} (htβ : 2 * (t : ℝ) < -2 * β - m) :
    0 < jacobiVectorAdmissibility m t β := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [jacobiVectorAdmissibility_eq hm ht htβ]
  have hG := Real.Gamma_pos_of_pos (show 0 < -β - t by linarith)
  have hint : 0 < ∫ ρ in Ioi (0 : ℝ), ρ ^ (-(m : ℝ) - 2 * β - 1) * macdonaldK (m / 2 + β + t + 1) ρ ^ 2 := by
    rw [integral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) => by
      positivity) (integrableOn_jacobiVectorAdmissibility hm ht htβ)]
    refine lt_of_lt_of_le ?_ (measure_mono (μ := volume.restrict (Ioi (0 : ℝ))) (show Ioi (0 : ℝ) ⊆ _ from
      fun r (hr : 0 < r) => ?_))
    · rw [Measure.restrict_apply_self, Real.volume_Ioi]; exact ENNReal.zero_lt_top
    · rw [Function.mem_support]
      have := macdonaldK_pos (m / 2 + β + t + 1) hr
      have := Real.rpow_pos_of_pos hr (-(m : ℝ) - 2 * β - 1)
      positivity
  positivity

/-! ## The transform and the Parseval formula -/

variable (m) in
/-- **The CWT of `ψ_{t,1,β}`** [BDeSS06d, Remark 5.2] (preprint, p. 28):
`T_{t,1,β}[f](a, b) = F_{t,1,β}(a, b) = ⟨ψ^{a,b}_{t,1,β}, f⟩`, `ψ^{a,b}_{t,1,β}(x) = a^{−m/2} ψ_{t,1,β}((x − b)/a)`. -/
def jacobiVectorCWT (t : ℕ) (β : ℝ) (f : E → V) (a : ℝ) (b : E) : V :=
  cliffordWaveletTransform (cliffordCFun (cliffordJacobiVectorWavelet m t β)) f a b

theorem jacobiVectorCWT_eq (t : ℕ) (β : ℝ) (f : E → V) (a : ℝ) (b : E) :
    jacobiVectorCWT m t β f a b = ∫ x, cliffordPairingC m ((a ^ (-(m : ℝ) / 2)) •
      cliffordCFun (cliffordJacobiVectorWavelet m t β) (a⁻¹ • (x - b))) (f x) := rfl

/-- **The unnormalized Parseval identity** [BDeSS06d, Remark 5.2] (preprint, p. 28): for Schwartz `f`, `g`,
`∫_{ℝᵐ} ∫₀^∞ F(a, b)† G(a, b) da/a^{m+1} dV(b) = C_{t,1,β} ⟨f, g⟩`. -/
theorem integral_integral_jacobiVectorCWT_pairing (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) (f g : 𝓢(E, V)) :
    ∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) •
      cliffordPairingC m (jacobiVectorCWT m t β f a b) (jacobiVectorCWT m t β g a b) =
      jacobiVectorAdmissibility m t β • ∫ x, cliffordPairingC m (f x) (g x) := by
  have hm0 : 0 < m := by omega
  have hA := sphereArea_pos (n := m) hm0
  have h := integral_integral_cliffordSpinWaveletTransform_pairing_of_integrable hm
    (cliffordHatAdmissible_cliffordJacobiVectorWavelet hm ht htβ) f g
  have hs : ∀ (h : E → V) (a : ℝ) (b : E) (s : Spin),
      cliffordSpinWaveletTransform (cliffordCFun (cliffordJacobiVectorWavelet m t β)) h a b s =
        jacobiVectorCWT m t β h a b := fun h a b s => by
    rw [cliffordSpinWaveletTransform, cliffordSpinRotate_cliffordJacobiVectorWavelet]; rfl
  simp_rw [hs] at h
  rw [integral_const, spinHaar_real_univ_eq, show (sphereMeasure m).real univ = sphereArea m from rfl] at h
  rw [jacobiVectorAdmissibility, mul_smul, ← h, smul_smul, inv_mul_cancel₀ hA.ne', one_smul]

/-- **The Parseval formula** [BDeSS06d, Remark 5.2] (preprint, p. 28): `T_{t,1,β}` is an isometry,
`[F_{t,1,β}, G_{t,1,β}] = ⟨f, g⟩` with `[F, G] = C_{t,1,β}^{−1} ∫_{ℝᵐ} ∫₀^∞ F(a, b)† G(a, b) da/a^{m+1} dV(b)`, for
Schwartz signals. -/
theorem cliffordWaveletBracket_jacobiVectorCWT (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m) (f g : 𝓢(E, V)) :
    cliffordWaveletBracket (jacobiVectorAdmissibility m t β) (jacobiVectorCWT m t β f) (jacobiVectorCWT m t β g) =
      ∫ x, cliffordPairingC m (f x) (g x) := by
  rw [cliffordWaveletBracket, integral_integral_jacobiVectorCWT_pairing hm ht htβ f g, smul_smul,
    inv_mul_cancel₀ (jacobiVectorAdmissibility_pos hm ht htβ).ne', one_smul]

end CliffordAnalysis

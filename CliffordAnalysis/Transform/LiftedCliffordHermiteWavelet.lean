/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.LiftedCliffordHermite

/-!
# The (generalized) lifted Clifford–Hermite wavelets

[BDeSDeSS08, §§7.2, 8.2]: the **generalized lifted Clifford–Hermite wavelets**

`ψ*_{s,ℓ,k}(x) = (−1)^s ∂^s [xˡ e^{−|x|²/2} P_k(x)] = e^{−|x|²/2} H*_{s,ℓ,k}(x) P_k(x)`

(`liftedHermiteWaveletSchwartz`, Schwartz functions; `k = 0`, `P_0 = 1` gives the lifted wavelets `ψ*_{s,ℓ}` of
§7.2):

* `liftedHermiteWaveletSchwartz_apply` — the two forms of `ψ*_{s,ℓ,k}`;
* `integral_vecPow_mul_liftedHermiteWaveletSchwartz`, `integral_liftedHermiteWaveletSchwartz` — the vanishing moments
  `∫ xʲ ψ*_{s,ℓ,k} = 0`, `j < s`, and zero momentum for `(s, k) ≠ (0, 0)`;
* `unitaryFourier_liftedHermiteWaveletSchwartz` — **[BDeSDeSS08, Lemma 5]**,
  `F[ψ*_{s,ℓ,k}](ξ) = (−i)^{s+k+ℓ} ξ^s H_{ℓ,k}(ξ) P_k(ξ) e^{−|ξ|²/2}`;
* the mother wavelet conditions and the Parseval formula of the CWT with rotations when `P_k P_k†` is scalar, and
  for `k = 0` the `Spin(m)`-invariance and the Parseval formula of the lifted Clifford–Hermite CWT `T_{s,ℓ}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory SchwartzMap Polynomial
open scoped RealInnerProductSpace ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "𝔚" => schwartzDiracWeyl m
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "Spin" => spinGroup (euclideanQuadraticForm m)

/-- The doubled-argument Schwartz wavelet `genCliffordHermiteWaveletSchwartz` of a polynomial `Q` with
`Q(√2 y) = √2^d Q(y)` is `e^{−|x|²/2} H_n(Q)(x)`; no monogenicity is needed. -/
theorem genCliffordHermiteWaveletSchwartz_apply_of_smul {Q : CliffordPolynomial m} {d : ℕ}
    (hQ : ∀ y, cliffordPolynomialRealize m Q (√2 • y) = cliffordPolynomialRealize m ((√2 ^ d) • Q) y) (n : ℕ)
    (x : E) :
    genCliffordHermiteWaveletSchwartz m Q d n x =
      cliffordC m (Real.exp (-euclideanNormSq (WithLp.ofLp x) / 2) •
        cliffordPolynomialRealize m (cliffordHermite n Q) (WithLp.ofLp x)) := by
  have hne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have h1 : cliffordPolynomialRealize m ((doubledHermiteStep m)^[n] Q) (fun j => √2 * x j) =
      (√2 ^ n * √2 ^ d) • cliffordPolynomialRealize m (cliffordHermite n Q) (WithLp.ofLp x) := by
    have h := cliffordPolynomialRealize_iterate_doubledHermiteStep hQ n (WithLp.ofLp x)
    rw [cliffordHermite, map_smul, ← cliffordHermite, map_smul, Pi.smul_apply, smul_smul] at h
    exact h
  rw [genCliffordHermiteWaveletSchwartz, smul_apply, iterate_dirac_gaussPoly, smul_apply, gaussPoly_apply,
    h1, norm_sq_eq_euclideanNormSq_ofLp]
  simp only [map_smul, ← Complex.coe_smul, smul_smul]
  congr 1
  rw [neg_inv, inv_pow, neg_pow]
  push_cast
  have hne' : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne
  field_simp
  ring

section Monogenic

variable {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
include hP

/-- `(c y)ˡ P_k(c y) = c^{k+ℓ} yˡ P_k(y)`. -/
theorem realize_vecPolyAct_X_pow_smul (ℓ : ℕ) (c : ℝ) (y : EuclideanPoint m) :
    cliffordPolynomialRealize m (vecPolyAct (X ^ ℓ) P) (c • y) =
      cliffordPolynomialRealize m ((c ^ (k + ℓ)) • vecPolyAct (X ^ ℓ) P) y := by
  rw [realize_vecPolyAct_X_pow, map_smul, _root_.smul_pow, cliffordPolynomialRealize_smul_of_mem_homogeneous hP,
    map_smul, Pi.smul_apply, realize_vecPolyAct_X_pow, smul_mul_smul_comm, ← pow_add, add_comm]

end Monogenic

variable (m) in
/-- **The generalized lifted Clifford–Hermite wavelet** [BDeSDeSS08, §8.2]
`ψ*_{s,ℓ,k} = (−1)^s ∂^s [xˡ e^{−|x|²/2} P_k(x)]` in `𝓢(ℝᵐ; ℂ_m)`, built as `(−1)^s 2^{−(k+ℓ)/2} ∂^s` of the
doubled-argument Gaussian times `xˡ P_k`; `k = 0`, `P = 1` is the lifted wavelet `ψ*_{s,ℓ}` of §7.2. -/
def liftedHermiteWaveletSchwartz (P : CliffordPolynomial m) (k ℓ s : ℕ) : CliffordSchwartz m :=
  genCliffordHermiteWaveletSchwartz m (vecPolyAct (X ^ ℓ) P) (k + ℓ) s

section Monogenic

variable {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
  (hPm : PolynomialMonogenic P)
include hP

/-- **`ψ*_{s,ℓ,k}(x) = e^{−|x|²/2} H_s(xˡ P_k)(x)`**, the Rodrigues form of [BDeSDeSS08, §8.2]. -/
theorem liftedHermiteWaveletSchwartz_apply_hermite (ℓ s : ℕ) (x : E) :
    liftedHermiteWaveletSchwartz m P k ℓ s x =
      cliffordC m (Real.exp (-euclideanNormSq (WithLp.ofLp x) / 2) •
        cliffordPolynomialRealize m (cliffordHermite s (vecPolyAct (X ^ ℓ) P)) (WithLp.ofLp x)) :=
  genCliffordHermiteWaveletSchwartz_apply_of_smul (fun y => realize_vecPolyAct_X_pow_smul hP ℓ √2 y) s x

include hPm in
/-- **`ψ*_{s,ℓ,k}(x) = e^{−|x|²/2} H*_{s,ℓ,k}(x) P_k(x)`** [BDeSDeSS08, §§7.2, 8.2]. -/
theorem liftedHermiteWaveletSchwartz_apply (ℓ s : ℕ) (x : E) :
    liftedHermiteWaveletSchwartz m P k ℓ s x =
      cliffordC m (Real.exp (-euclideanNormSq (WithLp.ofLp x) / 2) •
        (liftedCliffordHermite m k ℓ s (WithLp.ofLp x) * cliffordPolynomialRealize m P (WithLp.ofLp x))) := by
  rw [liftedHermiteWaveletSchwartz_apply_hermite hP, liftedCliffordHermite_mul_realize hP hPm]

omit hP in
/-- `x^ℓ` times the doubled-argument Gaussian wavelet: `e^{−|x|²/2} (√2 x)ˡ P_k(√2 x) = √2^ℓ xˡ e^{−|x|²/2} P_k(√2 x)`. -/
theorem gaussPoly_vecPolyAct_X_pow (ℓ : ℕ) :
    gaussPoly m (vecPolyAct (X ^ ℓ) P) = ((√2 ^ ℓ : ℝ) : ℂ) • (((𝔚).pos ^ ℓ) (gaussPoly m P)) := by
  ext1 x
  rw [smul_apply, pos_pow_apply, gaussPoly_apply, gaussPoly_apply,
    show (fun j => √2 * x j) = √2 • WithLp.ofLp x from rfl, realize_vecPolyAct_X_pow, map_smul,
    _root_.smul_pow, smul_mul_assoc, map_smul, ← map_smul (cliffordC m) (Real.exp _), cliffordMulC_cliffordC,
    mul_smul_comm, map_smul, Complex.coe_smul, smul_comm]

end Monogenic

/-! ## Moments -/

/-- **The vanishing moments** [BDeSDeSS08, §§7.2, 8.2]: `∫ xʲ ψ*_{s,ℓ,k}(x) dV(x) = 0` for `j < s`. -/
theorem integral_vecPow_mul_liftedHermiteWaveletSchwartz {j s : ℕ} (hjs : j < s) (P : CliffordPolynomial m)
    (k ℓ : ℕ) :
    ∫ x, cliffordCoordMul (cliffordC m (ιₘ (WithLp.ofLp x) ^ j)) (liftedHermiteWaveletSchwartz m P k ℓ s x) = 0 := by
  simp only [liftedHermiteWaveletSchwartz, genCliffordHermiteWaveletSchwartz, smul_apply,
    cliffordCoordMul_smul_right]
  rw [integral_smul, integral_vecPow_mul_dirac_pow hjs, smul_zero]

/-! ## The Fourier transform -/

section Monogenic

variable {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
  (hPm : PolynomialMonogenic P)
include hP hPm

/-- **[BDeSDeSS08, Lemma 5]**: `F[ψ*_{s,ℓ,k}](ξ) = (−i)^{s+k+ℓ} ξ^s H_{ℓ,k}(ξ) P_k(ξ) e^{−|ξ|²/2}`, with
`H_{ℓ,k}(ξ) P_k(ξ) = (−1)^ℓ e^{|ξ|²/2} ∂^ℓ [e^{−|ξ|²/2} P_k(ξ)]` the generalized Clifford–Hermite polynomial,
`m ≥ 1`. -/
theorem unitaryFourier_liftedHermiteWaveletSchwartz (hm : 0 < m) (ℓ s : ℕ) (ξ : E) :
    unitaryFourier _ _ (liftedHermiteWaveletSchwartz m P k ℓ s) ξ =
      ((-Complex.I) ^ (s + k + ℓ) * (Real.exp (-euclideanNormSq (WithLp.ofLp ξ) / 2) : ℂ)) •
        cliffordC m (ιₘ (WithLp.ofLp ξ) ^ s *
          (cliffordHermiteRadial m k ℓ (WithLp.ofLp ξ) * cliffordPolynomialRealize m P (WithLp.ofLp ξ))) := by
  have hF : unitaryFourier _ _ (gaussPoly m P) = (-Complex.I) ^ k • gaussPoly m P := by
    have h := unitaryFourier_cliffordHermiteFunction hP hPm hm 0
    simpa [cliffordHermiteFunction] using h
  have hne : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have hne' : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne
  have hD : ((𝔚).dirac ^ ℓ) (gaussPoly m P) =
      ((-1) ^ ℓ * ((√2 ^ k : ℝ) : ℂ)) • genCliffordHermiteWaveletSchwartz m P k ℓ := by
    rw [genCliffordHermiteWaveletSchwartz, smul_smul]
    have : ((-1) ^ ℓ * ((√2 ^ k : ℝ) : ℂ)) * ((-1) ^ ℓ * ((√2 ^ k : ℝ) : ℂ)⁻¹) = 1 := by
      rw [show ((-1) ^ ℓ * ((√2 ^ k : ℝ) : ℂ)) * ((-1) ^ ℓ * ((√2 ^ k : ℝ) : ℂ)⁻¹) =
        ((-1) ^ ℓ * (-1) ^ ℓ) * (((√2 ^ k : ℝ) : ℂ) * ((√2 ^ k : ℝ) : ℂ)⁻¹) by ring, ← mul_pow,
        mul_inv_cancel₀ (by exact_mod_cast pow_ne_zero k hne)]
      simp
    rw [this, one_smul]
  rw [liftedHermiteWaveletSchwartz, genCliffordHermiteWaveletSchwartz, map_smul, unitaryFourier_dirac_pow,
    gaussPoly_vecPolyAct_X_pow, map_smul, unitaryFourier_pos_pow, hF]
  simp only [map_smul, hD, smul_apply, pos_pow_apply, genCliffordHermiteWaveletSchwartz_apply hP hPm,
    genCliffordHermiteWavelet, cliffordMulC_cliffordC, ← Complex.coe_smul, smul_smul]
  congr 1
  rw [show (-Complex.I) ^ (s + k + ℓ) = (-1) ^ s * Complex.I ^ s * (-Complex.I) ^ k * ((-1) ^ ℓ * Complex.I ^ ℓ) by
    rw [pow_add, pow_add, neg_pow Complex.I s, neg_pow Complex.I ℓ]]
  push_cast
  field_simp
  ring

end Monogenic

/-! ## Zero momentum and the mother wavelet conditions -/

/-- **`ψ*_{s,ℓ,k} ∈ L¹ ∩ L²`** [BDeSDeSS08, §§7.2, 8.2]. -/
theorem integrable_memLp_liftedHermiteWaveletSchwartz (P : CliffordPolynomial m) (k ℓ s : ℕ) :
    Integrable (liftedHermiteWaveletSchwartz m P k ℓ s) ∧ MemLp (liftedHermiteWaveletSchwartz m P k ℓ s) 2 :=
  ⟨(liftedHermiteWaveletSchwartz m P k ℓ s).integrable, (liftedHermiteWaveletSchwartz m P k ℓ s).memLp 2⟩

/-- `cliffordC(A) cliffordC(A)†` for a complex multiple. -/
theorem cliffordCoordMul_smul_cliffordC_dagger (c : ℂ) (A : EuclideanCliffordAlgebra m) :
    cliffordCoordMul (c • cliffordC m A) (cliffordDagger m (c • cliffordC m A)) =
      (Complex.normSq c : ℂ) • cliffordC m (A * cliffordConj A) := by
  rw [cliffordDagger_smul, cliffordDagger_cliffordC, cliffordCoordMul_smul_left, cliffordCoordMul_smul_right,
    cliffordCoordMul_cliffordC, smul_smul, Complex.mul_conj]

/-- `ξ^s H_{ℓ,k}(ξ) Q (ξ^s H_{ℓ,k}(ξ) Q)‾ = r h(|ξ|²)² |ξ|^{2(ℓ mod 2)} |ξ|^{2s}` when `Q Q̄ = r`. -/
theorem ι_pow_mul_cliffordHermiteRadial_mul_conj (x : EuclideanPoint m) (k ℓ s : ℕ) {Q : EuclideanCliffordAlgebra m}
    {r : ℝ} (hQ : Q * cliffordConj Q = r • 1) :
    ιₘ x ^ s * (cliffordHermiteRadial m k ℓ x * Q) * cliffordConj (ιₘ x ^ s * (cliffordHermiteRadial m k ℓ x * Q)) =
      (r * (hermiteRadialProfile (m + 2 * k) ℓ (euclideanNormSq x) ^ 2 * euclideanNormSq x ^ (ℓ % 2)) *
        euclideanNormSq x ^ s) • (1 : EuclideanCliffordAlgebra m) := by
  have hH : cliffordHermiteRadial m k ℓ x * cliffordConj (cliffordHermiteRadial m k ℓ x) =
      (hermiteRadialProfile (m + 2 * k) ℓ (euclideanNormSq x) ^ 2 * euclideanNormSq x ^ (ℓ % 2)) •
        (1 : EuclideanCliffordAlgebra m) := by
    rw [cliffordHermiteRadial_eq_profile_smul, map_smul, smul_mul_smul_comm, ι_pow_mul_cliffordConj_ι_pow, smul_smul]
    congr 1; ring
  rw [cliffordConj_mul, cliffordConj_mul, show ∀ a b c d e f : EuclideanCliffordAlgebra m,
    a * (b * c) * (d * e * f) = a * (b * (c * d) * e) * f from fun a b c d e f => by noncomm_ring, hQ]
  simp only [mul_smul_comm, smul_mul_assoc, mul_one, hH, ι_pow_mul_cliffordConj_ι_pow, smul_smul]

/-- `ιᵃ B ≠ 0` for `x ≠ 0`, `B ≠ 0`. -/
theorem ι_pow_mul_ne_zero {x : EuclideanPoint m} (hx : x ≠ 0) (a : ℕ) {B : EuclideanCliffordAlgebra m} (hB : B ≠ 0) :
    ιₘ x ^ a * B ≠ 0 := by
  intro h
  have h2 := congrArg (fun y => ιₘ x ^ a * y) h
  simp only [← mul_assoc, ι_pow_mul_ι_pow, smul_mul_assoc, one_mul, mul_zero] at h2
  have hN : (-euclideanNormSq x) ^ a ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 (euclideanNormSq_pos hx).ne')
  exact hB ((smul_eq_zero.1 h2).resolve_left hN)

section Monogenic

variable {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
  (hPm : PolynomialMonogenic P)
include hP hPm

/-- `ψ̂*_{s,ℓ,k} = (2π)^{m/2} F[ψ*_{s,ℓ,k}]`, the unnormalized transform. -/
theorem cliffordHat_liftedHermiteWaveletSchwartz (hm : 0 < m) (ℓ s : ℕ) (ξ : E) :
    cliffordHat (liftedHermiteWaveletSchwartz m P k ℓ s) ξ =
      ((((2 * Real.pi) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ((-Complex.I) ^ (s + k + ℓ) *
        (Real.exp (-euclideanNormSq (WithLp.ofLp ξ) / 2) : ℂ))) •
        cliffordC m (ιₘ (WithLp.ofLp ξ) ^ s *
          (cliffordHermiteRadial m k ℓ (WithLp.ofLp ξ) * cliffordPolynomialRealize m P (WithLp.ofLp ξ))) := by
  rw [cliffordHat_eq_unitaryFourier, unitaryFourier_liftedHermiteWaveletSchwartz hP hPm hm, ← Complex.coe_smul,
    smul_smul]

/-- **Zero momentum** [BDeSDeSS08, §§7.2, 8.2]: `∫ ψ*_{s,ℓ,k} = 0` for `(s, k) ≠ (0, 0)`, `m ≥ 1`. -/
theorem integral_liftedHermiteWaveletSchwartz (hm : 0 < m) {ℓ s : ℕ} (h : s ≠ 0 ∨ k ≠ 0) :
    ∫ x, liftedHermiteWaveletSchwartz m P k ℓ s x = 0 := by
  have h0 := integral_cexp_smul_eq_unitaryFourier (liftedHermiteWaveletSchwartz m P k ℓ s) 0
  simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_smul] at h0
  rw [h0, unitaryFourier_liftedHermiteWaveletSchwartz hP hPm hm]
  have hz : ιₘ (WithLp.ofLp (0 : E)) ^ s * (cliffordHermiteRadial m k ℓ (WithLp.ofLp (0 : E)) *
      cliffordPolynomialRealize m P (WithLp.ofLp (0 : E))) = 0 := by
    rcases h with h | h
    · rw [WithLp.ofLp_zero, map_zero, zero_pow h, zero_mul]
    · have : cliffordPolynomialRealize m P (WithLp.ofLp (0 : E)) = 0 := by
        rw [WithLp.ofLp_zero, ← zero_smul ℝ (0 : EuclideanPoint m),
          cliffordPolynomialRealize_smul_of_mem_homogeneous hP, zero_pow h, zero_smul]
      rw [this, mul_zero, mul_zero]
  rw [hz, map_zero, smul_zero, smul_zero]

/-- **`F[ψ*] F[ψ*]†` is scalar valued** when `P_k P_k†` is [BDeSDeSS08, §8.2]. -/
theorem exists_cliffordHat_mul_dagger_liftedHermiteWaveletSchwartz (hm : 0 < m)
    (hPP : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize m P x * cliffordConj (cliffordPolynomialRealize m P x) = r • 1)
    (ℓ s : ℕ) (ξ : E) :
    ∃ r : ℝ, cliffordCoordMul (cliffordHat (liftedHermiteWaveletSchwartz m P k ℓ s) ξ)
      (cliffordDagger m (cliffordHat (liftedHermiteWaveletSchwartz m P k ℓ s) ξ)) = (r : ℂ) • cliffordC m 1 := by
  obtain ⟨r, hr⟩ := hPP (WithLp.ofLp ξ)
  set c : ℂ := (((2 * Real.pi) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * ((-Complex.I) ^ (s + k + ℓ) *
    (Real.exp (-euclideanNormSq (WithLp.ofLp ξ) / 2) : ℂ)) with hc
  set N := euclideanNormSq (WithLp.ofLp ξ)
  refine ⟨Complex.normSq c * (r * (hermiteRadialProfile (m + 2 * k) ℓ N ^ 2 * N ^ (ℓ % 2)) * N ^ s), ?_⟩
  rw [cliffordHat_liftedHermiteWaveletSchwartz hP hPm hm, ← hc, cliffordCoordMul_smul_cliffordC_dagger,
    ι_pow_mul_cliffordHermiteRadial_mul_conj _ _ _ _ hr, map_smul, ← Complex.coe_smul, smul_smul]
  push_cast; rfl

/-- **The mother wavelet conditions** [BDeSDeSS08, §8.2]: for `P_k P_k†` scalar and `(s, k) ≠ (0, 0)`,
`ψ̂* ψ̂*†` is scalar and `∫ |ψ̂*(ξ)|²/|ξ|ᵐ dξ < ∞`. -/
theorem cliffordSpinAdmissible_liftedHermiteWaveletSchwartz (hm : 0 < m)
    (hPP : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize m P x * cliffordConj (cliffordPolynomialRealize m P x) = r • 1)
    {ℓ s : ℕ} (h : s ≠ 0 ∨ k ≠ 0) :
    CliffordSpinAdmissible (liftedHermiteWaveletSchwartz m P k ℓ s) :=
  cliffordSpinAdmissible_of_cliffordHat _ (exists_cliffordHat_mul_dagger_liftedHermiteWaveletSchwartz hP hPm hm hPP ℓ s)
    (integrable_norm_sq_cliffordHat_div_of_integral_eq_zero hm _ (integral_liftedHermiteWaveletSchwartz hP hPm hm h))

/-- `ψ̂*_{s,ℓ,k}` does not vanish identically off the origin when `P_k ≠ 0`. -/
theorem exists_cliffordHat_liftedHermiteWaveletSchwartz_ne_zero (hm : 0 < m)
    (hP0 : ∃ x, cliffordPolynomialRealize m P x ≠ 0) (ℓ s : ℕ) :
    ∃ ξ₀ : E, ξ₀ ≠ 0 ∧ cliffordHat (liftedHermiteWaveletSchwartz m P k ℓ s) ξ₀ ≠ 0 := by
  obtain ⟨u, hu, hPu⟩ : ∃ u : EuclideanPoint m, u ≠ 0 ∧ cliffordPolynomialRealize m P u ≠ 0 := by
    obtain ⟨x, hx⟩ := hP0
    by_cases hx0 : x = 0
    · subst hx0
      have hk : k = 0 := by
        by_contra hk
        apply hx
        rw [← zero_smul ℝ (0 : EuclideanPoint m), cliffordPolynomialRealize_smul_of_mem_homogeneous hP,
          zero_pow hk, zero_smul]
      subst hk
      set v : EuclideanPoint m := Pi.single ⟨0, hm⟩ 1
      have hv : v ≠ 0 := fun h => by simpa [v] using congrFun h ⟨0, hm⟩
      have e : cliffordPolynomialRealize m P (0 : EuclideanPoint m) = cliffordPolynomialRealize m P v := by
        rw [← zero_smul ℝ v, cliffordPolynomialRealize_smul_of_mem_homogeneous hP, pow_zero, one_smul]
      exact ⟨v, hv, e ▸ hx⟩
    · exact ⟨x, hx0, hx⟩
  obtain ⟨c, hc, hH⟩ := exists_cliffordHermiteRadial_smul_ne_zero hu k ℓ
  have hcu : c • u ≠ 0 := smul_ne_zero hc.ne' hu
  refine ⟨WithLp.toLp 2 (c • u), fun h => hcu (by simpa using congrArg WithLp.ofLp h), ?_⟩
  rw [cliffordHat_liftedHermiteWaveletSchwartz hP hPm hm]
  refine smul_ne_zero ?_ fun h0 => ?_
  · refine mul_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < (2 * Real.pi) ^ ((m : ℝ) / 2)).ne')
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 Complex.I_ne_zero)) (by exact_mod_cast (Real.exp_pos _).ne'))
  · have h1 := cliffordC_injective (h0.trans (map_zero _).symm)
    rw [cliffordPolynomialRealize_smul_of_mem_homogeneous hP, cliffordHermiteRadial_eq_profile_smul,
      smul_mul_smul_comm, mul_smul_comm, ← mul_assoc, ← pow_add] at h1
    have hr : hermiteRadialProfile (m + 2 * k) ℓ (euclideanNormSq (c • u)) ≠ 0 := by
      intro h2; apply hH; rw [cliffordHermiteRadial_eq_profile_smul, h2, zero_smul]
    exact ι_pow_mul_ne_zero hcu _ hPu ((smul_eq_zero.1 h1).resolve_left (mul_ne_zero hr (pow_ne_zero _ hc.ne')))

/-- **The admissibility constant is positive** for `P_k P_k†` scalar, `P_k ≠ 0`, `(s, k) ≠ (0, 0)`. -/
theorem cliffordSpinAdmissibility_liftedHermiteWaveletSchwartz_pos (hm : 0 < m)
    (hPP : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize m P x * cliffordConj (cliffordPolynomialRealize m P x) = r • 1)
    (hP0 : ∃ x, cliffordPolynomialRealize m P x ≠ 0) {ℓ s : ℕ} (h : s ≠ 0 ∨ k ≠ 0) :
    0 < cliffordSpinAdmissibility m (liftedHermiteWaveletSchwartz m P k ℓ s) := by
  obtain ⟨ξ₀, hξ₀, h0⟩ := exists_cliffordHat_liftedHermiteWaveletSchwartz_ne_zero hP hPm hm hP0 ℓ s
  exact cliffordSpinAdmissibility_pos_of_cliffordHat_ne_zero
    (cliffordSpinAdmissible_liftedHermiteWaveletSchwartz hP hPm hm hPP h) hξ₀ h0

/-- **The Parseval formula of the generalized lifted Clifford–Hermite CWT** [BDeSDeSS08, §8.2]:
`[T f, T g] = ⟨f, g⟩` for the CWT with rotations, Schwartz signals, `P_k P_k†` scalar, `P_k ≠ 0`,
`(s, k) ≠ (0, 0)`, `m ≥ 2`. -/
theorem cliffordSpinWaveletBracket_liftedHermiteWaveletSchwartz (hm : 2 ≤ m)
    (hPP : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize m P x * cliffordConj (cliffordPolynomialRealize m P x) = r • 1)
    (hP0 : ∃ x, cliffordPolynomialRealize m P x ≠ 0) {ℓ s : ℕ} (h : s ≠ 0 ∨ k ≠ 0) (f g : CliffordSchwartz m) :
    cliffordSpinWaveletBracket m (cliffordSpinAdmissibility m (liftedHermiteWaveletSchwartz m P k ℓ s))
        (cliffordSpinWaveletTransform (liftedHermiteWaveletSchwartz m P k ℓ s) f)
        (cliffordSpinWaveletTransform (liftedHermiteWaveletSchwartz m P k ℓ s) g) =
      ∫ x, cliffordPairingC m (f x) (g x) :=
  cliffordSpinWaveletBracket_eq hm (cliffordSpinAdmissible_liftedHermiteWaveletSchwartz hP hPm (by omega) hPP h)
    (cliffordSpinAdmissibility_liftedHermiteWaveletSchwartz_pos hP hPm (by omega) hPP hP0 h).ne' f g

/-- **The generalized lifted Clifford–Hermite CWT is an isometry** [BDeSDeSS08, §8.2], on Schwartz signals. -/
theorem lintegral_norm_sq_cliffordSpinWaveletTransform_liftedHermiteWaveletSchwartz (hm : 2 ≤ m)
    (hPP : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize m P x * cliffordConj (cliffordPolynomialRealize m P x) = r • 1)
    {ℓ s : ℕ} (h : s ≠ 0 ∨ k ≠ 0) (f : CliffordSchwartz m) :
    ∫⁻ σ, (∫⁻ b, ∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (m + 1))⁻¹ *
        ‖cliffordSpinWaveletTransform (liftedHermiteWaveletSchwartz m P k ℓ s) f a b σ‖ ^ 2)) ∂spinHaar m =
      ENNReal.ofReal (cliffordSpinAdmissibility m (liftedHermiteWaveletSchwartz m P k ℓ s) * ∫ x, ‖f x‖ ^ 2) :=
  lintegral_norm_sq_cliffordSpinWaveletTransform hm
    (cliffordSpinAdmissible_liftedHermiteWaveletSchwartz hP hPm (by omega) hPP h) f

end Monogenic

/-! ## The lifted Clifford–Hermite wavelets and CWT (`k = 0`, `P_0 = 1`) -/

/-- **`ψ*_{s,ℓ}(x) = e^{−|x|²/2} H*_{s,ℓ}(x)`** [BDeSDeSS08, §7.2]. -/
theorem liftedHermiteWaveletSchwartz_one_apply (ℓ s : ℕ) (x : E) :
    liftedHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 ℓ s x =
      cliffordC m (Real.exp (-euclideanNormSq (WithLp.ofLp x) / 2) • liftedCliffordHermite m 0 ℓ s (WithLp.ofLp x)) := by
  rw [liftedHermiteWaveletSchwartz_apply ofClifford_one_mem_homogeneousCliffordSubmodule
    polynomialMonogenic_ofClifford_one, cliffordPolynomialRealize_ofClifford_one, mul_one]

/-- **`ψ*_{s,ℓ}` is scalar valued for `s + ℓ` even and vector valued for `s + ℓ` odd** [BDeSDeSS08, §7.2]. -/
theorem exists_liftedHermiteWaveletSchwartz_one_eq (ℓ s : ℕ) (x : E) :
    ∃ c : ℝ, liftedHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 ℓ s x =
      cliffordC m (c • ιₘ (WithLp.ofLp x) ^ ((s + ℓ) % 2)) := by
  obtain ⟨c, hc⟩ := exists_liftedCliffordHermite_eq_smul (m := m) 0 ℓ s (WithLp.ofLp x)
  exact ⟨Real.exp (-euclideanNormSq (WithLp.ofLp x) / 2) * c, by
    rw [liftedHermiteWaveletSchwartz_one_apply, hc, smul_smul]⟩

/-- **The lifted Clifford–Hermite wavelets are `Spin(m)`-invariant** [BDeSDeSS08, §7.2]:
`σ ψ*_{s,ℓ}(σ̄ x σ) σ̄ = ψ*_{s,ℓ}(x)`. -/
theorem cliffordSpinRotate_liftedHermiteWaveletSchwartz_one (ℓ s : ℕ) (σ : Spin) :
    cliffordSpinRotate σ (liftedHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 ℓ s) =
      liftedHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 ℓ s := by
  funext y
  obtain ⟨x, rfl⟩ : ∃ x, y = spinSandwich σ x := ⟨(spinSandwich σ).symm y, by simp⟩
  rw [cliffordSpinRotate, LinearIsometryEquiv.symm_apply_apply, liftedHermiteWaveletSchwartz_one_apply,
    liftedHermiteWaveletSchwartz_one_apply, cliffordSpinConj_cliffordC, euclideanNormSq_spinSandwich]
  simp only [liftedCliffordHermite, aeval_ι_spinSandwich, mul_smul_comm, smul_mul_assoc]

/-- **[BDeSDeSS08, §7.2]**: `F[ψ*_{s,ℓ}](ξ) = (−i)^{s+ℓ} ξ^s H_ℓ(ξ) e^{−|ξ|²/2}`, `m ≥ 1`. -/
theorem unitaryFourier_liftedHermiteWaveletSchwartz_one (hm : 0 < m) (ℓ s : ℕ) (ξ : E) :
    unitaryFourier _ _ (liftedHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 ℓ s) ξ =
      ((-Complex.I) ^ (s + ℓ) * (Real.exp (-euclideanNormSq (WithLp.ofLp ξ) / 2) : ℂ)) •
        cliffordC m (ιₘ (WithLp.ofLp ξ) ^ s * cliffordHermiteRadial m 0 ℓ (WithLp.ofLp ξ)) := by
  rw [unitaryFourier_liftedHermiteWaveletSchwartz ofClifford_one_mem_homogeneousCliffordSubmodule
    polynomialMonogenic_ofClifford_one hm, cliffordPolynomialRealize_ofClifford_one, mul_one, add_zero]

/-- **`F[ψ*_{s,ℓ}] F[ψ*_{s,ℓ}]†` is radial** [BDeSDeSS08, §7.2]: a real function of `|ξ|` times `1`. -/
theorem exists_unitaryFourier_mul_dagger_liftedHermiteWaveletSchwartz_one (hm : 0 < m) (ℓ s : ℕ) :
    ∃ g : ℝ → ℝ, ∀ ξ : E,
      cliffordCoordMul (unitaryFourier _ _ (liftedHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 ℓ s) ξ)
        (cliffordDagger m
          (unitaryFourier _ _ (liftedHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 ℓ s) ξ)) =
        (g ‖ξ‖ : ℂ) • cliffordC m 1 := by
  refine ⟨fun ρ => Real.exp (-ρ ^ 2 / 2) ^ 2 *
    (1 * (hermiteRadialProfile (m + 2 * 0) ℓ (ρ ^ 2) ^ 2 * (ρ ^ 2) ^ (ℓ % 2)) * (ρ ^ 2) ^ s), fun ξ => ?_⟩
  have h1 : (1 : EuclideanCliffordAlgebra m) * cliffordConj 1 = (1 : ℝ) • 1 := by
    rw [cliffordConj_one, mul_one, one_smul]
  have h := ι_pow_mul_cliffordHermiteRadial_mul_conj (WithLp.ofLp ξ) 0 ℓ s h1
  rw [mul_one] at h
  rw [unitaryFourier_liftedHermiteWaveletSchwartz_one hm, cliffordCoordMul_smul_cliffordC_dagger, h, map_smul,
    ← Complex.coe_smul, smul_smul, ← norm_sq_eq_euclideanNormSq_ofLp]
  congr 1
  rw [Complex.normSq_mul, map_pow, Complex.normSq_neg, Complex.normSq_I, one_pow, one_mul, Complex.normSq_ofReal]
  push_cast; ring

/-- `ψ̂ ψ̂† = (2π)^m F[ψ] F[ψ]†`. -/
theorem cliffordHat_mul_dagger_eq_unitaryFourier (f : CliffordSchwartz m) (u : E) :
    cliffordCoordMul (cliffordHat f u) (cliffordDagger m (cliffordHat f u)) =
      (((2 * Real.pi) ^ m : ℝ) : ℂ) • cliffordCoordMul (unitaryFourier _ _ f u)
        (cliffordDagger m (unitaryFourier _ _ f u)) := by
  rw [cliffordHat_eq_unitaryFourier, ← Complex.coe_smul, cliffordDagger_smul, cliffordCoordMul_smul_left,
    cliffordCoordMul_smul_right, smul_smul, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Real.rpow_add (by positivity), add_halves, Real.rpow_natCast]

variable (m) in
/-- **The lifted Clifford–Hermite CWT** [BDeSDeSS08, §7.2]: `T_{s,ℓ} f(a, b) = F_{s,ℓ}(a, b) =
a^{−m/2} ∫ (ψ*_{s,ℓ}((x − b)/a))† f(x) dV(x)`. -/
def liftedHermiteCWT (ℓ s : ℕ) (f : E → V) (a : ℝ) (b : E) : V :=
  cliffordWaveletTransform (liftedHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 ℓ s) f a b

/-- The lifted Clifford–Hermite CWT as the source writes it. -/
theorem liftedHermiteCWT_eq (ℓ s : ℕ) (f : E → V) (a : ℝ) (b : E) :
    liftedHermiteCWT m ℓ s f a b = ∫ x, cliffordPairingC m ((a ^ (-(m : ℝ) / 2)) •
      liftedHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 ℓ s (a⁻¹ • (x - b))) (f x) := rfl

/-- The transform with rotations of the `Spin(m)`-invariant wavelet does not depend on the rotation. -/
theorem cliffordSpinWaveletTransform_liftedHermiteWaveletSchwartz_one (ℓ s : ℕ) (f : E → V) (a : ℝ) (b : E)
    (σ : Spin) :
    cliffordSpinWaveletTransform (liftedHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 ℓ s) f a b σ =
      liftedHermiteCWT m ℓ s f a b := by
  rw [cliffordSpinWaveletTransform, cliffordSpinRotate_liftedHermiteWaveletSchwartz_one]
  rfl

variable (m) in
/-- **The admissibility constant of the lifted Clifford–Hermite CWT** [BDeSDeSS08, §7.2]:
`C*_{s,ℓ} = A_m^{−1} ∫ |ψ̂*_{s,ℓ}(ξ)|²/|ξ|ᵐ dV(ξ)`. -/
def liftedHermiteAdmissibility (ℓ s : ℕ) : ℝ :=
  (sphereArea m)⁻¹ * cliffordSpinAdmissibility m (liftedHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 ℓ s)

/-- **`C*_{s,ℓ} = (2π)^m/A_m ∫ F[ψ*] F[ψ*]†/|ξ|ᵐ dV(ξ)`** [BDeSDeSS08, §7.2], a real multiple of `1`. -/
theorem liftedHermiteAdmissibility_eq_integral (hm : 0 < m) (ℓ s : ℕ) :
    (liftedHermiteAdmissibility m ℓ s : ℂ) • cliffordC m 1 = ((2 * Real.pi) ^ m / sphereArea m : ℝ) •
      ∫ u : E, (‖u‖ ^ m)⁻¹ • cliffordCoordMul
        (unitaryFourier _ _ (liftedHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 ℓ s) u)
        (cliffordDagger m
          (unitaryFourier _ _ (liftedHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 ℓ s) u)) := by
  have hi := exists_cliffordHat_mul_dagger_liftedHermiteWaveletSchwartz
    ofClifford_one_mem_homogeneousCliffordSubmodule polynomialMonogenic_ofClifford_one hm
    exists_realize_one_mul_conj ℓ s
  have h := integral_cliffordHat_mul_dagger_eq hi
  rw [cliffordHatAdmissibility_eq_cliffordSpinAdmissibility] at h
  simp_rw [cliffordHat_mul_dagger_eq_unitaryFourier, smul_comm ((‖_‖ ^ m)⁻¹ : ℝ) (((2 * Real.pi) ^ m : ℝ) : ℂ)]
    at h
  rw [integral_smul] at h
  have h2π : (0 : ℝ) < (2 * Real.pi) ^ m := by positivity
  have hA := sphereArea_pos (n := m) hm
  have e : (∫ u : E, (‖u‖ ^ m)⁻¹ • cliffordCoordMul
      (unitaryFourier _ _ (liftedHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 ℓ s) u)
      (cliffordDagger m
        (unitaryFourier _ _ (liftedHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 ℓ s) u))) =
      (((2 * Real.pi) ^ m)⁻¹ : ℝ) •
        ((cliffordSpinAdmissibility m (liftedHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 ℓ s) : ℂ) •
          cliffordC m 1) := by
    rw [← h, Complex.coe_smul, smul_smul, inv_mul_cancel₀ h2π.ne', one_smul]
  rw [e, smul_smul, ← Complex.coe_smul, smul_smul, liftedHermiteAdmissibility]
  congr 1
  push_cast
  field_simp

/-- **`C*_{s,ℓ}` is finite and positive** for `s > 0` [BDeSDeSS08, §7.2], `m ≥ 1`. -/
theorem liftedHermiteAdmissibility_pos (hm : 0 < m) {ℓ s : ℕ} (hs : 0 < s) : 0 < liftedHermiteAdmissibility m ℓ s :=
  mul_pos (inv_pos.2 (sphereArea_pos hm)) (cliffordSpinAdmissibility_liftedHermiteWaveletSchwartz_pos
    ofClifford_one_mem_homogeneousCliffordSubmodule polynomialMonogenic_ofClifford_one hm exists_realize_one_mul_conj
    ⟨0, by rw [cliffordPolynomialRealize_ofClifford_one]; exact CliffordAnalysis.euclideanClifford_one_ne_zero⟩
    (Or.inl hs.ne'))

/-- **The lifted Clifford–Hermite CWT is an isometry** [BDeSDeSS08, §7.2]: `[F_{s,ℓ}, G_{s,ℓ}] = ⟨f, g⟩` for Schwartz
signals, `[F, G] = (C*_{s,ℓ})^{−1} ∫_{ℝᵐ} ∫₀^∞ F(a, b)† G(a, b) da/a^{m+1} dV(b)`, `s > 0`, `m ≥ 2`. -/
theorem cliffordWaveletBracket_liftedHermiteCWT (hm : 2 ≤ m) {ℓ s : ℕ} (hs : 0 < s) (f g : CliffordSchwartz m) :
    cliffordWaveletBracket (liftedHermiteAdmissibility m ℓ s) (liftedHermiteCWT m ℓ s f)
      (liftedHermiteCWT m ℓ s g) = ∫ x, cliffordPairingC m (f x) (g x) := by
  have hm0 : 0 < m := by omega
  have hA := sphereArea_pos (n := m) hm0
  have hψ := cliffordSpinAdmissible_liftedHermiteWaveletSchwartz (ℓ := ℓ)
    ofClifford_one_mem_homogeneousCliffordSubmodule polynomialMonogenic_ofClifford_one hm0
    exists_realize_one_mul_conj (Or.inl hs.ne')
  have hC := lt_of_lt_of_eq (mul_pos (sphereArea_pos hm0) (liftedHermiteAdmissibility_pos hm0 (ℓ := ℓ) hs))
    (show sphereArea m * liftedHermiteAdmissibility m ℓ s = cliffordSpinAdmissibility m
      (liftedHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 ℓ s) by
        rw [liftedHermiteAdmissibility, ← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul])
  have h := integral_integral_cliffordSpinWaveletTransform_pairing hm hψ f g
  simp_rw [cliffordSpinWaveletTransform_liftedHermiteWaveletSchwartz_one] at h
  rw [integral_const, spinHaar_real_univ_eq, show (sphereMeasure m).real Set.univ = sphereArea m from rfl] at h
  rw [cliffordWaveletBracket, liftedHermiteAdmissibility]
  set X := ∫ b, ∫ a in Set.Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) •
    cliffordPairingC m (liftedHermiteCWT m ℓ s f a b) (liftedHermiteCWT m ℓ s g a b)
  have hX : X = ((sphereArea m)⁻¹ * cliffordSpinAdmissibility m
      (liftedHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 ℓ s)) • ∫ x, cliffordPairingC m (f x) (g x) := by
    rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ hA.ne', one_smul]
  rw [hX, smul_smul, inv_mul_cancel₀ (mul_pos (inv_pos.2 hA) hC).ne', one_smul]

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.GeneralizedHermitianCliffordHermiteWavelets
public import CliffordAnalysis.Hermitian.UnitaryWaveletParseval
public import CliffordAnalysis.Transform.CliffordJacobiFourier

/-!
# The generalized Hermitean Clifford–Hermite continuous wavelet transforms

[BDeSDeSS09, §§5–8]: the four transforms `T_{(i)}[g](a, B, s) = ∫ (ψ^{(i) a,B,s})† g`, `s ∈ Ũ(n)`, of the mother
wavelets `ghcWavelet₁`, …, `ghcWavelet₄` (`Hermitian/GeneralizedHermitianCliffordHermiteWavelets.lean`), on the
scalar signals, with the Haar measure of `Ũ(n)` (`Hermitian/UnitaryWaveletParseval.lean`):

* `ghcWavelet_admissible` — `|𝓕ψ^{(i)}(u)|²/|u|^{2n}` is integrable;
* `cliffordSpinAdmissibility_ghcWavelet` — **the admissibility constants**:
  `C_ψ^{(1)} = (2π)^{2n}(2p + k + ℓ)!/8 ∫_{S^{2n−1}} |ξ P(ξ)|² dσ`, `C_ψ^{(2)}` with `ξ†P(ξ)`,
  `C_ψ^{(3)} = (2π)^{2n}(2p + k + ℓ + 1)!/32 ∫ |ξ†ξ P(ξ)|² dσ` and `C_ψ^{(4)}` with `ξξ†P(ξ)`, the paper's
  `C_{(1)}`, `C_{(3)}` up to the factor `(−2i)ⁿ` of `dB ∧ dB† = (−2i)ⁿ dV(B)`;
* `ghcCWT_parseval`, `ghcCWT_isometry`, `ghcCWT_reconstruction` — the Parseval formula, the isometry and the
  reconstruction for scalar signals.
* `exists_ghcWavelet_admissibility_eq_zero` — the printed constants with `∫ |P|² dS` fail: for `n = 1` and
  `P = 𝔣₁`, `zP = 0` and `C_ψ^{(1)} = C_ψ^{(3)} = 0`, while `∫ |𝔣₁|² dσ > 0`;
* `exists_unitarySpin_smoothSpinH_ghcWavelet₁_ne` — p. 19, corrected: for the constant `P = e₁` and `s = s_J²`,
  `H(s)[ψ^{(1)}] = −ψ^{(1)} ≠ ψ^{(1)}` (`ψ^{(1)} = ψ_{2p+1}^{(1)} e₁` with `ψ_{2p+1}^{(1)}` invariant).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real SchwartzMap FourierTransform Set
open ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem
open scoped ENNReal TensorProduct

namespace CliffordAnalysis

/-! ## The admissibility constants -/

/-- **`C_ψ = (2π)^m ∫ |F[ψ](u)|²/|u|^m du`** in the unitary Fourier transform. -/
theorem cliffordSpinAdmissibility_eq_unitaryFourier {m : ℕ} (ψ : CliffordSchwartz m) :
    cliffordSpinAdmissibility m ψ = (2 * π) ^ m * ∫ u, ‖unitaryFourier _ _ ψ u‖ ^ 2 / ‖u‖ ^ m := by
  have h : (((2 * π) ^ ((m : ℝ) / 2) : ℝ)) ^ 2 = (2 * π) ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
    congr 1; push_cast; ring
  rw [cliffordSpinAdmissibility_eq_cliffordHat, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only
  rw [cliffordHat_eq_unitaryFourier, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), h]
  ring

/-- `|𝓕ψ(u)|²/|u|^m` is integrable when `|F[ψ](u)|²/|u|^m` is. -/
private theorem integrable_fourier_of_unitaryFourier {m : ℕ} (ψ : CliffordSchwartz m)
    (h : Integrable fun u : EuclideanSpace ℝ (Fin m) => ‖unitaryFourier _ _ ψ u‖ ^ 2 / ‖u‖ ^ m) :
    Integrable fun u : EuclideanSpace ℝ (Fin m) => ‖𝓕 ψ u‖ ^ 2 / ‖u‖ ^ m := by
  have h2 := (h.comp_smul (by positivity : (2 * π : ℝ) ≠ 0)).const_mul ((2 * π) ^ (2 * m))
  refine h2.congr (Filter.Eventually.of_forall fun u => ?_)
  have hp : (0 : ℝ) < 2 * π := by positivity
  have h : (((2 * π) ^ ((m : ℝ) / 2) : ℝ)) ^ 2 = (2 * π) ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, ← Real.rpow_natCast]
    congr 1; push_cast; ring
  have e1 : ‖𝓕 ψ u‖ = (2 * π) ^ ((m : ℝ) / 2) * ‖unitaryFourier _ _ ψ ((2 * π) • u)‖ := by
    rw [fourier_eq_cliffordHat, cliffordHat_eq_unitaryFourier, norm_smul, Real.norm_of_nonneg (by positivity)]
  have e2 : ‖(2 * π) • u‖ = 2 * π * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hp.le]
  show (2 * π) ^ (2 * m) * (‖unitaryFourier _ _ ψ ((2 * π) • u)‖ ^ 2 / ‖(2 * π) • u‖ ^ m) = ‖𝓕 ψ u‖ ^ 2 / ‖u‖ ^ m
  rw [e1, e2, mul_pow (2 * π) ‖u‖, mul_pow ((2 * π) ^ ((m : ℝ) / 2) : ℝ) _ 2, h]
  rcases eq_or_ne u 0 with rfl | hu
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · simp [zero_pow hm.ne']
  · have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
    field_simp
    ring

section Wavelets

variable {n : ℕ}

local notation "𝔚" => schwartzDiracWeyl (n + n)
local notation "𝒮" => smoothDiracWeylC (n + n)
local notation "𝔼" => EuclideanSpace ℝ (Fin (n + n))
local notation "V" => CliffordCoordVec (n + n)

private theorem smoothOneC_eq_coordOf (ξ : 𝔼) : smoothOneC (n + n) ξ = coordOf 1 := by
  rw [smoothOneC_apply, show (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) = (1 : ℂ) ⊗ₜ 1 from rfl, coordOf_tmul,
    one_smul]

private theorem zAt_smul (r : ℝ) (ξ : 𝔼) : zAt (r • ξ) = fun j => (r : ℂ) * zAt ξ j := by
  funext j; simp [zAt]; ring

open Polynomial in
/-- **`a(½|z|²)` at a point**: `(a(½|z|²) g)(ξ) = a(½|ξ|²) g(ξ)`. -/
theorem radOp_apply_eval (a : ℂ[X]) (g : cliffordSmoothFun (n + n)) (ξ : 𝔼) :
    (𝒮).radOp a g ξ = a.eval ((‖ξ‖ ^ 2 / 2 : ℝ) : ℂ) • g ξ := by
  induction a using Polynomial.induction_on with
  | C c => rw [DiracWeylSystem.radOp_C, eval_C]; rfl
  | add a b ha hb => rw [DiracWeylSystem.radOp_add, LinearMap.add_apply, cliffordSmoothFun.add_apply, ha, hb,
      eval_add, add_smul]
  | monomial k c ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ X, DiracWeylSystem.radOp_X_mul, mul_apply_eq_comp,
      DiracWeylSystem.halfNormSq, LinearMap.smul_apply, cliffordSmoothFun.smul_apply, hNormSq_apply, ih,
      sum_zAt_mul_conj, smul_smul, smul_smul]
    simp only [eval_mul, eval_X, eval_C, eval_pow]
    congr 1
    push_cast
    ring

/-- `z(r ξ) = r z(ξ)`. -/
theorem hz_smoothOneC_smul (r : ℝ) (ξ : 𝔼) :
    (𝒮).hz (smoothOneC (n + n)) (r • ξ) = ((r ^ 1 : ℝ) : ℂ) • (𝒮).hz (smoothOneC (n + n)) ξ := by
  rw [hz_apply_of_eq (smoothOneC_eq_coordOf _), hz_apply_of_eq (smoothOneC_eq_coordOf _), zAt_smul, pow_one,
    ← coordOf_smul, ← smul_mul_assoc]
  congr 2
  simp only [CliffordGens.hvec, Finset.smul_sum, smul_smul]

/-- `z†(r ξ) = r z†(ξ)`. -/
theorem hzDagger_smoothOneC_smul (r : ℝ) (ξ : 𝔼) :
    (𝒮).hzDagger (smoothOneC (n + n)) (r • ξ) = ((r ^ 1 : ℝ) : ℂ) • (𝒮).hzDagger (smoothOneC (n + n)) ξ := by
  rw [hzDagger_apply_of_eq (smoothOneC_eq_coordOf _), hzDagger_apply_of_eq (smoothOneC_eq_coordOf _), zAt_smul,
    pow_one, ← coordOf_smul, ← smul_mul_assoc]
  congr 2
  simp only [CliffordGens.hvecDagger, Finset.smul_sum, smul_smul, map_mul, Complex.conj_ofReal]

private theorem mul_smoothOneC_smul {T U : Module.End ℂ (cliffordSmoothFun (n + n))} (hT : IsLeftMulOp T)
    {e f : ℕ} (hT1 : ∀ (r : ℝ) (ξ : 𝔼), T (smoothOneC (n + n)) (r • ξ) = ((r ^ e : ℝ) : ℂ) • T (smoothOneC (n + n)) ξ)
    (hU1 : ∀ (r : ℝ) (ξ : 𝔼), U (smoothOneC (n + n)) (r • ξ) = ((r ^ f : ℝ) : ℂ) • U (smoothOneC (n + n)) ξ)
    (r : ℝ) (ξ : 𝔼) :
    (T * U) (smoothOneC (n + n)) (r • ξ) = ((r ^ (e + f) : ℝ) : ℂ) • (T * U) (smoothOneC (n + n)) ξ := by
  simp only [mul_apply_eq_comp]
  rw [hT _ (r • ξ), hT _ ξ, hT1, hU1, cliffordCoordMul_smul_left, cliffordCoordMul_smul_right, smul_smul, pow_add]
  push_cast; ring_nf

variable {Q₁ Q₂ : CliffordPolynomial (n + n)} {k ℓ : ℕ}

section Monogenic

variable (hQ₁ : Q₁ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ)) (hQ₁m : PolynomialMonogenic Q₁)
  (hQ₂ : Q₂ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ)) (hQ₂m : PolynomialMonogenic Q₂)

include hQ₁ hQ₂ in
/-- `P(r ξ) = r^{k+ℓ} P(ξ)`. -/
theorem realizeC_smul (r : ℝ) (ξ : 𝔼) :
    realizeC Q₁ Q₂ (r • ξ) = ((r ^ (k + ℓ) : ℝ) : ℂ) • realizeC Q₁ Q₂ ξ := by
  rw [realizeC_apply, realizeC_apply, cliffordC_realize_smul hQ₁, cliffordC_realize_smul hQ₂, smul_add,
    ← Complex.coe_smul, ← Complex.coe_smul, smul_comm Complex.I]

include hQ₁ hQ₂ in
private theorem leftMul_realizeC_norm_sq {T : Module.End ℂ (cliffordSmoothFun (n + n))} (hL : IsLeftMulOp T) {e : ℕ}
    (hT1 : ∀ (r : ℝ) (ξ : 𝔼), T (smoothOneC (n + n)) (r • ξ) = ((r ^ e : ℝ) : ℂ) • T (smoothOneC (n + n)) ξ)
    (c : ℝ) (r : ℝ) (hr : 0 < r) (ξ : 𝔼) :
    c * ‖T (realizeC Q₁ Q₂) (r • ξ)‖ ^ 2 = r ^ (2 * (e + (k + ℓ))) * (c * ‖T (realizeC Q₁ Q₂) ξ‖ ^ 2) := by
  rw [hL, hL _ ξ, hT1, realizeC_smul hQ₁ hQ₂, cliffordCoordMul_smul_left, cliffordCoordMul_smul_right, smul_smul,
    norm_smul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  ring

include hQ₁ hQ₁m hQ₂ hQ₂m in
private theorem leftMul_normSq_gaussRealize_apply {T : Module.End ℂ (CliffordSchwartz (n + n))}
    {T' : Module.End ℂ (cliffordSmoothFun (n + n))} (hI : IntertwinesC toSmoothC T T') (hL : IsLeftMulOp T')
    (p : ℕ) (u : 𝔼) :
    T (((𝔚).normSq ^ p) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ))) u =
      (((‖u‖ ^ 2) ^ p * Real.exp (-(‖u‖ ^ 2) / 2) : ℝ) : ℂ) • T' (realizeC Q₁ Q₂) u := by
  rw [← toSmoothC_apply, hI.apply, hL, toSmoothC_normSq_pow, normSq_pow_smoothC_apply,
    toSmoothC_gaussRealize hQ₁ hQ₁m hQ₂ hQ₂m, gaussianMulC_apply, smul_smul, cliffordCoordMul_smul_right, ← hL]
  push_cast
  ring_nf

private theorem norm_sq_admissibility_integrand (c : ℂ) (p : ℕ) (u : 𝔼) (v : V) :
    ‖(c * (((‖u‖ ^ 2) ^ p * Real.exp (-(‖u‖ ^ 2) / 2) : ℝ) : ℂ)) • v‖ ^ 2 / ‖u‖ ^ (n + n) =
      ‖u‖ ^ (4 * p) * Real.exp (-‖u‖ ^ 2) * (‖c‖ ^ 2 * ‖v‖ ^ 2) / ‖u‖ ^ (n + n) := by
  rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h : Real.exp (-(‖u‖ ^ 2) / 2) ^ 2 = Real.exp (-‖u‖ ^ 2) := by
    rw [sq, ← Real.exp_add]; ring_nf
  congr 1
  rw [mul_pow, mul_pow, mul_pow, h, ← pow_mul, ← pow_mul]
  ring

include hQ₁ hQ₁m hQ₂ hQ₂m in
/-- The admissibility of a mother wavelet with `F[ψ] = c T(|u|^{2p} e^{−|u|²/2} P)`, `T` a left multiplication
homogeneous of degree `e ≥ 1`. -/
private theorem admissibility_of_leftMul (hn : 0 < n) {ψ : CliffordSchwartz (n + n)} {c : ℂ} {p e : ℕ}
    {T : Module.End ℂ (CliffordSchwartz (n + n))} {T' : Module.End ℂ (cliffordSmoothFun (n + n))}
    (hI : IntertwinesC toSmoothC T T') (hL : IsLeftMulOp T')
    (hT1 : ∀ (r : ℝ) (ξ : 𝔼), T' (smoothOneC (n + n)) (r • ξ) = ((r ^ e : ℝ) : ℂ) • T' (smoothOneC (n + n)) ξ)
    (he : 0 < e) (hψ : unitaryFourier _ _ ψ = c • T (((𝔚).normSq ^ p) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ)))) :
    Integrable (fun u : 𝔼 => ‖𝓕 ψ u‖ ^ 2 / ‖u‖ ^ (n + n)) ∧
      cliffordSpinAdmissibility (n + n) ψ = (2 * π) ^ (n + n) *
        (‖c‖ ^ 2 * ((2 * p + e + (k + ℓ) - 1).factorial / 2)) *
          ∫ ω, ‖T' (realizeC Q₁ Q₂) ω‖ ^ 2 ∂sphereMeasure (n + n) := by
  set F : 𝔼 → ℝ := fun u => ‖c‖ ^ 2 * ‖T' (realizeC Q₁ Q₂) u‖ ^ 2
  have hF : Continuous F :=
    continuous_const.mul ((mem_cliffordSmoothFun.1 (T' (realizeC Q₁ Q₂)).2).continuous.norm.pow 2)
  have hhom : ∀ r : ℝ, 0 < r → ∀ x, F (r • x) = r ^ (2 * (e + (k + ℓ))) * F x :=
    fun r hr x => leftMul_realizeC_norm_sq hQ₁ hQ₂ hL hT1 _ r hr x
  have hpt : ∀ u : 𝔼, ‖unitaryFourier _ _ ψ u‖ ^ 2 / ‖u‖ ^ (n + n) =
      ‖u‖ ^ (4 * p) * Real.exp (-‖u‖ ^ 2) * F u / ‖u‖ ^ (n + n) := fun u => by
    rw [hψ, smul_apply, leftMul_normSq_gaussRealize_apply hQ₁ hQ₁m hQ₂ hQ₂m hI hL, smul_smul,
      norm_sq_admissibility_integrand]
  have hqk : 0 < 4 * p + 2 * (e + (k + ℓ)) := by omega
  have hint := integrable_gauss_homogeneous (by omega : 0 < n + n) hF hhom hqk
  refine ⟨integrable_fourier_of_unitaryFourier ψ (by simp_rw [hpt]; exact hint), ?_⟩
  rw [cliffordSpinAdmissibility_eq_unitaryFourier]
  simp_rw [hpt]
  rw [integral_gauss_homogeneous (by omega : 0 < n + n) F hhom hqk, integral_const_mul]
  have hg : (((4 * p + 2 * (e + (k + ℓ)) : ℕ) : ℝ) / 2) = ((2 * p + e + (k + ℓ) - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hg, Real.Gamma_nat_eq_factorial]
  ring

private theorem norm_odd_const (p k ℓ : ℕ) : ‖(-1 : ℂ) ^ p * (Complex.I / 2) * (-Complex.I) ^ (k + ℓ)‖ ^ 2 = 1 / 4 := by
  simp [norm_pow, norm_neg, Complex.norm_I]
  norm_num

private theorem norm_even_const (p k ℓ : ℕ) : ‖(-1 : ℂ) ^ (p + 1) * (1 / 4) * (-Complex.I) ^ (k + ℓ)‖ ^ 2 = 1 / 16 := by
  simp [norm_pow, norm_neg, Complex.norm_I]
  norm_num

include hQ₁ hQ₁m hQ₂ hQ₂m in
/-- **The admissibility of the four mother wavelets and their constants** [BDeSDeSS09, §§6–7]: for `n ≥ 1`,
`|𝓕ψ^{(i)}(u)|²/|u|^{2n}` is integrable, and with `P = Q₁ + iQ₂`,
`C_ψ^{(1)} = (2π)^{2n}(2p + k + ℓ)!/8 ∫_{S^{2n−1}} |ξ P(ξ)|² dσ(ξ)`, `C_ψ^{(2)} = (2π)^{2n}(2p + k + ℓ)!/8 ∫ |ξ†P(ξ)|² dσ`,
`C_ψ^{(3)} = (2π)^{2n}(2p + k + ℓ + 1)!/32 ∫ |ξ†ξ P(ξ)|² dσ`, `C_ψ^{(4)} = (2π)^{2n}(2p + k + ℓ + 1)!/32 ∫ |ξξ†P(ξ)|² dσ`,
`ξ = z(ξ)` the Hermitean vector variable. -/
theorem ghcWavelet_admissibility (hn : 0 < n) (p : ℕ) :
    (Integrable (fun u : 𝔼 => ‖𝓕 (ghcWavelet₁ Q₁ Q₂ k ℓ p) u‖ ^ 2 / ‖u‖ ^ (n + n)) ∧
      cliffordSpinAdmissibility (n + n) (ghcWavelet₁ Q₁ Q₂ k ℓ p) = (2 * π) ^ (n + n) *
        ((2 * p + k + ℓ).factorial / 8) * ∫ ω, ‖(𝒮).hz (realizeC Q₁ Q₂) ω‖ ^ 2 ∂sphereMeasure (n + n)) ∧
    (Integrable (fun u : 𝔼 => ‖𝓕 (ghcWavelet₂ Q₁ Q₂ k ℓ p) u‖ ^ 2 / ‖u‖ ^ (n + n)) ∧
      cliffordSpinAdmissibility (n + n) (ghcWavelet₂ Q₁ Q₂ k ℓ p) = (2 * π) ^ (n + n) *
        ((2 * p + k + ℓ).factorial / 8) * ∫ ω, ‖(𝒮).hzDagger (realizeC Q₁ Q₂) ω‖ ^ 2 ∂sphereMeasure (n + n)) ∧
    (Integrable (fun u : 𝔼 => ‖𝓕 (ghcWavelet₃ Q₁ Q₂ k ℓ p) u‖ ^ 2 / ‖u‖ ^ (n + n)) ∧
      cliffordSpinAdmissibility (n + n) (ghcWavelet₃ Q₁ Q₂ k ℓ p) = (2 * π) ^ (n + n) *
        ((2 * p + k + ℓ + 1).factorial / 32) *
          ∫ ω, ‖(𝒮).hzDagger ((𝒮).hz (realizeC Q₁ Q₂)) ω‖ ^ 2 ∂sphereMeasure (n + n)) ∧
    (Integrable (fun u : 𝔼 => ‖𝓕 (ghcWavelet₄ Q₁ Q₂ k ℓ p) u‖ ^ 2 / ‖u‖ ^ (n + n)) ∧
      cliffordSpinAdmissibility (n + n) (ghcWavelet₄ Q₁ Q₂ k ℓ p) = (2 * π) ^ (n + n) *
        ((2 * p + k + ℓ + 1).factorial / 32) *
          ∫ ω, ‖(𝒮).hz ((𝒮).hzDagger (realizeC Q₁ Q₂)) ω‖ ^ 2 ∂sphereMeasure (n + n)) := by
  obtain ⟨f1, f2, f3, f4, -⟩ := unitaryFourier_ghcWavelet hQ₁ hQ₁m hQ₂ hQ₂m hn p (k := k) (ℓ := ℓ)
  obtain ⟨iz, izd, -, -⟩ := intertwinesC_toSmoothC_herm (n := n)
  have h1 := admissibility_of_leftMul hQ₁ hQ₁m hQ₂ hQ₂m hn iz isLeftMulOp_hz hz_smoothOneC_smul one_pos f1
  have h2 := admissibility_of_leftMul hQ₁ hQ₁m hQ₂ hQ₂m hn izd isLeftMulOp_hzDagger hzDagger_smoothOneC_smul
    one_pos f2
  have h3 := admissibility_of_leftMul hQ₁ hQ₁m hQ₂ hQ₂m hn (izd.mul iz) (isLeftMulOp_hzDagger.mul isLeftMulOp_hz)
    (mul_smoothOneC_smul isLeftMulOp_hzDagger hzDagger_smoothOneC_smul hz_smoothOneC_smul) (by norm_num) f3
  have h4 := admissibility_of_leftMul hQ₁ hQ₁m hQ₂ hQ₂m hn (iz.mul izd) (isLeftMulOp_hz.mul isLeftMulOp_hzDagger)
    (mul_smoothOneC_smul isLeftMulOp_hz hz_smoothOneC_smul hzDagger_smoothOneC_smul) (by norm_num) f4
  rw [norm_odd_const] at h1 h2
  rw [norm_even_const] at h3 h4
  simp only [mul_apply_eq_comp] at h3 h4
  have e1 : 2 * p + 1 + (k + ℓ) - 1 = 2 * p + k + ℓ := by omega
  have e2 : 2 * p + 2 + (k + ℓ) - 1 = 2 * p + k + ℓ + 1 := by omega
  rw [e1] at h1 h2
  rw [e2] at h3 h4
  exact ⟨⟨h1.1, h1.2.trans (by ring)⟩, ⟨h2.1, h2.2.trans (by ring)⟩, ⟨h3.1, h3.2.trans (by ring)⟩,
    ⟨h4.1, h4.2.trans (by ring)⟩⟩

end Monogenic

end Wavelets

/-! ## Constant `P` -/

section Constant

variable {m : ℕ}

/-- `P = a + i b` for constant `Q₁ = a`, `Q₂ = b`. -/
private theorem realizeC_ofClifford (a b : EuclideanCliffordAlgebra m) :
    realizeC (CliffordPolynomial.ofClifford a) (CliffordPolynomial.ofClifford b) =
      smoothConst (coordOf ((1 : ℂ) ⊗ₜ a + Complex.I ⊗ₜ b)) :=
  cliffordSmoothFun.ext fun x => by
    rw [realizeC_apply, smoothConst_apply, ← coordEquiv_apply, map_add, coordEquiv_apply, coordEquiv_apply,
      coordOf_tmul, coordOf_tmul, one_smul]
    simp [CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul]

end Constant

/-! ## The printed constants `C_{(1)}`, `C_{(3)}` (§6, p. 21, §7.2, p. 23) -/

section Printed

local notation "𝔈" => complexEucGens (1 + 1)

/-- `½e₁ − (i/2)e₂ = 𝔣₁`. -/
private theorem realizeC_witt_zero :
    realizeC (CliffordPolynomial.ofClifford ((1 / 2 : ℝ) • euclideanCliffordGenerator (0 : Fin (1 + 1))))
      (CliffordPolynomial.ofClifford ((-(1 / 2) : ℝ) • euclideanCliffordGenerator (1 : Fin (1 + 1)))) =
        smoothConst (coordOf ((𝔈).witt 0)) := by
  rw [realizeC_ofClifford, CliffordGens.witt_eq]
  congr 2
  simp only [complexEucGens, TensorProduct.tmul_smul]
  rw [show Fin.castAdd 1 (0 : Fin 1) = 0 from rfl, show Fin.natAdd 1 (0 : Fin 1) = 1 from rfl,
    show Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] euclideanCliffordGenerator (1 : Fin (1 + 1))) =
      Complex.I ⊗ₜ euclideanCliffordGenerator 1 by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
  module

/-- `𝔣₁ ≠ 0`. -/
private theorem witt_zero_ne_zero : (𝔈).witt 0 ≠ 0 := by
  intro h
  have := (𝔈).witt_mul_wittDagger_add 0 0
  simp only [h, zero_mul, mul_zero, add_zero, ite_true] at this
  have h1 := congrArg coordOf this
  rw [show (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (1 + 1)) = (1 : ℂ) ⊗ₜ 1 from rfl, coordOf_tmul, one_smul,
    ← coordEquiv_apply, map_zero] at h1
  exact one_ne_zero (cliffordC_injective (h1.symm.trans (map_zero _).symm))

/-- `z𝔣₁ = 0` for `n = 1`. -/
private theorem hz_realizeC_witt_zero : (smoothDiracWeylC (1 + 1)).hz (smoothConst (coordOf ((𝔈).witt 0))) = 0 :=
  cliffordSmoothFun.ext fun ξ => by
    rw [hz_apply_of_eq (smoothConst_apply _ ξ), CliffordGens.hvec, Fin.sum_univ_one, smul_mul_assoc,
      CliffordGens.witt_mul_self, smul_zero, ← coordEquiv_apply, map_zero]
    rfl

/-- `𝔣₁ ≠ 0` in coordinates. -/
private theorem coordOf_witt_zero_ne_zero : coordOf ((𝔈).witt 0) ≠ 0 := fun h =>
  witt_zero_ne_zero ((coordEquiv (1 + 1)).injective (by rw [coordEquiv_apply, h, map_zero]))

/-- **[BDeSDeSS09, §6, p. 21, and §7.2, p. 23]: the printed `C_{(1)}`, `C_{(3)}` with `∫ |P|² dS` fail**: for
`n = 1`, `k = ℓ = 0` and `P = 𝔣₁` (`Q₁ = ½e₁`, `Q₂ = −½e₂`), `zP = 0`, so `C_ψ = 0` for types one and three
(`ghcWavelet_admissibility`), while `(2π)^{2n}(2p)!/8 ∫ |P|² dσ` and `(2π)^{2n}(2p + 1)!/32 ∫ |P|² dσ` are positive. -/
theorem exists_ghcWavelet_admissibility_eq_zero :
    ∃ Q₁ Q₂ : CliffordPolynomial (1 + 1), Q₁ ∈ homogeneousCliffordSubmodule (1 + 1) (0 + 0) ∧
      PolynomialMonogenic Q₁ ∧ Q₂ ∈ homogeneousCliffordSubmodule (1 + 1) (0 + 0) ∧ PolynomialMonogenic Q₂ ∧
      (smoothDiracWeylC (1 + 1)).IsHSphericalMonogenic (realizeC Q₁ Q₂) 0 0 ∧ ∀ p : ℕ,
        cliffordSpinAdmissibility (1 + 1) (ghcWavelet₁ Q₁ Q₂ 0 0 p) = 0 ∧
        cliffordSpinAdmissibility (1 + 1) (ghcWavelet₃ Q₁ Q₂ 0 0 p) = 0 ∧
        0 < (2 * π) ^ (1 + 1) * ((2 * p + 0 + 0).factorial / 8) *
          ∫ ω, ‖realizeC Q₁ Q₂ ω‖ ^ 2 ∂sphereMeasure (1 + 1) ∧
        0 < (2 * π) ^ (1 + 1) * ((2 * p + 0 + 0 + 1).factorial / 32) *
          ∫ ω, ‖realizeC Q₁ Q₂ ω‖ ^ 2 ∂sphereMeasure (1 + 1) := by
  set a : EuclideanCliffordAlgebra (1 + 1) := (1 / 2 : ℝ) • euclideanCliffordGenerator 0
  set b : EuclideanCliffordAlgebra (1 + 1) := (-(1 / 2) : ℝ) • euclideanCliffordGenerator 1
  have hab : realizeC (CliffordPolynomial.ofClifford a) (CliffordPolynomial.ofClifford b) =
      smoothConst (coordOf ((𝔈).witt 0)) := realizeC_witt_zero
  have h₁ := CliffordPolynomial.ofClifford_mem_degree_zero a
  have h₂ := CliffordPolynomial.ofClifford_mem_degree_zero b
  refine ⟨_, _, h₁, polynomialDirac_ofClifford a, h₂, polynomialDirac_ofClifford b, ?_, fun p => ?_⟩
  · rw [hab]
    exact isHSphericalMonogenic_of_D_eq_zero fun a => D_smoothConst a _
  obtain ⟨⟨-, e1⟩, -, ⟨-, e3⟩, -⟩ := ghcWavelet_admissibility h₁ (polynomialDirac_ofClifford a) h₂
    (polynomialDirac_ofClifford b) (k := 0) (ℓ := 0) one_pos p
  have hI : 0 < ∫ ω, ‖realizeC (CliffordPolynomial.ofClifford a) (CliffordPolynomial.ofClifford b)
      (ω : EuclideanSpace ℝ (Fin (1 + 1)))‖ ^ 2 ∂sphereMeasure (1 + 1) := by
    simp only [hab, smoothConst_apply, integral_const, smul_eq_mul]
    exact mul_pos (sphereMeasure_real_univ_pos (by norm_num)) (pow_pos (norm_pos_iff.2 coordOf_witt_zero_ne_zero) 2)
  rw [hab, hz_realizeC_witt_zero] at e1 e3
  rw [map_zero] at e3
  simp only [cliffordSmoothFun.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, mul_zero] at e1 e3
  exact ⟨e1, e3, by positivity, by positivity⟩

end Printed

/-! ## The rotations (§5, p. 19) -/

/-- `H(1)[g] = g`. -/
theorem smoothSpinH_one {m : ℕ} (g : cliffordSmoothFun m) :
    smoothSpinH (1 : spinGroup (euclideanQuadraticForm m)) g = g := by
  refine cliffordSmoothFun.ext fun ξ => ?_
  have hξ : matPt (spinMatrix (1 : spinGroup (euclideanQuadraticForm m))) ξ = ξ := by
    ext i; rw [matPt_apply, spinMatrix_one]; simp [idMatrix]
  simp only [smoothSpinH, mul_apply_eq_comp, smoothMulRightCC, smoothPointwiseCC_apply, smoothSpinL,
    smoothSubstOp_apply, hξ, OneMemClass.coe_one, star_one, LinearMap.mulRight_apply, oneTmul]
  rw [show ((1 : ℂ) ⊗ₜ[ℝ] (1 : EuclideanCliffordAlgebra m)) = 1 from rfl, map_one, mul_one, one_apply_eq_self,
    ← coordEquiv_apply, LinearEquiv.apply_symm_apply]

/-- `1 ∈ Ũ(n)`. -/
theorem one_mem_unitarySpin {n : ℕ} : (1 : EuclideanCliffordAlgebra (n + n)) ∈ unitarySpin n :=
  ⟨one_mem _, 0, le_rfl, by
    simp only [star_one, oneTmul]
    rw [show ((1 : ℂ) ⊗ₜ[ℝ] (1 : EuclideanCliffordAlgebra (n + n))) = 1 from rfl, one_mul]
    simp⟩

/-- **[BDeSDeSS09, §5, p. 19], corrected to "not for every `s`"** in its trivial half: every function is fixed by
`s = 1 ∈ Ũ(n)`, so "for any `s ∈ Ũ(n)`: `H(s)[ψ] ≠ ψ`" fails for every `ψ`. -/
theorem exists_unitarySpin_smoothSpinH_eq {n : ℕ} (g : cliffordSmoothFun (n + n)) :
    ∃ (s : EuclideanCliffordAlgebra (n + n)) (hs : s ∈ unitarySpin n), smoothSpinH ⟨s, hs.1⟩ g = g :=
  ⟨1, one_mem_unitarySpin, smoothSpinH_one g⟩

section Rotations

variable {m n : ℕ}

local notation "𝒮" => smoothDiracWeylC (n + n)
local notation "𝔼" => EuclideanSpace ℝ (Fin (n + n))

/-- `H(s)[g λ] = H(s)[g] (s λ s̄)`. -/
private theorem smoothSpinH_smoothMulRightCC (s : spinGroup (euclideanQuadraticForm m))
    (lam : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) (g : cliffordSmoothFun m) :
    smoothSpinH s (smoothMulRightCC lam g) = smoothMulRightCC (oneTmul (s : EuclideanCliffordAlgebra m) * lam *
      oneTmul (star (s : EuclideanCliffordAlgebra m))) (smoothSpinH s g) := by
  refine cliffordSmoothFun.ext fun ξ => ?_
  obtain ⟨y, hy⟩ := coordOf_surjective (g (matPt (spinMatrix s) ξ))
  simp only [smoothSpinH, mul_apply_eq_comp, smoothMulRightCC, smoothPointwiseCC_apply, smoothSpinL,
    smoothSubstOp_apply, LinearMap.mulRight_apply, ← hy, coordEquiv_symm_coordOf, cliffordMulCC_coordOf]
  have h : oneTmul (star (s : EuclideanCliffordAlgebra m)) * oneTmul (s : EuclideanCliffordAlgebra m) = 1 := by
    rw [oneTmul_mul, spinGroup.star_mul_self_of_mem s.2]; rfl
  congr 1
  calc _ = oneTmul (s : EuclideanCliffordAlgebra m) * y * 1 * lam *
        oneTmul (star (s : EuclideanCliffordAlgebra m)) := by simp only [mul_one, mul_assoc]
    _ = _ := by rw [← h]; simp only [mul_assoc]

/-- `Δ` commutes with right multiplication by a constant. -/
private theorem laplacian_smoothMulRightCC (lam : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :
    (𝒮).laplacian * smoothMulRightCC lam = smoothMulRightCC lam * (𝒮).laplacian := by
  have cD : Commute (𝒮).hDirac (smoothMulRightCC lam) := hDirac_smoothMulRightCC lam
  have cDd : Commute (𝒮).hDiracDagger (smoothMulRightCC lam) := hDiracDagger_smoothMulRightCC lam
  rw [laplacian_eq]
  exact (((cD.mul_left cDd).add_left (cDd.mul_left cD)).smul_left (4 : ℂ)).eq

/-- For a constant `P = λ`, `ψ_{2p+1,k,ℓ}^{(1)} = ψ_{2p+1}^{(1)} λ`, the Hermitean Clifford–Hermite wavelet times `λ`. -/
private theorem toSmoothC_ghcWavelet₁_of_eq_const {Q₁ Q₂ : CliffordPolynomial (n + n)} {k ℓ : ℕ}
    (hQ₁ : Q₁ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ)) (hQ₁m : PolynomialMonogenic Q₁)
    (hQ₂ : Q₂ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ)) (hQ₂m : PolynomialMonogenic Q₂)
    {lam : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)} (hP : realizeC Q₁ Q₂ = smoothConst (coordOf lam)) (p : ℕ) :
    toSmoothC (ghcWavelet₁ Q₁ Q₂ k ℓ p) = smoothMulRightCC lam (toSmoothC (hchWavelet₁ n p)) := by
  obtain ⟨-, -, -, hDd⟩ := intertwinesC_toSmoothC_herm (n := n)
  have hL := intertwinesC_pow (intertwinesC_toSmoothC (m := n + n)).2.2.2.2.1 p
  have hg : gaussianMulC _ (smoothConst (coordOf lam)) = smoothMulRightCC lam (gaussianMulC _ (smoothOneC (n + n))) :=
    cliffordSmoothFun.ext fun ξ => by
      rw [smoothMulRightCC, smoothPointwiseCC_apply, gaussianMulC_apply, gaussianMulC_apply, smoothConst_apply,
        smoothOneC_apply, map_smul, LinearMap.mulRight_apply, smul_mul_assoc,
        show cliffordC (n + n) 1 = coordOf 1 by
          rw [show (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) = (1 : ℂ) ⊗ₜ 1 from rfl, coordOf_tmul, one_smul],
        coordEquiv_symm_coordOf, one_mul, coordOf_smul]
  have cL : Commute ((𝒮).laplacian ^ p) (smoothMulRightCC lam) :=
    Commute.pow_left (laplacian_smoothMulRightCC lam) p
  have cDd : Commute (𝒮).hDiracDagger (smoothMulRightCC lam) := hDiracDagger_smoothMulRightCC lam
  rw [ghcWavelet₁, (hDd.mul hL).apply, toSmoothC_gaussRealize hQ₁ hQ₁m hQ₂ hQ₂m, hP, hchWavelet₁, (hDd.mul hL).apply,
    toSmoothC_gaussianC, hg]
  exact LinearMap.congr_fun (cDd.mul_left cL).eq _

local notation "𝔢" => euclideanCliffordGenerator (n := n + n)

/-- `(g b) a = g (b a)`. -/
private theorem smoothMulRightCC_mul (a b : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :
    smoothMulRightCC a * smoothMulRightCC b = smoothMulRightCC (b * a) :=
  LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by
    simp only [mul_apply_eq_comp, smoothMulRightCC, smoothPointwiseCC_apply, LinearMap.mulRight_apply,
      coordEquiv_symm_coordOf, mul_assoc]

/-- `g (−1) = −g`. -/
private theorem smoothMulRightCC_neg_one : smoothMulRightCC (-1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) = -1 :=
  LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by
    rw [LinearMap.neg_apply, one_apply_eq_self, smoothMulRightCC, smoothPointwiseCC_apply,
      LinearMap.mulRight_apply]
    have h1 : ∀ y : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m, y * -1 = -y := fun y => mul_neg_one y
    erw [h1, ← coordEquiv_apply, map_neg, LinearEquiv.apply_symm_apply]
    rfl

/-- `s_J² ∈ Ũ(n)`. -/
private theorem sJ_mul_sJ_mem_unitarySpin : sJ n * sJ n ∈ unitarySpin n :=
  mem_unitarySpin_of_mem_spinJ ⟨mul_mem sJ_mem_spinGroup sJ_mem_spinGroup, by rw [mul_assoc]⟩

/-- `s_J² eⱼ s̄_J² = −eⱼ`. -/
private theorem sJ_mul_sJ_conj_castAdd (k : Fin n) :
    sJ n * sJ n * 𝔢 (Fin.castAdd n k) * star (sJ n * sJ n) = -𝔢 (Fin.castAdd n k) := by
  rw [star_mul, show sJ n * sJ n * 𝔢 (Fin.castAdd n k) * (star (sJ n) * star (sJ n)) =
    sJ n * (sJ n * 𝔢 (Fin.castAdd n k) * star (sJ n)) * star (sJ n) by simp only [mul_assoc],
    sJ_conj_castAdd, mul_neg, neg_mul, sJ_conj_natAdd]

/-- `ψ_{2p+1}^{(1)} ≠ 0`: its Fourier transform is `c w |w|^{2p}e^{−|w|²/2}`, `c ≠ 0`, and `w ≠ 0` for `ξ ≠ 0`. -/
private theorem hchWavelet₁_ne_zero (hn : 0 < n) (p : ℕ) : hchWavelet₁ n p ≠ 0 := by
  intro h
  set ξ : 𝔼 := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hξ : ξ ≠ 0 := fun h0 => by simpa [ξ] using congrArg (fun v : 𝔼 => v ⟨0, by omega⟩) h0
  have h1 := (unitaryFourier_hchWavelet hn p ξ).1
  rw [h, map_zero, zero_apply] at h1
  have hc : ((-1 : ℂ) ^ p * (Complex.I / 2) * (((‖ξ‖ ^ 2) ^ p * Real.exp (-(‖ξ‖ ^ 2) / 2) : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by simp))
      (Complex.ofReal_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (norm_ne_zero_iff.2 hξ)))
        (Real.exp_pos _).ne'))
  have hv := (smul_eq_zero.1 h1.symm).resolve_left hc
  have hw := hvec_mul_hvecDagger_add_zAt ξ
  rw [show (complexEucGens (n + n)).hvec (zAt ξ) = 0 from (coordEquiv (n + n)).injective
    (by rw [coordEquiv_apply, hv, map_zero]), zero_mul, mul_zero, add_zero] at hw
  have h2 := congrArg coordOf hw
  rw [coordOf_smul, show (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) = (1 : ℂ) ⊗ₜ 1 from rfl, coordOf_tmul,
    one_smul, ← coordEquiv_apply, map_zero] at h2
  rcases smul_eq_zero.1 h2.symm with h3 | h3
  · exact pow_ne_zero 2 (norm_ne_zero_iff.2 hξ) (Complex.ofReal_eq_zero.1 h3)
  · exact one_ne_zero (cliffordC_injective (h3.trans (map_zero _).symm))

/-- **[BDeSDeSS09, §5, p. 19], corrected: the mother wavelets are not `Ũ(n)`-invariant**: for `n ≥ 1`, the
constant `P_{0,0} = e₁` and `s = s_J² ∈ Ũ(n)`, `ψ_{2p+1,0,0}^{(1)} = ψ_{2p+1}^{(1)} e₁ ≠ 0` and
`H(s)[ψ^{(1)}] = ψ_{2p+1}^{(1)} s e₁ s̄ = −ψ^{(1)} ≠ ψ^{(1)}` (`ψ_{2p+1}^{(1)}` is `Ũ(n)`-invariant). -/
theorem exists_unitarySpin_smoothSpinH_ghcWavelet₁_ne (hn : 0 < n) (p : ℕ) :
    ∃ Q₁ Q₂ : CliffordPolynomial (n + n), Q₁ ∈ homogeneousCliffordSubmodule (n + n) (0 + 0) ∧
      PolynomialMonogenic Q₁ ∧ Q₂ ∈ homogeneousCliffordSubmodule (n + n) (0 + 0) ∧ PolynomialMonogenic Q₂ ∧
      (𝒮).IsHSphericalMonogenic (realizeC Q₁ Q₂) 0 0 ∧
      ∃ (s : EuclideanCliffordAlgebra (n + n)) (hs : s ∈ unitarySpin n),
        toSmoothC (ghcWavelet₁ Q₁ Q₂ 0 0 p) ≠ 0 ∧
        smoothSpinH ⟨s, hs.1⟩ (toSmoothC (ghcWavelet₁ Q₁ Q₂ 0 0 p)) = -toSmoothC (ghcWavelet₁ Q₁ Q₂ 0 0 p) ∧
        smoothSpinH ⟨s, hs.1⟩ (toSmoothC (ghcWavelet₁ Q₁ Q₂ 0 0 p)) ≠ toSmoothC (ghcWavelet₁ Q₁ Q₂ 0 0 p) := by
  set e := 𝔢 (Fin.castAdd n ⟨0, hn⟩)
  have hP : realizeC (CliffordPolynomial.ofClifford e) (CliffordPolynomial.ofClifford 0) =
      smoothConst (coordOf (oneTmul e)) := by
    rw [realizeC_ofClifford, TensorProduct.tmul_zero, add_zero]
  have h₁ := CliffordPolynomial.ofClifford_mem_degree_zero e
  have h₂ := CliffordPolynomial.ofClifford_mem_degree_zero (0 : EuclideanCliffordAlgebra (n + n))
  have hψ := toSmoothC_ghcWavelet₁_of_eq_const h₁ (polynomialDirac_ofClifford e) h₂ (polynomialDirac_ofClifford 0)
    (k := 0) (ℓ := 0) hP p
  have hs := sJ_mul_sJ_mem_unitarySpin (n := n)
  have hee : oneTmul e * oneTmul e = -1 := by
    rw [oneTmul_mul, euclideanCliffordGenerator_sq, oneTmul, TensorProduct.tmul_neg]; rfl
  have hH : smoothSpinH ⟨_, hs.1⟩ (toSmoothC (ghcWavelet₁ (CliffordPolynomial.ofClifford e)
      (CliffordPolynomial.ofClifford 0) 0 0 p)) = -toSmoothC (ghcWavelet₁ (CliffordPolynomial.ofClifford e)
      (CliffordPolynomial.ofClifford 0) 0 0 p) := by
    rw [hψ, smoothSpinH_smoothMulRightCC, (smoothSpinH_hchWavelet hs p).1, oneTmul_mul, oneTmul_mul,
      sJ_mul_sJ_conj_castAdd, show oneTmul (-e) = -oneTmul e from TensorProduct.tmul_neg _ _,
      ← mul_neg_one (oneTmul e), ← smoothMulRightCC_mul, smoothMulRightCC_neg_one, mul_apply_eq_comp,
      LinearMap.neg_apply, one_apply_eq_self]
  have h0 : toSmoothC (ghcWavelet₁ (CliffordPolynomial.ofClifford e) (CliffordPolynomial.ofClifford 0) 0 0 p) ≠ 0 := by
    intro h
    rw [hψ] at h
    have h' := congrArg (smoothMulRightCC (oneTmul e)) h
    rw [← mul_apply_eq_comp, smoothMulRightCC_mul, hee, smoothMulRightCC_neg_one, map_zero] at h'
    refine hchWavelet₁_ne_zero hn p (toSmoothC_injective ?_)
    rw [map_zero, ← neg_eq_zero]
    exact h'
  refine ⟨_, _, h₁, polynomialDirac_ofClifford e, h₂, polynomialDirac_ofClifford 0, ?_, _, hs, h0, hH, ?_⟩
  · rw [hP]
    exact isHSphericalMonogenic_of_D_eq_zero fun a => D_smoothConst a _
  · rw [hH]
    intro h
    refine h0 ((smul_eq_zero.1 (?_ : (2 : ℂ) • toSmoothC (ghcWavelet₁ (CliffordPolynomial.ofClifford e)
      (CliffordPolynomial.ofClifford 0) 0 0 p) = 0)).resolve_left two_ne_zero)
    rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel _

end Rotations

/-! ## (15) and (16) in dimension `2n` -/

/-- **(15)** [BDeSDeSS09, §5, p. 19]: `F[ψ^{a,B,s}](W) = aⁿ e^{−i⟨W, B⟩} s F[ψ](a s̄Ws) s̄`, `a > 0`, `s ∈ Spin(2n)`, in the
source's Fourier transform (the factor `(2π)^{−n}` of the paper's cancels). -/
theorem cliffordHat_cliffordSpinWaveletFamily_herm {n : ℕ} (ψ : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n))
    {a : ℝ} (ha : 0 < a) (b : EuclideanSpace ℝ (Fin (n + n))) (s : spinGroup (euclideanQuadraticForm (n + n)))
    (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    cliffordHat (cliffordSpinWaveletFamily ψ a b s) ξ =
      Complex.exp (-(Complex.I * inner ℝ ξ b)) • ((a ^ n : ℝ) • cliffordSpinConj s (cliffordHat ψ (a • (spinSandwich s).symm ξ))) := by
  rw [(cliffordHat_cliffordSpinWaveletFamily ψ ha b s ξ).2.2.2,
    show (((n + n : ℕ) : ℝ) / 2) = (n : ℝ) by push_cast; ring, Real.rpow_natCast]

/-- **(16)** [BDeSDeSS09, §6, p. 19]: `T[g](a, B, s) = aⁿ/(2π)^{2n} (s ψ̂(a s̄ · s)† s̄ ĝ)^(−B)` for Schwartz `ψ`, `g`. -/
theorem cliffordSpinWaveletTransform_eq_cliffordHat_herm {n : ℕ} (ψ f : CliffordSchwartz (n + n)) {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin (n + n))) (s : spinGroup (euclideanQuadraticForm (n + n))) :
    cliffordSpinWaveletTransform ψ f a b s =
      ((a ^ n / (2 * π) ^ (n + n) : ℝ)) • cliffordHat (fun ξ =>
        cliffordCoordMul (cliffordSpinConj s (cliffordDagger (n + n) (cliffordHat ψ (a • (spinSandwich s).symm ξ))))
          (cliffordHat f ξ)) (-b) := by
  rw [(cliffordSpinWaveletTransform_eq_cliffordHat ψ f ha b s).2.2,
    show (((n + n : ℕ) : ℝ) / 2) = (n : ℝ) by push_cast; ring, Real.rpow_natCast]

/-! ## §8: the refinement of the generalized Clifford–Hermite transforms -/

section Refinement

variable {m : ℕ}

private theorem integrable_pairing_family (ψ f : CliffordSchwartz m) {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin m)) (s : spinGroup (euclideanQuadraticForm m)) :
    Integrable fun x => cliffordPairingC m (cliffordSpinWaveletFamily ψ a b s x) (f x) :=
  integrable_cliffordPairingC_schwartz (cliffordWaveletFamilySchwartz m (cliffordSpinRotateSchwartz s ψ) ha b) f

/-- `T_{ψ + φ} = T_ψ + T_φ`. -/
theorem cliffordSpinWaveletTransform_add (ψ φ f : CliffordSchwartz m) {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin m)) (s : spinGroup (euclideanQuadraticForm m)) :
    cliffordSpinWaveletTransform (ψ + φ : CliffordSchwartz m) f a b s =
      cliffordSpinWaveletTransform ψ f a b s + cliffordSpinWaveletTransform φ f a b s := by
  simp only [cliffordSpinWaveletTransform_eq]
  rw [← integral_add (integrable_pairing_family ψ f ha b s) (integrable_pairing_family φ f ha b s)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [cliffordSpinWaveletFamily_apply, add_apply, map_add, smul_add]

/-- `T_{cψ} = c̄ T_ψ`. -/
theorem cliffordSpinWaveletTransform_smul (c : ℂ) (ψ f : CliffordSchwartz m) (a : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (s : spinGroup (euclideanQuadraticForm m)) :
    cliffordSpinWaveletTransform (c • ψ : CliffordSchwartz m) f a b s =
      starRingEnd ℂ c • cliffordSpinWaveletTransform ψ f a b s := by
  simp only [cliffordSpinWaveletTransform_eq]
  rw [← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [cliffordSpinWaveletFamily_apply, smul_apply, map_smul, smul_comm (_ : ℝ) c,
    ContinuousLinearMap.map_smulₛₗ]

end Refinement

section RefinementHerm

variable {n : ℕ} {Q₁ Q₂ : CliffordPolynomial (n + n)} {k ℓ : ℕ}

local notation "𝔚" => schwartzDiracWeyl (n + n)

/-- **[BDeSDeSS09, §8]: the transforms refine the generalized Clifford–Hermite transforms** `T_{r,k+ℓ}` of the wavelets
`ψ_{r,k+ℓ}(X) = (−1)^r∂_X^r(e^{−|X|²/2}P)`, `P = Q₁ + iQ₂`: for `a > 0`,
`T_{2p+1,k+ℓ}[g](a, B, s) = (−1)^{p−1}2(T_{(1)}[g] − T_{(2)}[g])(a, B, s)` and
`T_{2p+2,k+ℓ}[g](a, B, s) = 4(−1)^{p−1}(T_{(3)}[g] + T_{(4)}[g])(a, B, s)`. -/
theorem ghcCWT_refines (p : ℕ) (g : CliffordSchwartz (n + n)) {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin (n + n))) (s : spinGroup (euclideanQuadraticForm (n + n))) :
    cliffordSpinWaveletTransform (((-(𝔚).dirac) ^ (2 * p + 1)) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ))) g a b s =
        ((2 : ℂ) * (-1) ^ (p + 1)) • (cliffordSpinWaveletTransform (ghcWavelet₁ Q₁ Q₂ k ℓ p) g a b s -
          cliffordSpinWaveletTransform (ghcWavelet₂ Q₁ Q₂ k ℓ p) g a b s) ∧
      cliffordSpinWaveletTransform (((-(𝔚).dirac) ^ (2 * p + 2)) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ))) g a b s =
        ((4 : ℂ) * (-1) ^ (p + 1)) • (cliffordSpinWaveletTransform (ghcWavelet₃ Q₁ Q₂ k ℓ p) g a b s +
          cliffordSpinWaveletTransform (ghcWavelet₄ Q₁ Q₂ k ℓ p) g a b s) := by
  obtain ⟨h1, -, h3, -⟩ := ghcWavelet_euclidean (Q₁ := Q₁) (Q₂ := Q₂) (k := k) (ℓ := ℓ) p
  have r2 : starRingEnd ℂ ((2 : ℂ) * (-1) ^ (p + 1)) = (2 : ℂ) * (-1) ^ (p + 1) := by
    rw [show ((2 : ℂ) * (-1) ^ (p + 1)) = (((2 : ℝ) * (-1) ^ (p + 1) : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]
  have r4 : starRingEnd ℂ ((4 : ℂ) * (-1) ^ (p + 1)) = (4 : ℂ) * (-1) ^ (p + 1) := by
    rw [show ((4 : ℂ) * (-1) ^ (p + 1)) = (((4 : ℝ) * (-1) ^ (p + 1) : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]
  refine ⟨?_, ?_⟩
  · rw [h1, cliffordSpinWaveletTransform_smul, r2, sub_eq_add_neg, cliffordSpinWaveletTransform_add _ _ _ ha,
      ← neg_one_smul ℂ (ghcWavelet₂ Q₁ Q₂ k ℓ p), cliffordSpinWaveletTransform_smul]
    simp [sub_eq_add_neg]
  · rw [h3, cliffordSpinWaveletTransform_smul, r4, cliffordSpinWaveletTransform_add _ _ _ ha]

end RefinementHerm

/-! ## §8: the admissibility constants `C_{r,t}` -/

/-- `|xʳ v|² = |x|^{2r}|v|²` for a real vector `x` and `v ∈ ℂ_m`. -/
theorem norm_sq_cliffordCoordMul_ι_pow {m : ℕ} (y : EuclideanPoint m) (r : ℕ) (v : CliffordCoordVec m) :
    ‖cliffordCoordMul (cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) y ^ r)) v‖ ^ 2 =
      euclideanNormSq y ^ r * ‖v‖ ^ 2 := by
  have h := norm_sq_eq_cliffordDagger_mul_self (cliffordCoordMul (cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) y ^ r)) v)
  rw [cliffordDagger_mul, cliffordDagger_cliffordC, cliffordCoordMul_assoc, ← cliffordCoordMul_assoc (cliffordC m _),
    cliffordCoordMul_cliffordC, cliffordConj_ι_pow_mul_ι_pow, map_smul, cliffordCoordMul_real_smul_left,
    cliffordCoordMul_cliffordC_one_left, cliffordCoordMul_real_smul_right, PiLp.smul_apply,
    ← norm_sq_eq_cliffordDagger_mul_self, Complex.real_smul] at h
  exact_mod_cast h

section Crt

variable {n : ℕ} {Q₁ Q₂ : CliffordPolynomial (n + n)} {k ℓ : ℕ}

local notation "𝔚" => schwartzDiracWeyl (n + n)

/-- **[BDeSDeSS09, §8], p. 24: the admissibility constants of the generalized Clifford–Hermite wavelets**
`ψ_{r,t}(X) = (−1)^r∂_X^r(e^{−|X|²/2}P_t)`, `P_t = Q₁ + iQ₂` homogeneous of degree `t = k + ℓ` and monogenic, `r + t ≥ 1`:
`C_{r,t} = ∫ |𝓕ψ_{r,t}(u)|²/|u|^{2n} du = (2π)^{2n}(r + t − 1)!/2 ∫_{S^{2n−1}} |P_t|² dσ`. -/
theorem cliffordSpinAdmissibility_neg_dirac_pow_gaussRealize (hn : 0 < n)
    (hQ₁ : Q₁ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ)) (hQ₁m : PolynomialMonogenic Q₁)
    (hQ₂ : Q₂ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ)) (hQ₂m : PolynomialMonogenic Q₂) (r : ℕ)
    (hr : 0 < r + (k + ℓ)) :
    cliffordSpinAdmissibility (n + n) (((-(𝔚).dirac) ^ r) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ))) =
      (2 * π) ^ (n + n) * ((r + k + ℓ - 1).factorial / 2) * ∫ ω, ‖realizeC Q₁ Q₂ ω‖ ^ 2 ∂sphereMeasure (n + n) := by
  have hm : 0 < n + n := by omega
  have hpt : ∀ u : EuclideanSpace ℝ (Fin (n + n)),
      ‖cliffordHat (((-(𝔚).dirac) ^ r) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ))) u‖ ^ 2 / ‖u‖ ^ (n + n) =
        (2 * π) ^ (n + n) * (‖u‖ ^ (2 * r) * Real.exp (-‖u‖ ^ 2) * ‖realizeC Q₁ Q₂ u‖ ^ 2 / ‖u‖ ^ (n + n)) := by
    intro u
    rw [neg_dirac_pow_gaussRealize, show ((genCliffordHermiteWaveletSchwartz (n + n) Q₁ (k + ℓ) r +
      Complex.I • genCliffordHermiteWaveletSchwartz (n + n) Q₂ (k + ℓ) r : CliffordSchwartz (n + n)) :
        EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) =
      ⇑(genCliffordHermiteWaveletSchwartz (n + n) Q₁ (k + ℓ) r) -
        (-Complex.I) • ⇑(genCliffordHermiteWaveletSchwartz (n + n) Q₂ (k + ℓ) r) by
      funext x; simp [neg_smul, sub_neg_eq_add],
      cliffordHat_sub_smul _ (SchwartzMap.integrable _) (SchwartzMap.integrable _),
      cliffordHat_genCliffordHermiteWaveletSchwartz hQ₁ hQ₁m hm, cliffordHat_genCliffordHermiteWaveletSchwartz hQ₂ hQ₂m hm,
      neg_smul, sub_neg_eq_add, smul_comm Complex.I, ← smul_add, ← cliffordCoordMul_cliffordC, ← cliffordCoordMul_cliffordC,
      ← cliffordCoordMul_smul_right, ← cliffordCoordMul_add_right, ← realizeC_apply, norm_smul, mul_pow,
      norm_sq_cliffordCoordMul_ι_pow, ← norm_sq_eq_euclideanNormSq_ofLp]
    have hp : (((2 * π) ^ (((n + n : ℕ) : ℝ) / 2) : ℝ)) ^ 2 = (2 * π) ^ (n + n) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
      congr 1; push_cast; ring
    have h1 : ‖(((2 * π) ^ (((n + n : ℕ) : ℝ) / 2) : ℝ) : ℂ) * (-Complex.I) ^ (r + (k + ℓ)) *
        ((Real.exp (-‖u‖ ^ 2 / 2) : ℝ) : ℂ)‖ ^ 2 = (2 * π) ^ (n + n) * Real.exp (-‖u‖ ^ 2) := by
      rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_pow, hp, sq (Real.exp _),
        ← Real.exp_add]
      congr 2; ring
    rw [h1, ← pow_mul]
    ring
  rw [cliffordSpinAdmissibility_eq_cliffordHat]
  simp_rw [hpt]
  rw [integral_const_mul, integral_gauss_homogeneous hm (fun u => ‖realizeC Q₁ Q₂ u‖ ^ 2) (k := 2 * (k + ℓ))
    (fun ρ hρ x => by rw [realizeC_smul hQ₁ hQ₂, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      mul_pow, ← pow_mul, mul_comm (k + ℓ)]) (by omega)]
  have hg : (((2 * r + 2 * (k + ℓ) : ℕ) : ℝ) / 2) = ((r + k + ℓ - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hg, Real.Gamma_nat_eq_factorial]
  ring

end Crt

end CliffordAnalysis

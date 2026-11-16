/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.CliffordHermiteTransformFourier
public import Mathlib.Analysis.Fourier.Convolution

/-!
# The reconstruction formula of the Clifford–Hermite wavelet transform

[BDeSS03, (8)] quotes from [BS00] the reconstruction of a signal from its Clifford–Hermite wavelet
transform `L_n(a, b) = ∫ ψ̄_n^{a,b} L` (7):

`L(x) = C_n⁻¹ ∫_{ℝᵐ} ∫₀^∞ ψ_n^{a,b}(x) L_n(a, b) da/a^{m+1} db`,
`C_n = A_{m−1}^{−1} ∫ |ψ̂_n(ξ)|²/|ξ|ᵐ dξ`.

This file proves it in weak form (Calderón's identity): for real Schwartz signals `L`, `g` and
`n ≥ 1`,

`∫₀^∞ (∫_{ℝᵐ} [\overline{L^g_n(a, b)} L_n(a, b)]₀ db) da/a^{m+1} = C_n ∫ g L`,

`L^g_n` the transform of `g`, so that `[\overline{L^g_n(a,b)} L_n(a,b)]₀ = [(∫ g ψ_n^{a,b}) L_n(a,b)]₀`
is the pairing of the integrand of (8) with `g`.  The constant is the one of the source, with its
Fourier convention `F̂(y) = ∫ e^{−i⟨x,y⟩} F(x) dx` (`cliffordHermiteAdmissibility_eq`:
`C_n = (2π)ᵐ (n − 1)!/2`).

## Proof

* In `b`, the transform is a convolution: `L_n(a, b) = a^{−m/2} (L ⋆ Φ_a)(b)`, `Φ_a = ψ_n(·/a)`
  (`cliffordC_cliffordHermiteCWT`), using `ψ̄_n(y) = ψ_n(−y)`;
* Plancherel in `b` (`integral_inner_fourier_fourier`) and the convolution theorem give
  `∫ [\overline{L^g_n} L_n]₀ db = a^{−m} ∫ \overline{ĝ} L̂ |Φ̂_a|²`, and
  `|Φ̂_a(ξ)| = (√(2π) a)ᵐ e^{−2π²a²|ξ|²} (2πa|ξ|)ⁿ` (`norm_fourier_cliffordHermiteWaveletDilate`);
* the `a`-integral is a Gamma integral, independent of `ξ ≠ 0`:
  `∫₀^∞ (2π)^{2n} |ξ|^{2n} a^{2n−1} e^{−4π²|ξ|²a²} da = Γ(n)/2` (`integral_reconstructionKernel`),
  and Fubini plus Plancherel once more give `(2π)ᵐ Γ(n)/2 ∫ g L`.

## Main results

* `cliffordC_cliffordIntegral` — the Clifford integral in the coordinates of `ℂ_m`;
* `cliffordHermiteWaveletDilate`, `cliffordC_cliffordHermiteCWT` — `Φ_a` and the transform as a
  convolution;
* `norm_fourier_cliffordHermiteWaveletDilate` — `|Φ̂_a|`;
* `integral_scalar_cliffordHermiteCWT` — the `b`-integral for fixed `a`;
* `reconstructionKernel`, `integral_reconstructionKernel` — the `a`-integral `Γ(n)/2`;
* `integral_cliffordHermiteCWT_reconstruction` — **the reconstruction formula (8), weak form**.

## Reading

The source writes the `b`-integral outside; here the `a`-integral is outside, so that the inner
integral is an `L²` pairing for every `a`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real SchwartzMap FourierTransform
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "V" => EuclideanSpace ℝ (Fin m)

/-! ## Coordinates in `ℂ_m` -/

/-- **The Clifford integral in `ℂ_m`**: `(∫ F) = ∫ (F)`, the integral transported to
`EuclideanSpace`, with no integrability hypothesis. -/
theorem cliffordC_cliffordIntegral (F : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    cliffordC m (cliffordIntegral F) = ∫ x : V, cliffordC m (F (WithLp.ofLp x)) := by
  let T : EuclideanCliffordCoordinates m →L[ℝ] CliffordCoordVec m :=
    LinearMap.toContinuousLinearMap (cliffordC m ∘ₗ (euclideanCliffordCoordinateEquiv m).symm.toLinearMap)
  let S : CliffordCoordVec m →L[ℝ] EuclideanCliffordCoordinates m :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w A => (w A).re
        map_add' := fun v w => by funext A; simp
        map_smul' := fun r w => by funext A; simp }
  have hT : ∀ a, T (euclideanCliffordCoordinateEquiv m a) = cliffordC m a := fun a => by
    change cliffordC m ((euclideanCliffordCoordinateEquiv m).symm _) = _
    rw [LinearEquiv.symm_apply_apply]
  have hST : ∀ a, S (cliffordC m a) = euclideanCliffordCoordinateEquiv m a := fun a => by
    funext A
    change (cliffordC m a A).re = _
    rw [cliffordC_apply, Complex.ofReal_re]
  have htr : ∫ x : V, cliffordC m (F (WithLp.ofLp x)) = ∫ x, cliffordC m (F x) :=
    integral_euclideanSpaceEquiv (fun x => cliffordC m (F x))
  rw [htr, cliffordIntegral, ← hT, LinearEquiv.apply_symm_apply]
  by_cases hF : Integrable fun x => euclideanCliffordCoordinateEquiv m (F x)
  · rw [← T.integral_comp_comm hF]
    simp only [hT]
  · have hnot : ¬ Integrable fun x => cliffordC m (F x) := by
      intro h
      apply hF
      simpa only [hST] using S.integrable_comp h
    rw [integral_undef hF, integral_undef hnot, map_zero]

/-! ## The wavelets in `𝓢(ℝᵐ; ℂ_m)` -/

/-- The generalized wavelets for `P_0 = 1` are the radial ones. -/
theorem genCliffordHermiteWavelet_one (n : ℕ) (x : EuclideanPoint m) :
    genCliffordHermiteWavelet (CliffordPolynomial.ofClifford 1) 0 n x = cliffordHermiteWavelet m n x := by
  simp [genCliffordHermiteWavelet, cliffordHermiteWavelet, CliffordPolynomial.ofClifford,
    cliffordPolynomialRealize_tmul]

/-- `ψ̄_n(y) = ψ_n(−y)`. -/
theorem cliffordConj_cliffordHermiteWavelet (n : ℕ) (y : EuclideanPoint m) :
    cliffordConj (cliffordHermiteWavelet m n y) = cliffordHermiteWavelet m n (-y) := by
  rw [cliffordHermiteWavelet, map_smul, cliffordConj_cliffordHermiteRadial, cliffordHermiteWavelet,
    euclideanNormSq_neg]

variable (m) in
/-- The dilated wavelet `Φ_a(y) = ψ_n(y/a)` in `𝓢(ℝᵐ; ℂ_m)`. -/
def cliffordHermiteWaveletDilate (n : ℕ) {a : ℝ} (ha : 0 < a) : CliffordSchwartz m :=
  schwartzDilation V (CliffordCoordVec m) a⁻¹ (inv_ne_zero ha.ne')
    (genCliffordHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 n)

/-- `Φ_a(y) = ψ_n(y/a)`. -/
theorem cliffordHermiteWaveletDilate_apply (n : ℕ) {a : ℝ} (ha : 0 < a) (y : V) :
    cliffordHermiteWaveletDilate m n ha y = cliffordC m (cliffordHermiteWavelet m n (a⁻¹ • WithLp.ofLp y)) := by
  rw [cliffordHermiteWaveletDilate, schwartzDilation_apply,
    genCliffordHermiteWaveletSchwartz_apply (CliffordPolynomial.ofClifford_mem_degree_zero 1)
      (polynomialDirac_ofClifford 1), genCliffordHermiteWavelet_one, WithLp.ofLp_smul]

variable (m) in
/-- A real Schwartz function as a complex one. -/
def schwartzOfReal (f : SchwartzMap V ℝ) : SchwartzMap V ℂ :=
  postcompCLM (𝕜 := ℝ) Complex.ofRealCLM f

/-- The complexified function, evaluated. -/
theorem schwartzOfReal_apply (f : SchwartzMap V ℝ) (x : V) : schwartzOfReal m f x = (f x : ℂ) := rfl

/-- **The transform in `b` is a convolution**: `L_n(a, b) = a^{−m/2} (L ⋆ Φ_a)(b)`. -/
theorem cliffordC_cliffordHermiteCWT (n : ℕ) {a : ℝ} (ha : 0 < a) {L : EuclideanPoint m → ℝ}
    (f : SchwartzMap V ℝ) (hL : ∀ x, L x = f ((euclideanSpaceEquiv m).symm x)) (b : V) :
    cliffordC m (cliffordHermiteCWT L n a (WithLp.ofLp b)) =
      (a ^ (-(m : ℝ) / 2) : ℝ) •
        SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) (schwartzOfReal m f)
          (cliffordHermiteWaveletDilate m n ha) b := by
  rw [cliffordHermiteCWT, cliffordC_cliffordIntegral, SchwartzMap.convolution_apply,
    MeasureTheory.convolution_def, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hx : L (WithLp.ofLp x) = f x := by
    rw [hL]; rfl
  simp only [cliffordHermiteWaveletFamily, map_smul, cliffordConj_cliffordHermiteWavelet,
    ContinuousLinearMap.lsmul_apply, schwartzOfReal_apply, cliffordHermiteWaveletDilate_apply, hx,
    WithLp.ofLp_sub, smul_sub, neg_sub]
  rw [smul_comm, Complex.coe_smul]

/-- `|F[ψ_n](w)| = e^{−|w|²/2} |w|ⁿ` for the unitary transform. -/
theorem norm_unitaryFourier_cliffordHermiteWaveletSchwartz (hm : 0 < m) (n : ℕ) (w : V) :
    ‖unitaryFourier _ _ (genCliffordHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 n) w‖ =
      Real.exp (-‖w‖ ^ 2 / 2) * ‖w‖ ^ n := by
  rw [unitaryFourier_genCliffordHermiteWaveletSchwartz (CliffordPolynomial.ofClifford_mem_degree_zero 1)
    (polynomialDirac_ofClifford 1) hm, norm_smul]
  simp only [CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul, map_one, one_smul, mul_one]
  rw [norm_cliffordC_ι_pow, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← norm_sq_eq_euclideanNormSq_ofLp]
  congr 2
  rw [← euclideanNorm_euclideanSpaceEquiv]
  rfl

/-- **`|Φ̂_a(ξ)| = (√(2π) a)ᵐ e^{−(2πa|ξ|)²/2} (2πa|ξ|)ⁿ`**, mathlib's transform
`𝓕f(ξ) = ∫ e^{−2πi⟨x,ξ⟩} f(x) dx`. -/
theorem norm_fourier_cliffordHermiteWaveletDilate (hm : 0 < m) (n : ℕ) {a : ℝ} (ha : 0 < a) (ξ : V) :
    ‖𝓕 (cliffordHermiteWaveletDilate m n ha) ξ‖ =
      (√(2 * π) * a) ^ m * (Real.exp (-(2 * π * a * ‖ξ‖) ^ 2 / 2) * (2 * π * a * ‖ξ‖) ^ n) := by
  have hs : 0 < √(2 * π) := sqrt_two_pi_pos
  set c : ℝ := a⁻¹ / √(2 * π) with hc
  have hc0 : 0 < c := by positivity
  set Ψ := genCliffordHermiteWaveletSchwartz m (CliffordPolynomial.ofClifford 1) 0 n
  have hΦ : cliffordHermiteWaveletDilate m n ha =
      schwartzDilation V (CliffordCoordVec m) (√(2 * π)) hs.ne'
        (schwartzDilation V (CliffordCoordVec m) c hc0.ne' Ψ) := by
    ext1 y
    rw [cliffordHermiteWaveletDilate, schwartzDilation_apply, schwartzDilation_apply, schwartzDilation_apply,
      smul_smul, hc, div_mul_cancel₀ _ hs.ne']
  have h := unitaryFourier_apply_eq (schwartzDilation V (CliffordCoordVec m) c hc0.ne' Ψ) (√(2 * π) • ξ)
  rw [inv_smul_smul₀ hs.ne', ← hΦ, unitaryFourier_dilation_apply hc0, finrank_euclideanSpace_fin] at h
  rw [← h, norm_smul, norm_unitaryFourier_cliffordHermiteWaveletSchwartz hm, smul_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  have hw : c⁻¹ * √(2 * π) = 2 * π * a := by
    rw [hc, inv_div, div_mul_eq_mul_div, ← sq, sqrt_two_pi_sq]; field_simp
  rw [hw, show (c ^ m)⁻¹ = (√(2 * π) * a) ^ m by rw [hc, ← inv_pow, inv_div, div_inv_eq_mul]]

/-- **Plancherel in `b`**: for fixed `a > 0`,
`∫ [\overline{L^g_n(a,b)} L_n(a,b)]₀ db = a^{−m} ∫ \overline{ĝ(ξ)} L̂(ξ) |Φ̂_a(ξ)|² dξ`. -/
theorem integral_scalar_cliffordHermiteCWT (n : ℕ) {a : ℝ} (ha : 0 < a) {L g : EuclideanPoint m → ℝ}
    (fL fg : SchwartzMap V ℝ) (hL : ∀ x, L x = fL ((euclideanSpaceEquiv m).symm x))
    (hg : ∀ x, g x = fg ((euclideanSpaceEquiv m).symm x)) :
    ((∫ b, cliffordScalarCoord m (cliffordConj (cliffordHermiteCWT g n a b) * cliffordHermiteCWT L n a b) : ℝ) : ℂ) =
      ((a ^ m)⁻¹ : ℝ) * ∫ ξ, inner ℂ (𝓕 (schwartzOfReal m fg) ξ) (𝓕 (schwartzOfReal m fL) ξ) *
        ((‖𝓕 (cliffordHermiteWaveletDilate m n ha) ξ‖ ^ 2 : ℝ) : ℂ) := by
  set Φ := cliffordHermiteWaveletDilate m n ha
  set B := ContinuousLinearMap.lsmul ℂ ℂ (E := CliffordCoordVec m)
  have hs : (a ^ (-(m : ℝ) / 2)) * (a ^ (-(m : ℝ) / 2)) = (a ^ m)⁻¹ := by
    rw [← Real.rpow_add ha, show -(m : ℝ) / 2 + -(m : ℝ) / 2 = -(m : ℝ) by ring, Real.rpow_neg ha.le,
      Real.rpow_natCast]
  rw [← integral_complex_ofReal, ← integral_euclideanSpaceEquiv]
  have hpt : ∀ b : V, ((cliffordScalarCoord m (cliffordConj (cliffordHermiteCWT g n a (euclideanSpaceEquiv m b)) *
      cliffordHermiteCWT L n a (euclideanSpaceEquiv m b)) : ℝ) : ℂ) =
      ((a ^ m)⁻¹ : ℝ) * inner ℂ (SchwartzMap.convolution B (schwartzOfReal m fg) Φ b)
        (SchwartzMap.convolution B (schwartzOfReal m fL) Φ b) := by
    intro b
    rw [← inner_cliffordC]
    change inner ℂ (cliffordC m (cliffordHermiteCWT g n a (WithLp.ofLp b)))
      (cliffordC m (cliffordHermiteCWT L n a (WithLp.ofLp b))) = _
    rw [cliffordC_cliffordHermiteCWT n ha fg hg, cliffordC_cliffordHermiteCWT n ha fL hL,
      ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      ← mul_assoc, ← Complex.ofReal_mul, hs]
  simp_rw [hpt]
  rw [integral_const_mul, ← integral_inner_fourier_fourier]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [fourier_convolution, pairing_apply_apply, ContinuousLinearMap.lsmul_apply, inner_smul_left,
    inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.inner_apply, B]
  push_cast
  exact (mul_assoc _ _ _).symm

/-! ## The scale integral -/

variable (m) in
/-- The kernel `(2π)^{2n} |ξ|^{2n} a^{2n−1} e^{−4π²|ξ|²a²}` of the `a`-integral. -/
def reconstructionKernel (n : ℕ) (a : ℝ) (ξ : V) : ℝ :=
  (2 * π) ^ (2 * n) * ‖ξ‖ ^ (2 * n) * (a ^ (2 * n - 1) * Real.exp (-(4 * π ^ 2 * ‖ξ‖ ^ 2) * a ^ 2))

/-- The kernel is nonnegative for `a > 0`. -/
theorem reconstructionKernel_nonneg (n : ℕ) {a : ℝ} (ha : 0 < a) (ξ : V) :
    0 ≤ reconstructionKernel m n a ξ := by
  unfold reconstructionKernel; positivity

/-- `a^{−m} |Φ̂_a(ξ)|² a^{−m−1} = (2π)ᵐ k(a, ξ)`. -/
theorem norm_fourier_cliffordHermiteWaveletDilate_sq (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a)
    (ξ : V) :
    (a ^ m)⁻¹ * ‖𝓕 (cliffordHermiteWaveletDilate m n ha) ξ‖ ^ 2 / a ^ (m + 1) =
      (2 * π) ^ m * reconstructionKernel m n a ξ := by
  rw [norm_fourier_cliffordHermiteWaveletDilate hm n ha, reconstructionKernel]
  have h2 : (√(2 * π)) ^ 2 = 2 * π := sqrt_two_pi_sq
  have he : Real.exp (-(2 * π * a * ‖ξ‖) ^ 2 / 2) ^ 2 = Real.exp (-(4 * π ^ 2 * ‖ξ‖ ^ 2) * a ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have ha2 : a ^ (2 * n) = a ^ (2 * n - 1) * a := by
    rw [← pow_succ, show 2 * n - 1 + 1 = 2 * n by omega]
  have hS : ((√(2 * π) * a) ^ m) ^ 2 = (2 * π) ^ m * a ^ m * a ^ m := by
    rw [← pow_mul, mul_pow, mul_comm m 2, pow_mul, h2]; ring
  have hT : ((2 * π * a * ‖ξ‖) ^ n) ^ 2 = (2 * π) ^ (2 * n) * ‖ξ‖ ^ (2 * n) * (a ^ (2 * n - 1) * a) := by
    rw [← ha2]; ring
  rw [← he, mul_pow ((√(2 * π) * a) ^ m), hS, mul_pow (Real.exp _), hT]
  have hane : a ≠ 0 := ha.ne'
  field_simp
  ring

/-- `∫₀^∞ k(a, ξ) da = Γ(n)/2` for `ξ ≠ 0`. -/
theorem integral_reconstructionKernel {n : ℕ} (hn : 1 ≤ n) {ξ : V} (hξ : ξ ≠ 0) :
    ∫ a in Set.Ioi (0 : ℝ), reconstructionKernel m n a ξ = Real.Gamma n / 2 := by
  have hb : 0 < 4 * π ^ 2 * ‖ξ‖ ^ 2 := by have := norm_pos_iff.2 hξ; positivity
  have hq : (-1 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
  simp only [reconstructionKernel]
  rw [integral_const_mul]
  have hI := integral_rpow_mul_exp_neg_mul_rpow two_pos hq hb
  simp only [Real.rpow_two, Real.rpow_natCast] at hI
  rw [hI]
  have hc : (((2 * n - 1 : ℕ) : ℝ) + 1) = 2 * n := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hc, show (2 * (n : ℝ)) / 2 = n by ring, show -(2 * (n : ℝ)) / 2 = -(n : ℝ) by ring,
    Real.rpow_neg hb.le, Real.rpow_natCast]
  have hk : (4 * π ^ 2 * ‖ξ‖ ^ 2) ^ n = (2 * π) ^ (2 * n) * ‖ξ‖ ^ (2 * n) := by
    rw [pow_mul, pow_mul, ← mul_pow]; ring
  rw [hk]
  have h0 : (2 * π) ^ (2 * n) * ‖ξ‖ ^ (2 * n) ≠ 0 := by have := norm_pos_iff.2 hξ; positivity
  field_simp

/-- The kernel is integrable in `a` for `ξ ≠ 0`. -/
theorem integrableOn_reconstructionKernel (n : ℕ) {ξ : V} (hξ : ξ ≠ 0) :
    IntegrableOn (fun a => reconstructionKernel m n a ξ) (Set.Ioi 0) := by
  have hb : 0 < 4 * π ^ 2 * ‖ξ‖ ^ 2 := by have := norm_pos_iff.2 hξ; positivity
  have hq : (-1 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
  have h := (integrableOn_rpow_mul_exp_neg_mul_sq hb hq).const_mul ((2 * π) ^ (2 * n) * ‖ξ‖ ^ (2 * n))
  simp only [Real.rpow_natCast] at h
  exact h

/-! ## The reconstruction formula -/

/-- **The reconstruction formula (8) of [BDeSS03, §8], weak form** (Calderón's identity): for real
Schwartz signals `L`, `g` on `ℝᵐ`, `m ≥ 1`, and `n ≥ 1`,
`∫₀^∞ (∫_{ℝᵐ} [\overline{L^g_n(a, b)} L_n(a, b)]₀ db) da/a^{m+1} = C_n ∫ g L`,
`L_n(a, b)` the Clifford–Hermite wavelet transform (7) and `C_n` the admissibility constant: the
pairing with `g` of `L = C_n⁻¹ ∫∫ ψ_n^{a,b} L_n(a, b) da/a^{m+1} db`, since
`∫ g ψ_n^{a,b} = \overline{L^g_n(a, b)}`. -/
theorem integral_cliffordHermiteCWT_reconstruction (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n)
    {L g : EuclideanPoint m → ℝ} (fL fg : SchwartzMap V ℝ)
    (hL : ∀ x, L x = fL ((euclideanSpaceEquiv m).symm x)) (hg : ∀ x, g x = fg ((euclideanSpaceEquiv m).symm x)) :
    ∫ a in Set.Ioi (0 : ℝ), (∫ b, cliffordScalarCoord m
        (cliffordConj (cliffordHermiteCWT g n a b) * cliffordHermiteCWT L n a b)) / a ^ (m + 1) =
      cliffordHermiteAdmissibility m n * ∫ x, g x * L x := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set φ : V → ℂ := fun ξ => inner ℂ (𝓕 (schwartzOfReal m fg) ξ) (𝓕 (schwartzOfReal m fL) ξ)
  set c : ℝ := (2 * π) ^ m
  set F : ℝ → V → ℂ := fun a ξ => φ ξ * ((c * reconstructionKernel m n a ξ : ℝ) : ℂ)
  have h0 : ∀ᵐ ξ : V ∂volume, ξ ≠ 0 := by
    have := measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := (volume : Measure V)) 0)
    simpa using this
  have hφc : Continuous φ := by
    have h1 := (𝓕 (schwartzOfReal m fg)).continuous
    have h2 := (𝓕 (schwartzOfReal m fL)).continuous
    exact h1.inner h2
  have hK : Continuous fun p : ℝ × V => reconstructionKernel m n p.1 p.2 := by
    unfold reconstructionKernel; fun_prop
  -- the `a`-integrand for fixed `a > 0`
  have h1 : ∀ a ∈ Set.Ioi (0 : ℝ), (((∫ b, cliffordScalarCoord m
      (cliffordConj (cliffordHermiteCWT g n a b) * cliffordHermiteCWT L n a b)) / a ^ (m + 1) : ℝ) : ℂ) =
      ∫ ξ, F a ξ := by
    intro a ha
    have ha : 0 < a := ha
    rw [Complex.ofReal_div, integral_scalar_cliffordHermiteCWT n ha fL fg hL hg, mul_div_assoc,
      ← integral_div, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [F]
    rw [← norm_fourier_cliffordHermiteWaveletDilate_sq hm hn ha]
    push_cast
    ring
  have hint : Integrable (Function.uncurry F) ((volume.restrict (Set.Ioi 0)).prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry F) ((volume.restrict (Set.Ioi 0)).prod volume) :=
      ((hφc.comp continuous_snd).mul (Complex.continuous_ofReal.comp
        (continuous_const.mul hK))).aestronglyMeasurable
    refine (integrable_prod_iff' hmeas).2 ⟨?_, ?_⟩
    · filter_upwards [h0] with ξ hξ
      have := ((integrableOn_reconstructionKernel n hξ).const_mul c).ofReal (𝕜 := ℂ)
      exact this.const_mul (φ ξ)
    · have hb : ∀ᵐ ξ : V ∂volume, ∫ a in Set.Ioi (0 : ℝ), ‖Function.uncurry F (a, ξ)‖ =
          ‖φ ξ‖ * (c * (Real.Gamma n / 2)) := by
        filter_upwards [h0] with ξ hξ
        rw [← integral_reconstructionKernel hn hξ, ← integral_const_mul, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
        simp only [Function.uncurry_apply_pair, F, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ c), abs_of_nonneg (reconstructionKernel_nonneg n ha ξ)]
      refine Integrable.congr ?_ (hb.mono fun ξ h => h.symm)
      refine Integrable.mul_const ?_ _
      set C := SchwartzMap.seminorm ℝ 0 0 (𝓕 (schwartzOfReal m fg))
      refine ((𝓕 (schwartzOfReal m fL)).integrable.norm.const_mul C).mono' hφc.norm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => ?_)
      rw [norm_norm]
      refine (norm_inner_le_norm _ _).trans ?_
      exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ _ ξ) (norm_nonneg _)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, setIntegral_congr_fun measurableSet_Ioi h1, integral_integral_swap hint]
  have h2 : ∀ᵐ ξ : V ∂volume, ∫ a in Set.Ioi (0 : ℝ), F a ξ = ((c * (Real.Gamma n / 2) : ℝ) : ℂ) * φ ξ := by
    filter_upwards [h0] with ξ hξ
    simp only [F]
    rw [integral_const_mul, integral_complex_ofReal, integral_const_mul, integral_reconstructionKernel hn hξ,
      mul_comm]
  rw [integral_congr_ae h2, integral_const_mul, integral_inner_fourier_fourier]
  have h3 : ∫ x : V, inner ℂ (schwartzOfReal m fg x) (schwartzOfReal m fL x) = ((∫ x, g x * L x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_euclideanSpaceEquiv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [schwartzOfReal_apply, RCLike.inner_apply, Complex.conj_ofReal, hg, hL,
      ContinuousLinearEquiv.symm_apply_apply]
    push_cast
    ring
  rw [h3, cliffordHermiteAdmissibility_eq hm hn, ← Complex.ofReal_mul]
  congr 1
  have hG : Real.Gamma n = (n - 1).factorial := by
    rw [show (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hn]; ring, Real.Gamma_nat_eq_factorial]
  rw [hG]
  ring

end CliffordAnalysis

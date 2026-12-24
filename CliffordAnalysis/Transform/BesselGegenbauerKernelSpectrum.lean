/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.BesselGegenbauerKernel
public import CliffordAnalysis.Transform.FourierBesselLaguerreSpectrum
public import CliffordAnalysis.Transform.TwoIndexCliffordHermite

/-!
# Gegenbauer–Bessel series kernels on the Clifford–Hermite basis

[DBDS11, §3, pp. 8–10].  For the kernel `K_−` of (3.1)–(3.2) (`bgKernel`, coefficients of
polynomial growth) the basis (2.1) of `𝓢(ℝᵐ) ⊗ Cl_{0,m}`,

`ψ_{2j,k,ℓ}(x) = L_j^{m/2+k−1}(|x|²) M_k(x) e^{−|x|²/2}` (`gaussRadialMonogenic`),
`ψ_{2j+1,k,ℓ}(x) = L_j^{m/2+k}(|x|²) x M_k(x) e^{−|x|²/2}` (`gaussRadialVecMonogenic`),

consists of eigenfunctions of `F_−` and of `F_+` (kernel `K_+(x, y) = K_−(x, −y)ᶜ`,
`cfClassKernelMinus`).

## Main results

* `integrable_bgKernel_gauss` — the integrals converge: `|A(w, z)|, |B(w, z)| ≤ C e^{Dz}` and the
  Gaussian absorbs the exponential.
* `bgTransform_gaussRadialMonogenic`, `bgTransform_gaussRadialVecMonogenic` — **Theorem 3.2** for
  `F_−`; `bgTransform_minus_gaussRadialMonogenic`, `bgTransform_minus_gaussRadialVecMonogenic` —
  **Theorem 3.2** for `F_+`.
* `bgTransform_inverse_gaussRadialMonogenic`, `bgTransform_inverse_gaussRadialVecMonogenic` —
  **Theorem 3.3**, the inverse on the basis (`bgInverseDenom` is the paper's `N`).
* `diracSubPos_gaussRadialMonogenic` — `(∂ − x)ψ_{2j,k,ℓ} = −2ψ_{2j+1,k,ℓ}`;
  `bg_condition_of_cliffordFourierSystem` — **the condition derived from (3.4)**, p. 10.

The statements are for `y ≠ 0`: the variables `w = ⟨ξ, η⟩`, `z = |x||y|` of (3.1) are undefined
at `y = 0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Polynomial Filter
open scoped RealInnerProductSpace Nat ComplexConjugate

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-! ## The kernel is continuous off `x = 0` and integrable against Gaussians -/

/-- **`(w, z) ↦ K(x, y)` is continuous** in `x ≠ 0`, `y ≠ 0`. -/
theorem continuousOn_bgKernel (hm : 3 ≤ m) {α β : ℕ → ℂ} (hα : CoeffPolyBounded α)
    (hβ : CoeffPolyBounded β) {y : E} (hy : y ≠ 0) :
    ContinuousOn (fun x : E => bgKernel m α β (x, y)) {0}ᶜ := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  set g : E → ℝ × ℝ := fun x => (⟪x, y⟫ / (‖x‖ * ‖y‖), ‖x‖ * ‖y‖) with hgdef
  have hg : ContinuousOn g {0}ᶜ := by
    refine ContinuousOn.prodMk ?_ ?_
    · refine (continuous_id.inner continuous_const).continuousOn.div (by fun_prop) fun x hx => ?_
      exact mul_ne_zero (norm_ne_zero_iff.2 hx) (norm_ne_zero_iff.2 hy)
    · fun_prop
  have hmaps : MapsTo g {0}ᶜ (Icc (-1) 1 ×ˢ Ioi 0) := fun x hx => by
    refine mem_prod.2 ⟨abs_le.1 (abs_real_inner_div_norm_mul_norm_le_one x y), ?_⟩
    exact mul_pos (norm_pos_iff.2 hx) (norm_pos_iff.2 hy)
  have hA := (continuousOn_besselGegenbauerSeries_prod (μ := ((m : ℝ) - 2) / 2) (by linarith)
    hα).comp hg hmaps
  have hB := (continuousOn_besselGegenbauerSeries_prod (μ := (m : ℝ) / 2) (by linarith)
    (CoeffPolyBounded.shift hβ)).comp hg hmaps
  have hW : Continuous fun x : E => cliffordC m (euclideanWedge x y) := by
    simp_rw [← euclideanWedgeCL_apply]
    exact (euclideanWedgeCL m).continuous.clm_apply continuous_const
  exact (hA.smul continuousOn_const).add (hB.smul hW.continuousOn)

/-- `x ↦ e^{−|x|²/4}` is integrable on `ℝᵐ`. -/
private theorem integrable_exp_neg_norm_sq_div_four : Integrable fun x : E => Real.exp (-‖x‖ ^ 2 / 4) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := (1 / 4 : ℂ)) (by
      norm_num) 0 0).norm
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp]
  congr 1
  simp [← Complex.ofReal_pow]
  ring

/-- `(1 + r)^N e^{Dr − r²/2} ≤ N! e^{1+(D+1)²} e^{−r²/4}`. -/
private theorem one_add_pow_mul_exp_le (N : ℕ) (D : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ N * Real.exp (D * r - r ^ 2 / 2) ≤
      N ! * Real.exp (1 + (D + 1) ^ 2) * Real.exp (-r ^ 2 / 4) := by
  have h1 := Real.pow_div_factorial_le_exp (1 + r) (by linarith) N
  rw [div_le_iff₀ (by positivity)] at h1
  calc (1 + r) ^ N * Real.exp (D * r - r ^ 2 / 2)
      ≤ (Real.exp (1 + r) * N !) * Real.exp (D * r - r ^ 2 / 2) := by gcongr
    _ = N ! * Real.exp (1 + ((D + 1) * r - r ^ 2 / 2)) := by
        rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ N ! * Real.exp (1 + ((D + 1) ^ 2 - r ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [sq_nonneg (D + 1 - r / 2)]))
          (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **The integrals of `K_−` against `q(|x|²) e^{−|x|²/2} Q(x)` converge**, `y ≠ 0`. -/
theorem integrable_bgKernel_gauss (hm : 3 ≤ m) {α β : ℕ → ℂ} (hα : CoeffPolyBounded α)
    (hβ : CoeffPolyBounded β) (q : ℝ[X]) (Q : CliffordPolynomial m) {y : E} (hy : y ≠ 0) :
    Integrable fun x : E => cliffordCoordMul (bgKernel m α β (x, y))
      ((q.eval (‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2)) •
        cliffordC m (cliffordPolynomialRealize m Q (WithLp.ofLp x))) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : 0 < ((m : ℝ) - 2) / 2 := by linarith
  have hl' : 0 < (m : ℝ) / 2 := by linarith
  obtain ⟨CA, NA, hCA⟩ := id hα
  obtain ⟨CB, NB, hCB⟩ := CoeffPolyBounded.shift hβ
  have hCA0 : 0 ≤ CA := by simpa using (norm_nonneg _).trans (hCA 0)
  have hCB0 : 0 ≤ CB := by simpa using (norm_nonneg _).trans (hCB 0)
  obtain ⟨kg, Cg, hCg0, hg⟩ := ((hasTemperateGrowth_eval_norm_sq (m := m) q).smul
    (hasTemperateGrowth_realizeC Q)).norm_iteratedFDeriv_le_uniform 0
  have hgb : ∀ x : E, ‖q.eval (‖x‖ ^ 2) • cliffordC m (cliffordPolynomialRealize m Q
      (WithLp.ofLp x))‖ ≤ Cg * (1 + ‖x‖) ^ kg := fun x => by
    simpa [norm_iteratedFDeriv_zero] using hg 0 le_rfl x
  set KA := CA * NA ! * exp 1 * 2 ^ (-(((m : ℝ) - 2) / 2)) / Gamma (((m : ℝ) - 2) / 2 + 1)
  set DA := exp 1 * (1 + 2 * (((m : ℝ) - 2) / 2)) / 2
  set KB := CB * NB ! * exp 1 * 2 ^ (-((m : ℝ) / 2)) / Gamma ((m : ℝ) / 2 + 1)
  set DB := exp 1 * (1 + 2 * ((m : ℝ) / 2)) / 2
  have hKA : 0 ≤ KA := by
    have := (Gamma_pos_of_pos (by linarith : (0 : ℝ) < ((m : ℝ) - 2) / 2 + 1)).le; positivity
  have hKB : 0 ≤ KB := by
    have := (Gamma_pos_of_pos (by linarith : (0 : ℝ) < (m : ℝ) / 2 + 1)).le; positivity
  have hDA : 0 ≤ DA := by positivity
  have hDB : 0 ≤ DB := by positivity
  set cw := ‖euclideanWedgeCL m‖ with hcwdef
  set c1 := ‖cliffordC m 1‖ with hc1def
  have hcw0 : 0 ≤ cw := hcwdef ▸ ContinuousLinearMap.opNorm_nonneg _
  have hc10 : 0 ≤ c1 := hc1def ▸ norm_nonneg _
  set D := (DA + DB) * ‖y‖
  set M := 2 ^ m * (KA * c1 + KB * cw * ‖y‖) * Cg with hMdef
  have hM : 0 ≤ M := by positivity
  set N := kg + 1
  refine Integrable.mono' (integrable_exp_neg_norm_sq_div_four.const_mul
      (M * (N ! * Real.exp (1 + (D + 1) ^ 2)))) ?_ ?_
  · have hk := continuousOn_bgKernel hm hα hβ hy
    have h1 := (hasTemperateGrowth_eval_norm_sq (m := m) q).1.continuous
    have h2 := (hasTemperateGrowth_realizeC Q).1.continuous
    have hf : Continuous fun x : E => (q.eval (‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2)) •
        cliffordC m (cliffordPolynomialRealize m Q (WithLp.ofLp x)) :=
      (h1.mul (by fun_prop)).smul h2
    have hc : ContinuousOn (fun x : E => cliffordCoordMul (bgKernel m α β (x, y))
        ((q.eval (‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2)) •
          cliffordC m (cliffordPolynomialRealize m Q (WithLp.ofLp x)))) {0}ᶜ :=
      ((cliffordCoordMulL m).continuous.comp_continuousOn hk).clm_apply hf.continuousOn
    have h := hc.aestronglyMeasurable (μ := volume) (measurableSet_singleton (0 : E)).compl
    rwa [Measure.restrict_eq_self_of_ae_mem] at h
    filter_upwards [ae_notMem_span_singleton (by omega : 2 ≤ m) y] with x hx
    exact fun h0 => hx (h0 ▸ Submodule.zero_mem _)
  · filter_upwards [ae_notMem_span_singleton (by omega : 2 ≤ m) y] with x hx
    have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ Submodule.zero_mem _)
    have hz : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.2 hx0) (norm_pos_iff.2 hy)
    have hw : ⟪x, y⟫ / (‖x‖ * ‖y‖) ∈ Icc (-1 : ℝ) 1 :=
      abs_le.1 (abs_real_inner_div_norm_mul_norm_le_one x y)
    have hA := norm_besselGegenbauerSeries_le hl hCA hw hz
    have hB := norm_besselGegenbauerSeries_le hl' hCB hw hz
    have hWn : ‖cliffordC m (euclideanWedge x y)‖ ≤ cw * ‖x‖ * ‖y‖ := by
      rw [← euclideanWedgeCL_apply]; exact (euclideanWedgeCL m).le_opNorm₂ x y
    have hK : ‖bgKernel m α β (x, y)‖ ≤ (KA * c1 + KB * cw * ‖y‖) * (1 + ‖x‖) *
        Real.exp (D * ‖x‖) := by
      have e1 : Real.exp (DA * (‖x‖ * ‖y‖)) ≤ Real.exp (D * ‖x‖) := Real.exp_le_exp.2 (by
        have := mul_nonneg hDB (mul_nonneg (norm_nonneg x) (norm_nonneg y)); nlinarith)
      have e2 : Real.exp (DB * (‖x‖ * ‖y‖)) ≤ Real.exp (D * ‖x‖) := Real.exp_le_exp.2 (by
        have := mul_nonneg hDA (mul_nonneg (norm_nonneg x) (norm_nonneg y)); nlinarith)
      have hA' : ‖besselGegenbauerSeries (((m : ℝ) - 2) / 2) α (⟪x, y⟫ / (‖x‖ * ‖y‖))
          (‖x‖ * ‖y‖)‖ ≤ KA * Real.exp (D * ‖x‖) := hA.trans (by
        rw [show exp 1 * (1 + 2 * (((m : ℝ) - 2) / 2)) * (‖x‖ * ‖y‖) / 2 = DA * (‖x‖ * ‖y‖) by
          ring]
        exact mul_le_mul_of_nonneg_left e1 hKA)
      have hB' : ‖besselGegenbauerSeries ((m : ℝ) / 2) (fun j => β (j + 1))
          (⟪x, y⟫ / (‖x‖ * ‖y‖)) (‖x‖ * ‖y‖)‖ ≤ KB * Real.exp (D * ‖x‖) := hB.trans (by
        rw [show exp 1 * (1 + 2 * ((m : ℝ) / 2)) * (‖x‖ * ‖y‖) / 2 = DB * (‖x‖ * ‖y‖) by ring]
        exact mul_le_mul_of_nonneg_left e2 hKB)
      calc ‖bgKernel m α β (x, y)‖
          ≤ KA * Real.exp (D * ‖x‖) * c1 + KB * Real.exp (D * ‖x‖) * (cw * ‖x‖ * ‖y‖) := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_smul]; exact mul_le_mul_of_nonneg_right hA' (norm_nonneg _)
            · rw [norm_smul]
              exact mul_le_mul hB' hWn (norm_nonneg _) (by positivity)
        _ ≤ _ := by
            have : 0 ≤ Real.exp (D * ‖x‖) := (Real.exp_pos _).le
            have hcw : 0 ≤ cw := hcw0
            have hc1 : 0 ≤ c1 := hc10
            nlinarith [norm_nonneg x, norm_nonneg y, mul_nonneg hKA hc1,
              mul_nonneg (mul_nonneg hKB hcw) (norm_nonneg y),
              mul_nonneg (mul_nonneg (mul_nonneg hKB hcw) (norm_nonneg y)) this,
              mul_nonneg (mul_nonneg hKA hc1) this]
    have hv : ‖(q.eval (‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2)) •
        cliffordC m (cliffordPolynomialRealize m Q (WithLp.ofLp x))‖ ≤
        Real.exp (-‖x‖ ^ 2 / 2) * (Cg * (1 + ‖x‖) ^ kg) := by
      rw [mul_comm, mul_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hgb x) (Real.exp_pos _).le
    have hb := one_add_pow_mul_exp_le N D (norm_nonneg x)
    calc ‖cliffordCoordMul (bgKernel m α β (x, y)) ((q.eval (‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2)) •
          cliffordC m (cliffordPolynomialRealize m Q (WithLp.ofLp x)))‖
        ≤ 2 ^ m * ‖bgKernel m α β (x, y)‖ * ‖(q.eval (‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2)) •
          cliffordC m (cliffordPolynomialRealize m Q (WithLp.ofLp x))‖ :=
          norm_cliffordCoordMul_le _ _
      _ ≤ 2 ^ m * ((KA * c1 + KB * cw * ‖y‖) * (1 + ‖x‖) * Real.exp (D * ‖x‖)) *
          (Real.exp (-‖x‖ ^ 2 / 2) * (Cg * (1 + ‖x‖) ^ kg)) := by gcongr
      _ = M * ((1 + ‖x‖) ^ N * Real.exp (D * ‖x‖ - ‖x‖ ^ 2 / 2)) := by
          have hG : Real.exp (-‖x‖ ^ 2 / 2) = (Real.exp (‖x‖ ^ 2 / 2))⁻¹ := by
            rw [← Real.exp_neg]; ring_nf
          rw [Real.exp_sub, hG, show N = kg + 1 from rfl, pow_succ (1 + ‖x‖) kg, hMdef]
          field_simp
      _ ≤ M * (N ! * Real.exp (1 + (D + 1) ^ 2) * Real.exp (-‖x‖ ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_left hb hM
      _ = _ := by ring

/-! ## The radial integrals: the Laguerre–Hankel identity -/

/-- `∫₀^∞ r^{m+k−1} L_j^{m/2+k−1}(r²) e^{−r²/2} (rρ)^{−λ} J_{k+λ}(rρ) dr
= (−1)ʲ ρᵏ e^{−ρ²/2} L_j^{m/2+k−1}(ρ²)`, `λ = (m − 2)/2`, `ρ > 0`. -/
theorem integral_radial_laguerre_besselJ (hm : 3 ≤ m) (k j : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ r in Ioi (0 : ℝ), r ^ (m + k - 1) *
        ((generalizedLaguerre ((m : ℝ) / 2 + k - 1) j).eval (r ^ 2) * Real.exp (-r ^ 2 / 2)) *
        ((r * ρ) ^ (-(((m : ℝ) - 2) / 2)) * besselJ ((k : ℝ) + ((m : ℝ) - 2) / 2) (r * ρ)) =
      (-1) ^ j * ρ ^ k * Real.exp (-ρ ^ 2 / 2) *
        (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j).eval (ρ ^ 2) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  set a := (m : ℝ) / 2 + k - 1 with ha
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have ha1 : -1 < a := by rw [ha]; linarith
  have h := integral_exp_neg_sq_half_mul_rpow_mul_laguerre_mul_besselJ ha1 (pow_pos hρ 2) j
  rw [Real.sqrt_sq hρ.le] at h
  have e : ∀ r ∈ Ioi (0 : ℝ), r ^ (m + k - 1) *
      ((generalizedLaguerre a j).eval (r ^ 2) * Real.exp (-r ^ 2 / 2)) *
      ((r * ρ) ^ (-(((m : ℝ) - 2) / 2)) * besselJ ((k : ℝ) + ((m : ℝ) - 2) / 2) (r * ρ)) =
      ρ ^ (-(((m : ℝ) - 2) / 2)) * (Real.exp (-r ^ 2 / 2) * r ^ (a + 1) *
        (generalizedLaguerre a j).eval (r ^ 2) * besselJ a (r * ρ)) := fun r hr => by
    have hr : 0 < r := hr
    have hpow : r ^ (m + k - 1) * r ^ (-(((m : ℝ) - 2) / 2)) = r ^ (a + 1) := by
      rw [← rpow_natCast, ← rpow_add hr]
      congr 1
      rw [Nat.cast_sub (by omega), ha]; push_cast; ring
    rw [mul_rpow hr.le hρ.le, show (k : ℝ) + ((m : ℝ) - 2) / 2 = a by rw [ha]; ring]
    linear_combination (ρ ^ (-(((m : ℝ) - 2) / 2)) * Real.exp (-r ^ 2 / 2) *
      (generalizedLaguerre a j).eval (r ^ 2) * besselJ a (r * ρ)) * hpow
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, h]
  have hρa : ρ ^ (-(((m : ℝ) - 2) / 2)) * (ρ ^ 2) ^ (a / 2) = ρ ^ k := by
    rw [← rpow_natCast ρ 2, ← rpow_mul hρ.le, ← rpow_add hρ, ← rpow_natCast]
    congr 1
    rw [ha]; push_cast; ring
  linear_combination ((-1) ^ j * Real.exp (-ρ ^ 2 / 2) * (generalizedLaguerre a j).eval (ρ ^ 2)) *
    hρa

/-- `∫₀^∞ r^{m+k} L_j^{m/2+k}(r²) e^{−r²/2} (rρ)^{−λ} J_{k+1+λ}(rρ) dr
= (−1)ʲ ρ^{k+1} e^{−ρ²/2} L_j^{m/2+k}(ρ²)`, `λ = (m − 2)/2`, `ρ > 0`. -/
theorem integral_radial_laguerre_besselJ_succ (hm : 3 ≤ m) (k j : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ r in Ioi (0 : ℝ), r ^ (m + k) *
        ((generalizedLaguerre ((m : ℝ) / 2 + k) j).eval (r ^ 2) * Real.exp (-r ^ 2 / 2)) *
        ((r * ρ) ^ (-(((m : ℝ) - 2) / 2)) *
          besselJ (((k + 1 : ℕ) : ℝ) + ((m : ℝ) - 2) / 2) (r * ρ)) =
      (-1) ^ j * ρ ^ (k + 1) * Real.exp (-ρ ^ 2 / 2) *
        (generalizedLaguerre ((m : ℝ) / 2 + k) j).eval (ρ ^ 2) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  set a := (m : ℝ) / 2 + k with ha
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have ha1 : -1 < a := by rw [ha]; linarith
  have h := integral_exp_neg_sq_half_mul_rpow_mul_laguerre_mul_besselJ ha1 (pow_pos hρ 2) j
  rw [Real.sqrt_sq hρ.le] at h
  have e : ∀ r ∈ Ioi (0 : ℝ), r ^ (m + k) *
      ((generalizedLaguerre a j).eval (r ^ 2) * Real.exp (-r ^ 2 / 2)) *
      ((r * ρ) ^ (-(((m : ℝ) - 2) / 2)) * besselJ (((k + 1 : ℕ) : ℝ) + ((m : ℝ) - 2) / 2) (r * ρ)) =
      ρ ^ (-(((m : ℝ) - 2) / 2)) * (Real.exp (-r ^ 2 / 2) * r ^ (a + 1) *
        (generalizedLaguerre a j).eval (r ^ 2) * besselJ a (r * ρ)) := fun r hr => by
    have hr : 0 < r := hr
    have hpow : r ^ (m + k) * r ^ (-(((m : ℝ) - 2) / 2)) = r ^ (a + 1) := by
      rw [← rpow_natCast, ← rpow_add hr]
      congr 1
      rw [ha]; push_cast; ring
    rw [mul_rpow hr.le hρ.le, show ((k + 1 : ℕ) : ℝ) + ((m : ℝ) - 2) / 2 = a by
        rw [ha]; push_cast; ring]
    linear_combination (ρ ^ (-(((m : ℝ) - 2) / 2)) * Real.exp (-r ^ 2 / 2) *
      (generalizedLaguerre a j).eval (r ^ 2) * besselJ a (r * ρ)) * hpow
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, h]
  have hρa : ρ ^ (-(((m : ℝ) - 2) / 2)) * (ρ ^ 2) ^ (a / 2) = ρ ^ (k + 1) := by
    rw [← rpow_natCast ρ 2, ← rpow_mul hρ.le, ← rpow_add hρ, ← rpow_natCast]
    congr 1
    rw [ha]; push_cast; ring
  linear_combination ((-1) ^ j * Real.exp (-ρ ^ 2 / 2) * (generalizedLaguerre a j).eval (ρ ^ 2)) *
    hρa

/-! ## Theorem 3.2 -/

/-- `ψ_{2j,k}(x) = (L(|x|²) e^{−|x|²/2}) M_k(x)`. -/
theorem gaussRadialMonogenic_eq_smul (q : ℝ[X]) (P : CliffordPolynomial m) :
    gaussRadialMonogenic q P = fun x => (q.eval (‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2)) •
      cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x)) := by
  funext x; rw [gaussRadialMonogenic, gaussMonogenic, smul_smul]

/-- `ψ_{2j+1,k}(x) = (L(|x|²) e^{−|x|²/2}) x M_k(x)`. -/
theorem gaussRadialVecMonogenic_eq_smul (q : ℝ[X]) (P : CliffordPolynomial m) :
    gaussRadialVecMonogenic q P = fun x => (q.eval (‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2)) •
      cliffordC m (cliffordPolynomialRealize m (polynomialPosition P) (WithLp.ofLp x)) := by
  funext x
  rw [gaussRadialVecMonogenic, gaussVecMonogenic, smul_smul, cliffordC_realize_polynomialPosition]

private theorem cliffordC_realize_eq_norm_pow {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) {y : E} (hy : y ≠ 0) :
    cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp y)) =
      ‖y‖ ^ k • cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (‖y‖⁻¹ • y))) := by
  conv_lhs => rw [← smul_inv_smul₀ (norm_ne_zero_iff.2 hy) y]
  exact cliffordC_realize_smul hP _ _

/-- **[DBDS11, Theorem 3.2], the first display, p. 8**: for `m ≥ 3`, `y ≠ 0`,
`F_−[ψ_{2j,k,ℓ}](y) = (λ/(λ+k) α_k − k/(2(λ+k)) β_k) (−1)ʲ ψ_{2j,k,ℓ}(y)`. -/
theorem bgTransform_gaussRadialMonogenic (hm : 3 ≤ m) {α β : ℕ → ℂ}
    (hα : CoeffPolyBounded α) (hβ : CoeffPolyBounded β) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (j : ℕ) {y : E} (hy : y ≠ 0) :
    bgTransform m (bgKernel m α β)
        (gaussRadialMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j) P) y =
      (((((((m : ℝ) - 2) / 2) / (((m : ℝ) - 2) / 2 + k) : ℝ) : ℂ) * α k -
          (((k : ℝ) / (2 * (((m : ℝ) - 2) / 2 + k)) : ℝ) : ℂ) * β k) * (-1) ^ j) •
        gaussRadialMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j) P y := by
  have hPh := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  have hρ : 0 < ‖y‖ := norm_pos_iff.2 hy
  have h := bgTransform_radial_mul_monogenic hm hα hβ hP
    (fun r => (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j).eval (r ^ 2) * Real.exp (-r ^ 2 / 2))
    hy (integrable_bgKernel_gauss hm hα hβ _ P hy)
  beta_reduce at h
  rw [gaussRadialMonogenic_eq_smul, h, integral_radial_laguerre_besselJ hm k j hρ]
  beta_reduce
  rw [cliffordC_realize_eq_norm_pow hPh hy, smul_smul, ← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- **[DBDS11, Theorem 3.2], the second display, p. 8**: for `m ≥ 3`, `y ≠ 0`,
`F_−[ψ_{2j+1,k,ℓ}](y) = (λ/(λ+k+1) α_{k+1} + (k+1+2λ)/(2(λ+k+1)) β_{k+1}) (−1)ʲ ψ_{2j+1,k,ℓ}(y)`. -/
theorem bgTransform_gaussRadialVecMonogenic (hm : 3 ≤ m) {α β : ℕ → ℂ}
    (hα : CoeffPolyBounded α) (hβ : CoeffPolyBounded β) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (j : ℕ) {y : E} (hy : y ≠ 0) :
    bgTransform m (bgKernel m α β)
        (gaussRadialVecMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k) j) P) y =
      (((((((m : ℝ) - 2) / 2) / (((m : ℝ) - 2) / 2 + k + 1) : ℝ) : ℂ) * α (k + 1) +
          ((((k : ℝ) + 1 + 2 * (((m : ℝ) - 2) / 2)) / (2 * (((m : ℝ) - 2) / 2 + k + 1)) : ℝ) :
            ℂ) * β (k + 1)) * (-1) ^ j) •
        gaussRadialVecMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k) j) P y := by
  have hPh := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  have hQh := polynomialPosition_mem_homogeneous hPh
  have hρ : 0 < ‖y‖ := norm_pos_iff.2 hy
  have h := bgTransform_radial_mul_vector_monogenic hm hα hβ hP
    (fun r => (generalizedLaguerre ((m : ℝ) / 2 + k) j).eval (r ^ 2) * Real.exp (-r ^ 2 / 2))
    hy (integrable_bgKernel_gauss hm hα hβ _ (polynomialPosition P) hy)
  beta_reduce at h
  rw [gaussRadialVecMonogenic_eq_smul, h, integral_radial_laguerre_besselJ_succ hm k j hρ]
  beta_reduce
  rw [cliffordC_realize_eq_norm_pow hQh hy, cliffordC_realize_polynomialPosition, smul_smul,
    ← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  ring

/-! ## `F_+` -/

/-- `(A + (x ∧ y) B)ᶜ = Āᶜ + (x ∧ y) B̄`, coordinatewise. -/
private theorem cliffordCoordConj_smul_add_smul (a b : ℂ) (u v : EuclideanCliffordAlgebra m) :
    cliffordCoordConj (a • cliffordC m u + b • cliffordC m v) =
      conj a • cliffordC m u + conj b • cliffordC m v := by
  ext A
  simp [cliffordCoordConj_apply, cliffordC_apply]

private theorem conj_besselGegenbauerSeries (μ : ℝ) (a : ℕ → ℂ) (w z : ℝ) :
    conj (besselGegenbauerSeries μ a w z) = besselGegenbauerSeries μ (fun k => conj (a k)) w z := by
  rw [besselGegenbauerSeries, besselGegenbauerSeries, Complex.conj_tsum]
  simp only [map_mul, Complex.conj_ofReal]

/-- **`K_+(x, y) = K_−(x, −y)ᶜ` is the kernel with conjugated coefficients at `(x, −y)`**. -/
theorem cfClassKernelMinus_bgKernel (α β : ℕ → ℂ) (p : E × E) :
    cfClassKernelMinus (bgKernel m α β) p =
      bgKernel m (fun k => conj (α k)) (fun k => conj (β k)) (p.1, -p.2) := by
  rw [cfClassKernelMinus, bgKernel, bgKernel, cliffordCoordConj_smul_add_smul,
    conj_besselGegenbauerSeries, conj_besselGegenbauerSeries]

theorem CoeffPolyBounded.conj {a : ℕ → ℂ} (ha : CoeffPolyBounded a) :
    CoeffPolyBounded fun k => conj (a k) := by
  obtain ⟨C, N, hC⟩ := ha
  exact ⟨C, N, fun k => by rw [Complex.norm_conj]; exact hC k⟩

private theorem bgTransform_cfClassKernelMinus (α β : ℕ → ℂ) (f : E → CliffordCoordVec m) (y : E) :
    bgTransform m (cfClassKernelMinus (bgKernel m α β)) f y =
      bgTransform m (bgKernel m (fun k => conj (α k)) (fun k => conj (β k))) f (-y) := by
  simp only [bgTransform, cfClassKernelMinus_bgKernel]

/-- **[DBDS11, Theorem 3.2], the third display, p. 8**: `F_+[ψ_{2j,k,ℓ}](y)
= (λ/(λ+k) ᾱ_k − k/(2(λ+k)) β̄_k) (−1)^{j+k} ψ_{2j,k,ℓ}(y)`, `y ≠ 0`. -/
theorem bgTransform_minus_gaussRadialMonogenic (hm : 3 ≤ m) {α β : ℕ → ℂ}
    (hα : CoeffPolyBounded α) (hβ : CoeffPolyBounded β) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (j : ℕ) {y : E} (hy : y ≠ 0) :
    bgTransform m (cfClassKernelMinus (bgKernel m α β))
        (gaussRadialMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j) P) y =
      (((((((m : ℝ) - 2) / 2) / (((m : ℝ) - 2) / 2 + k) : ℝ) : ℂ) * conj (α k) -
          (((k : ℝ) / (2 * (((m : ℝ) - 2) / 2 + k)) : ℝ) : ℂ) * conj (β k)) * (-1) ^ (j + k)) •
        gaussRadialMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j) P y := by
  have hPh := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  rw [bgTransform_cfClassKernelMinus, bgTransform_gaussRadialMonogenic hm (CoeffPolyBounded.conj
      hα) (CoeffPolyBounded.conj hβ) hP j
    (neg_ne_zero.2 hy), gaussRadialMonogenic_eq_smul]
  beta_reduce
  rw [norm_neg, ← neg_one_smul ℝ y, cliffordC_realize_smul hPh, smul_smul, ← Complex.coe_smul,
    smul_smul]
  conv_rhs => rw [← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- **[DBDS11, Theorem 3.2], the fourth display, p. 8**: `F_+[ψ_{2j+1,k,ℓ}](y)
= (λ/(λ+k+1) ᾱ_{k+1} + (k+1+2λ)/(2(λ+k+1)) β̄_{k+1}) (−1)^{j+k+1} ψ_{2j+1,k,ℓ}(y)`, `y ≠ 0`. -/
theorem bgTransform_minus_gaussRadialVecMonogenic (hm : 3 ≤ m) {α β : ℕ → ℂ}
    (hα : CoeffPolyBounded α) (hβ : CoeffPolyBounded β) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (j : ℕ) {y : E} (hy : y ≠ 0) :
    bgTransform m (cfClassKernelMinus (bgKernel m α β))
        (gaussRadialVecMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k) j) P) y =
      (((((((m : ℝ) - 2) / 2) / (((m : ℝ) - 2) / 2 + k + 1) : ℝ) : ℂ) * conj (α (k + 1)) +
          ((((k : ℝ) + 1 + 2 * (((m : ℝ) - 2) / 2)) / (2 * (((m : ℝ) - 2) / 2 + k + 1)) : ℝ) :
            ℂ) * conj (β (k + 1))) * (-1) ^ (j + k + 1)) •
        gaussRadialVecMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k) j) P y := by
  have hPh := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  have hQh := polynomialPosition_mem_homogeneous hPh
  rw [bgTransform_cfClassKernelMinus, bgTransform_gaussRadialVecMonogenic hm (CoeffPolyBounded.conj
      hα) (CoeffPolyBounded.conj hβ) hP j
    (neg_ne_zero.2 hy), gaussRadialVecMonogenic_eq_smul]
  beta_reduce
  rw [norm_neg, ← neg_one_smul ℝ y, cliffordC_realize_smul hQh, smul_smul, ← Complex.coe_smul,
    smul_smul]
  conv_rhs => rw [← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  ring

/-! ## Theorem 3.3 -/

/-- `F[c f] = c F[f]`. -/
theorem bgTransform_const_smul (K : E × E → CliffordCoordVec m) (c : ℂ)
    (f : E → CliffordCoordVec m) (y : E) :
    bgTransform m K (fun x => c • f x) y = c • bgTransform m K f y := by
  simp only [bgTransform, cliffordCoordMul_smul_right, integral_smul]
  rw [smul_comm]

/-- `F[f]` depends on `f` only almost everywhere. -/
theorem bgTransform_congr_ae (K : E × E → CliffordCoordVec m) {f g : E → CliffordCoordVec m}
    (h : f =ᵐ[volume] g) (y : E) : bgTransform m K f y = bgTransform m K g y := by
  simp only [bgTransform]
  congr 1
  exact integral_congr_ae (h.mono fun x hx => congrArg (cliffordCoordMul (K (x, y))) hx)

private theorem ae_ne_zero (hm : 3 ≤ m) : ∀ᵐ x : E, x ≠ 0 := by
  obtain ⟨u, hu⟩ := unitSphere_nonempty (n := m) (by omega)
  filter_upwards [ae_notMem_span_singleton (by omega : 2 ≤ m) (u : E)] with x hx
  exact fun h0 => hx (h0 ▸ Submodule.zero_mem _)

variable (m) in
/-- **The `N` of Theorem 3.3**: `(λ/(λ+k) α_k − k/(2(λ+k)) β_k)(λ/(λ+k) α_k + (k+2λ)/(2(λ+k)) β_k)`.
-/
def bgInverseDenom (α β : ℕ → ℂ) (k : ℕ) : ℂ :=
  ((((((m : ℝ) - 2) / 2) / (((m : ℝ) - 2) / 2 + k) : ℝ) : ℂ) * α k -
      (((k : ℝ) / (2 * (((m : ℝ) - 2) / 2 + k)) : ℝ) : ℂ) * β k) *
    ((((((m : ℝ) - 2) / 2) / (((m : ℝ) - 2) / 2 + k) : ℝ) : ℂ) * α k +
      ((((k : ℝ) + 2 * (((m : ℝ) - 2) / 2)) / (2 * (((m : ℝ) - 2) / 2 + k)) : ℝ) : ℂ) * β k)

private theorem add_two_mul_div_eq (L K : ℝ) (h : L + K ≠ 0) :
    (K + 2 * L) / (2 * (L + K)) = L / (L + K) + K / (2 * (L + K)) := by
  field_simp
  ring

private theorem eigen_mul_eigen_inverse {a b c : ℝ} (hc : c = a + b) (x y : ℂ)
    (hN : ((a : ℂ) * x - b * y) * (a * x + c * y) ≠ 0) :
    ((a : ℂ) * x - b * y) * (a * ((x + y) / (((a : ℂ) * x - b * y) * (a * x + c * y))) -
      b * (-y / (((a : ℂ) * x - b * y) * (a * x + c * y)))) = 1 := by
  set N := ((a : ℂ) * x - b * y) * (a * x + c * y) with hNdef
  have hc' : (c : ℂ) = a + b := by exact_mod_cast hc
  rw [show (a : ℂ) * ((x + y) / N) - b * (-y / N) = (a * x + c * y) / N by rw [hc']; ring,
    ← mul_div_assoc, ← hNdef, div_self hN]

private theorem eigen_mul_eigen_inverse' {a b c : ℝ} (hc : c = a + b) (x y : ℂ)
    (hN : ((a : ℂ) * x - b * y) * (a * x + c * y) ≠ 0) :
    ((a : ℂ) * x + c * y) * (a * ((x + y) / (((a : ℂ) * x - b * y) * (a * x + c * y))) +
      c * (-y / (((a : ℂ) * x - b * y) * (a * x + c * y)))) = 1 := by
  set N := ((a : ℂ) * x - b * y) * (a * x + c * y) with hNdef
  have hc' : (c : ℂ) = a + b := by exact_mod_cast hc
  rw [show (a : ℂ) * ((x + y) / N) + c * (-y / N) = (a * x - b * y) / N by rw [hc']; ring,
    ← mul_div_assoc, mul_comm, ← hNdef, div_self hN]

/-- **[DBDS11, Theorem 3.3], p. 9, on `ψ_{2j,k,ℓ}`**: with `N_k ≠ 0` and the coefficients
`γ_k = (α_k + β_k)/N_k`, `δ_k = −β_k/N_k` of polynomial growth, the transform `F̂_−` with the kernel
`K̂_−` inverts `F_−`: `F̂_− F_− ψ = F_− F̂_− ψ = ψ` (at `y ≠ 0`). -/
theorem bgTransform_inverse_gaussRadialMonogenic (hm : 3 ≤ m) {α β : ℕ → ℂ}
    (hα : CoeffPolyBounded α) (hβ : CoeffPolyBounded β) (hN : ∀ k, bgInverseDenom m α β k ≠ 0)
    (hγ : CoeffPolyBounded fun k => (α k + β k) / bgInverseDenom m α β k)
    (hδ : CoeffPolyBounded fun k => -β k / bgInverseDenom m α β k) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (j : ℕ) {y : E}
    (hy : y ≠ 0) :
    bgTransform m (bgKernel m (fun k => (α k + β k) / bgInverseDenom m α β k)
        (fun k => -β k / bgInverseDenom m α β k))
        (bgTransform m (bgKernel m α β)
          (gaussRadialMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j) P)) y =
      gaussRadialMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j) P y ∧
    bgTransform m (bgKernel m α β)
        (bgTransform m (bgKernel m (fun k => (α k + β k) / bgInverseDenom m α β k)
          (fun k => -β k / bgInverseDenom m α β k))
          (gaussRadialMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j) P)) y =
      gaussRadialMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j) P y := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hne : ((m : ℝ) - 2) / 2 + k ≠ 0 := ne_of_gt (by linarith)
  have hcab : ((k : ℝ) + 2 * (((m : ℝ) - 2) / 2)) / (2 * (((m : ℝ) - 2) / 2 + k)) =
      (((m : ℝ) - 2) / 2) / (((m : ℝ) - 2) / 2 + k) + (k : ℝ) / (2 * (((m : ℝ) - 2) / 2 + k)) :=
    add_two_mul_div_eq _ _ hne
  have key := eigen_mul_eigen_inverse hcab (α k) (β k) (hN k)
  set ψ := gaussRadialMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j) P
  have step : ∀ {a b : ℕ → ℂ} {a' b' : ℕ → ℂ}, CoeffPolyBounded a → CoeffPolyBounded b →
      CoeffPolyBounded a' → CoeffPolyBounded b' →
      bgTransform m (bgKernel m a' b') (bgTransform m (bgKernel m a b) ψ) y =
        (((((((m : ℝ) - 2) / 2) / (((m : ℝ) - 2) / 2 + k) : ℝ) : ℂ) * a k -
          (((k : ℝ) / (2 * (((m : ℝ) - 2) / 2 + k)) : ℝ) : ℂ) * b k) *
          (((((((m : ℝ) - 2) / 2) / (((m : ℝ) - 2) / 2 + k) : ℝ) : ℂ) * a' k -
          (((k : ℝ) / (2 * (((m : ℝ) - 2) / 2 + k)) : ℝ) : ℂ) * b' k)) * ((-1) ^ j * (-1) ^ j)) •
          ψ y := fun {a b a' b'} ha hb ha' hb' => by
    rw [bgTransform_congr_ae _ (g := fun x => (((((((m : ℝ) - 2) / 2) /
        (((m : ℝ) - 2) / 2 + k) : ℝ) : ℂ) * a k - (((k : ℝ) / (2 * (((m : ℝ) - 2) / 2 + k)) : ℝ) :
          ℂ) * b k) * (-1) ^ j) • ψ x) ((ae_ne_zero hm).mono fun x hx =>
        bgTransform_gaussRadialMonogenic hm ha hb hP j hx),
      bgTransform_const_smul, bgTransform_gaussRadialMonogenic hm ha' hb' hP j hy, smul_smul]
    congr 1
    ring
  have hsq : ((-1 : ℂ) ^ j * (-1) ^ j) = 1 := by rw [← mul_pow]; norm_num
  refine ⟨?_, ?_⟩
  · rw [step hα hβ hγ hδ, hsq, mul_one]
    exact (congrArg (· • ψ y) key).trans (one_smul _ _)
  · rw [step hγ hδ hα hβ, hsq, mul_one]
    exact (congrArg (· • ψ y) ((mul_comm _ _).trans key)).trans (one_smul _ _)

/-- **[DBDS11, Theorem 3.3], p. 9, on `ψ_{2j+1,k,ℓ}`**: under the hypotheses of
`bgTransform_inverse_gaussRadialMonogenic`, `F̂_− F_− ψ = F_− F̂_− ψ = ψ` (at `y ≠ 0`). -/
theorem bgTransform_inverse_gaussRadialVecMonogenic (hm : 3 ≤ m) {α β : ℕ → ℂ}
    (hα : CoeffPolyBounded α) (hβ : CoeffPolyBounded β) (hN : ∀ k, bgInverseDenom m α β k ≠ 0)
    (hγ : CoeffPolyBounded fun k => (α k + β k) / bgInverseDenom m α β k)
    (hδ : CoeffPolyBounded fun k => -β k / bgInverseDenom m α β k) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (j : ℕ) {y : E}
    (hy : y ≠ 0) :
    bgTransform m (bgKernel m (fun k => (α k + β k) / bgInverseDenom m α β k)
        (fun k => -β k / bgInverseDenom m α β k))
        (bgTransform m (bgKernel m α β)
          (gaussRadialVecMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k) j) P)) y =
      gaussRadialVecMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k) j) P y ∧
    bgTransform m (bgKernel m α β)
        (bgTransform m (bgKernel m (fun k => (α k + β k) / bgInverseDenom m α β k)
          (fun k => -β k / bgInverseDenom m α β k))
          (gaussRadialVecMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k) j) P)) y =
      gaussRadialVecMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k) j) P y := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hne : ((m : ℝ) - 2) / 2 + ((k + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt (by push_cast; linarith)
  have hcab : (((k + 1 : ℕ) : ℝ) + 2 * (((m : ℝ) - 2) / 2)) /
      (2 * (((m : ℝ) - 2) / 2 + ((k + 1 : ℕ) : ℝ))) =
      (((m : ℝ) - 2) / 2) / (((m : ℝ) - 2) / 2 + ((k + 1 : ℕ) : ℝ)) +
        ((k + 1 : ℕ) : ℝ) / (2 * (((m : ℝ) - 2) / 2 + ((k + 1 : ℕ) : ℝ))) :=
    add_two_mul_div_eq _ _ hne
  have key := eigen_mul_eigen_inverse' hcab (α (k + 1)) (β (k + 1)) (hN (k + 1))
  push_cast at key
  set ψ := gaussRadialVecMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k) j) P
  have step : ∀ {a b : ℕ → ℂ} {a' b' : ℕ → ℂ}, CoeffPolyBounded a → CoeffPolyBounded b →
      CoeffPolyBounded a' → CoeffPolyBounded b' →
      bgTransform m (bgKernel m a' b') (bgTransform m (bgKernel m a b) ψ) y =
        (((((((m : ℝ) - 2) / 2) / (((m : ℝ) - 2) / 2 + k + 1) : ℝ) : ℂ) * a (k + 1) +
          ((((k : ℝ) + 1 + 2 * (((m : ℝ) - 2) / 2)) / (2 * (((m : ℝ) - 2) / 2 + k + 1)) : ℝ) : ℂ) *
            b (k + 1)) *
          (((((((m : ℝ) - 2) / 2) / (((m : ℝ) - 2) / 2 + k + 1) : ℝ) : ℂ) * a' (k + 1) +
          ((((k : ℝ) + 1 + 2 * (((m : ℝ) - 2) / 2)) / (2 * (((m : ℝ) - 2) / 2 + k + 1)) : ℝ) : ℂ) *
            b' (k + 1))) * ((-1) ^ j * (-1) ^ j)) • ψ y := fun {a b a' b'} ha hb ha' hb' => by
    rw [bgTransform_congr_ae _ (g := fun x => (((((((m : ℝ) - 2) / 2) /
        (((m : ℝ) - 2) / 2 + k + 1) : ℝ) : ℂ) * a (k + 1) +
          ((((k : ℝ) + 1 + 2 * (((m : ℝ) - 2) / 2)) / (2 * (((m : ℝ) - 2) / 2 + k + 1)) : ℝ) : ℂ) *
            b (k + 1)) * (-1) ^ j) • ψ x) ((ae_ne_zero hm).mono fun x hx =>
        bgTransform_gaussRadialVecMonogenic hm ha hb hP j hx),
      bgTransform_const_smul, bgTransform_gaussRadialVecMonogenic hm ha' hb' hP j hy, smul_smul]
    congr 1
    ring
  have hsq : ((-1 : ℂ) ^ j * (-1) ^ j) = 1 := by rw [← mul_pow]; norm_num
  refine ⟨?_, ?_⟩
  · rw [step hα hβ hγ hδ, hsq, mul_one]
    calc _ = (1 : ℂ) • ψ y := by
          congr 1; simp only [bgInverseDenom]; push_cast; linear_combination key
      _ = ψ y := one_smul _ _
  · rw [step hγ hδ hα hβ, hsq, mul_one]
    calc _ = (1 : ℂ) • ψ y := by
          congr 1; simp only [bgInverseDenom]; push_cast; linear_combination key
      _ = ψ y := one_smul _ _


/-! ## The condition from (3.4) -/

/-- **`(∂ − x) f`** for `f : ℝᵐ → ℂ_m`, `∂ = ∑ⱼ eⱼ ∂ⱼ` the Dirac operator `diracC`. -/
def diracSubPos (f : E → CliffordCoordVec m) (y : E) : CliffordCoordVec m :=
  diracC m f y - cliffordMulC (euclideanVec y) (f y)

theorem diracSubPos_const_smul (c : ℂ) {f : E → CliffordCoordVec m} {y : E}
    (hf : DifferentiableAt ℝ f y) :
    diracSubPos (fun x => c • f x) y = c • diracSubPos f y := by
  have hD : HasFDerivAt (fun x => c • f x) (c • fderiv ℝ f y) y := hf.hasFDerivAt.const_smul c
  simp only [diracSubPos, diracC, hD.fderiv, smul_apply, map_smul,
    Finset.smul_sum, smul_sub]

theorem diracSubPos_congr {f g : E → CliffordCoordVec m} {y : E} (h : f =ᶠ[nhds y] g) :
    diracSubPos f y = diracSubPos g y := by
  rw [diracSubPos, diracSubPos, diracC_congr h, h.eq_of_nhds]

/-- `φ_{2j,P} = √2ᵏ 2ʲ j! ψ_{2j,k}`. -/
private theorem cliffordHermiteFunction_two_mul_fun {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (j : ℕ) :
    (cliffordHermiteFunction m (2 * j) P : E → CliffordCoordVec m) = fun x =>
      ((√2 ^ k * (2 ^ j * (j ! : ℝ)) : ℝ) : ℂ) •
        gaussRadialMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j) P x := by
  funext x
  rw [cliffordHermiteFunction_two_mul_eq hP, gaussRadialMonogenic, gaussRadialMonogenic,
    hermiteLaguerre, eval_mul, eval_C]
  simp only [Complex.coe_smul, smul_smul]
  congr 1
  ring

/-- `φ_{2j+1,P} = √2^{k+1} 2ʲ j! ψ_{2j+1,k}`. -/
private theorem cliffordHermiteFunction_two_mul_add_one_fun {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (j : ℕ) :
    (cliffordHermiteFunction m (2 * j + 1) P : E → CliffordCoordVec m) = fun x =>
      ((√2 ^ (k + 1) * (2 ^ j * (j ! : ℝ)) : ℝ) : ℂ) •
        gaussRadialVecMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k) j) P x := by
  funext x
  rw [cliffordHermiteFunction_two_mul_add_one_eq hP, gaussRadialVecMonogenic,
    gaussRadialVecMonogenic, hermiteLaguerre, eval_mul, eval_C]
  simp only [Complex.coe_smul, smul_smul]
  congr 1
  ring

/-- **`(∂ − x) ψ_{2j,k,ℓ} = −2 ψ_{2j+1,k,ℓ}`** [DBDS11, p. 10], from `φ_{s+1} = −2^{−1/2}(∂ − x)φ_s`
of the Clifford–Hermite functions. -/
theorem diracSubPos_gaussRadialMonogenic {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (j : ℕ) (y : E) :
    diracSubPos (gaussRadialMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j) P) y =
      (-2 : ℂ) • gaussRadialVecMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k) j) P y := by
  have hs := congrArg (fun g : cliffordSmoothFun m => g y)
    (toSmoothC_cliffordHermiteFunction_succ (2 * j) P)
  simp only [toSmoothC_apply, cliffordSmoothFun.smul_apply, cliffordSmoothFun.sub_apply,
    smoothDiracWeylC_dirac_apply', smoothDiracWeylC_pos_apply_eq, coe_toSmoothC] at hs
  rw [cliffordHermiteFunction_two_mul_add_one_fun hP j,
    cliffordHermiteFunction_two_mul_fun hP j] at hs
  set ψ := gaussRadialMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j) P
  set c0 : ℂ := ((√2 ^ k * (2 ^ j * (j ! : ℝ)) : ℝ) : ℂ)
  have hc0 : c0 ≠ 0 := by
    simp only [c0, ne_eq, Complex.ofReal_eq_zero]; positivity
  have hψd : Differentiable ℝ ψ := by
    have hφ := (cliffordHermiteFunction m (2 * j) P).differentiable
    have e : ψ = fun x => c0⁻¹ • (cliffordHermiteFunction m (2 * j) P : E → CliffordCoordVec m)
        x := by
      funext x
      rw [cliffordHermiteFunction_two_mul_fun hP j, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [e]
    exact hφ.const_smul c0⁻¹
  have hd := diracSubPos_const_smul c0 (hψd y)
  simp only [diracSubPos] at hd
  beta_reduce at hs
  rw [hd] at hs
  have h2 : (√2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have hs' := congrArg (fun v => (-(√2 : ℂ) * c0⁻¹) • v) hs
  simp only [smul_smul] at hs'
  rw [show -(√2 : ℂ) * c0⁻¹ * (-(√2 : ℂ)⁻¹ * c0) = 1 by field_simp, one_smul] at hs'
  rw [diracSubPos, ← hs']
  congr 1
  have hsq : (√2 : ℂ) * √2 = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [show ((√2 ^ (k + 1) * (2 ^ j * (j ! : ℝ)) : ℝ) : ℂ) = (√2 : ℂ) * c0 by
      simp only [c0]; push_cast; ring,
    show -(√2 : ℂ) * c0⁻¹ * ((√2 : ℂ) * c0) = -((√2 : ℂ) * √2) * (c0⁻¹ * c0) by ring,
    inv_mul_cancel₀ hc0, mul_one, hsq]

/-- **The condition from (3.4)**, [DBDS11, p. 10]: if `F_+` satisfies (3.4) on `ψ_{2j,k,ℓ}` at a
point `y ≠ 0` where `ψ_{2j+1,k,ℓ}(y) ≠ 0`,
`F_+[(∂ − x)ψ_{2j,k,ℓ}](y) = (−I)ᵐ (∂_y − y) F_−[ψ_{2j,k,ℓ}](y)`, then
`λ ᾱ_{k+1} + (k+1+2λ)/2 β̄_{k+1} = (−I)ᵐ (−1)^{k+1} (λ+k+1)/(λ+k) (λ α_k − k/2 β_k)`. -/
theorem bg_condition_of_cliffordFourierSystem (hm : 3 ≤ m) {α β : ℕ → ℂ}
    (hα : CoeffPolyBounded α) (hβ : CoeffPolyBounded β) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (j : ℕ) {y : E} (hy : y ≠ 0)
    (hψ : gaussRadialVecMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k) j) P y ≠ 0)
    (h34 : bgTransform m (cfClassKernelMinus (bgKernel m α β))
        (diracSubPos (gaussRadialMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j) P)) y =
      (-Complex.I) ^ m • diracSubPos (bgTransform m (bgKernel m α β)
        (gaussRadialMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j) P)) y) :
    ((((m : ℝ) - 2) / 2 : ℝ) : ℂ) * conj (α (k + 1)) +
        (((k : ℝ) + 1 + 2 * (((m : ℝ) - 2) / 2)) / 2 : ℝ) * conj (β (k + 1)) =
      (-Complex.I) ^ m * (-1) ^ (k + 1) *
        ((((((m : ℝ) - 2) / 2 + k + 1) / (((m : ℝ) - 2) / 2 + k) : ℝ) : ℂ)) *
        ((((m : ℝ) - 2) / 2 : ℝ) * α k - ((k : ℝ) / 2 : ℝ) * β k) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  set ψ := gaussRadialMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k - 1) j) P
  set ψ' := gaussRadialVecMonogenic (generalizedLaguerre ((m : ℝ) / 2 + k) j) P
  set e : ℂ := (((((m : ℝ) - 2) / 2) / (((m : ℝ) - 2) / 2 + k) : ℝ) : ℂ) * α k -
    (((k : ℝ) / (2 * (((m : ℝ) - 2) / 2 + k)) : ℝ) : ℂ) * β k with he
  set e' : ℂ := (((((m : ℝ) - 2) / 2) / (((m : ℝ) - 2) / 2 + k + 1) : ℝ) : ℂ) * conj (α (k + 1)) +
    ((((k : ℝ) + 1 + 2 * (((m : ℝ) - 2) / 2)) / (2 * (((m : ℝ) - 2) / 2 + k + 1)) : ℝ) : ℂ) *
      conj (β (k + 1)) with he'
  -- the left side
  have hL : bgTransform m (cfClassKernelMinus (bgKernel m α β)) (diracSubPos ψ) y =
      ((-2 : ℂ) * (e' * (-1) ^ (j + k + 1))) • ψ' y := by
    have hfun : diracSubPos ψ = fun x => (-2 : ℂ) • ψ' x :=
      funext fun x => diracSubPos_gaussRadialMonogenic hP j x
    rw [hfun, bgTransform_const_smul, bgTransform_minus_gaussRadialVecMonogenic hm hα hβ hP j hy,
      smul_smul]
  -- the right side
  have hev : (fun x => bgTransform m (bgKernel m α β) ψ x) =ᶠ[nhds y] fun x => (e * (-1) ^ j) • ψ
      x :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hy) fun x hx =>
      bgTransform_gaussRadialMonogenic hm hα hβ hP j hx
  have hψd : Differentiable ℝ ψ := by
    have hψe : ψ = _ := gaussRadialMonogenic_eq_smul _ P
    rw [hψe]
    exact ((((hasTemperateGrowth_eval_norm_sq (m := m) _).1.differentiable (by simp)).mul
      ((((contDiff_norm_sq ℝ (n := 1)).neg.div_const 2).exp).differentiable one_ne_zero)).smul
        ((hasTemperateGrowth_realizeC P).1.differentiable (by simp)))
  have hR : diracSubPos (bgTransform m (bgKernel m α β) ψ) y =
      ((e * (-1) ^ j) * (-2 : ℂ)) • ψ' y := by
    rw [diracSubPos_congr hev, diracSubPos_const_smul _ (hψd y),
      diracSubPos_gaussRadialMonogenic hP j y, smul_smul]
  rw [hL, hR, smul_smul] at h34
  have hc := smul_left_injective ℂ hψ h34
  rw [pow_add, pow_add, pow_one] at hc
  have hsq : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  have hB : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hX : ((-1 : ℂ) ^ j * (-1) ^ k * (-1)) * ((-1) ^ j * (-1) ^ k * (-1)) = 1 := by
    rw [show ((-1 : ℂ) ^ j * (-1) ^ k * (-1)) * ((-1) ^ j * (-1) ^ k * (-1)) =
      ((-1) ^ j * (-1) ^ j) * ((-1) ^ k * (-1) ^ k) by ring, hsq, hB]; ring
  have he'' : e' = (-Complex.I) ^ m * e * (-1) ^ (k + 1) := by
    have h1 : e' * ((-1) ^ j * (-1) ^ k * (-1)) = (-Complex.I) ^ m * e * (-1) ^ j := by
      linear_combination (-1 / 2 : ℂ) * hc
    calc e' = e' * ((-1) ^ j * (-1) ^ k * (-1)) * ((-1) ^ j * (-1) ^ k * (-1)) := by
          rw [mul_assoc, hX, mul_one]
      _ = (-Complex.I) ^ m * e * (-1) ^ j * ((-1) ^ j * (-1) ^ k * (-1)) := by rw [h1]
      _ = (-Complex.I) ^ m * e * (-1) ^ (k + 1) := by
          rw [pow_succ]
          linear_combination ((-Complex.I) ^ m * e * (-1) ^ k * (-1)) * hsq
  have hne : ((m : ℝ) - 2) / 2 + k ≠ 0 := ne_of_gt (by linarith)
  have hne1 : ((m : ℝ) - 2) / 2 + k + 1 ≠ 0 := ne_of_gt (by linarith)
  have hl : ((((m : ℝ) - 2) / 2 : ℝ) : ℂ) * conj (α (k + 1)) +
      (((k : ℝ) + 1 + 2 * (((m : ℝ) - 2) / 2)) / 2 : ℝ) * conj (β (k + 1)) =
      ((((m : ℝ) - 2) / 2 + k + 1 : ℝ) : ℂ) * e' := by
    rw [he']
    have hc1 : ((((m : ℝ) - 2) / 2 + k + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne1
    push_cast at hc1 ⊢
    generalize ((m : ℂ) - 2) / 2 = L at hc1 ⊢
    field_simp
  have hr : (-Complex.I) ^ m * (-1) ^ (k + 1) *
        ((((((m : ℝ) - 2) / 2 + k + 1) / (((m : ℝ) - 2) / 2 + k) : ℝ) : ℂ)) *
        ((((m : ℝ) - 2) / 2 : ℝ) * α k - ((k : ℝ) / 2 : ℝ) * β k) =
      ((((m : ℝ) - 2) / 2 + k + 1 : ℝ) : ℂ) * ((-Complex.I) ^ m * e * (-1) ^ (k + 1)) := by
    rw [he]
    have hc0 : ((((m : ℝ) - 2) / 2 + k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne
    push_cast at hc0 ⊢
    generalize ((m : ℂ) - 2) / 2 = L at hc0 ⊢
    field_simp
  rw [hl, hr, he'']

end CliffordAnalysis

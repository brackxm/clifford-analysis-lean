/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierDecay
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.OperatorNorm

/-!
# The growth of the generalized Fourier transform off `x₀ = 0`

[BDS82, 30.9, pp. 248–249; 30.10, p. 249]. For `φ` smooth with support in `|t| ≤ R`, every
multi-index `β` and every `ε > 0` there is `C` with

`|x^β| ‖Fφ(x)‖ ≤ C e^{(R + ε)|x₀|}` on all of `ℝ^{n+1}`
(`exists_prod_abs_mul_norm_cliffordFourier_le`),

the theorem of 30.9, `Fφ(x) = ∫ E(t, x) φ(t) dt` the generalized Fourier transform of 30.8
(`Transform/Fourier.lean`), `x^β = x₁^{β₁} ⋯ xₙ^{βₙ}` in the spatial coordinates; and, for
`n ≥ 1`, with derivatives `∂^α`, `α ∈ ℕ^{n+1}`, of every coordinate `(Fφ)_s` of `Fφ`,

`|x^β ∂^α (Fφ)_s(x)| ≤ C e^{(R + ε)|x₀|}`
(`exists_prod_abs_mul_abs_iteratedDirDeriv_cliffordFourier_le`),

the estimate of 30.10. On `x₀ = 0` these are `Transform/FourierDecay.lean`; for `α = β = 0`
the bound holds with `ε = 0` (`exists_norm_cliffordFourier_le`).
The constant depends on `φ`: chosen before "for all `φ`", as printed in 30.10, it fails, even on
the test functions with support in `|t| ≤ R`, by scaling a bump
(`not_forall_exists_forall_abs_iteratedDirDeriv_cliffordFourier_le`).

## The argument

The source gives no proof of 30.9 ("rather straightforward"). With `C(z) = ∑ zᵏ/(2k)!`,
`S(z) = ∑ zᵏ/(2k+1)!` and `D K(t, x) = −∑ᵢ tᵢ K(t, S₁ ⋯ Sᵢ₋₁ x)`
(`smoothDirac_cliffordExpBoundary_eq`), every slice `x₀ = const` of `Fφ` is a combination of
transforms on `ℝⁿ` of test functions,

`Fφ(x₀, x) = F(C(|t|² x₀²) φ)(x) + x₀ ∑ᵢ F(S(|t|² x₀²) tᵢ φ)(S₁ ⋯ Sᵢ₋₁ x)`
(`cliffordFourier_eq_boundaryFourier_series`).

The decay on `ℝⁿ` with its constant, `|x^β| ‖Fψ(x)‖ ≤ A^{|β|} B ∫ ‖D^{|β|} ψ‖`
(`prod_abs_mul_norm_boundaryFourier_le_integral`), from 30.7 (i), reduces 30.9 to the growth in
`x₀` of the derivatives in `t` of `C(|t|² x₀²)` and `S(|t|² x₀²)` on `|t| ≤ R`. By Faà di Bruno
(`norm_iteratedFDeriv_comp_le`) and Cauchy's estimate for the entire functions `C` and `S` on
circles of radius `1` (`norm_iteratedFDeriv_ofScalarsSum_le`) they are `O((x₀² + 1)ᵏ e^{R |x₀|})`
(`exists_integral_norm_iteratedFDeriv_smul_le`); the polynomial factor is what costs the `ε`
(`exists_one_add_pow_le_exp`). For 30.10 the source appeals to Cauchy's representation theorem;
here the coordinates of `Fφ` are harmonic on `ℝ^{n+1}` (`harmonicOnNhd_ckCoordinates_comp`) and
the interior estimates on balls of radius `1` (`abs_iteratedDirDeriv_le`) bound `∂^α` by the
weighted supremum of `Fφ`, the weights through `∏ⱼ (|xⱼ| + 1)`
(`exists_prod_abs_mul_prod_abs_add_one_mul_norm_cliffordFourier_le`).

Multi-indices are lists of coordinates (`β`) and of directions (`α`), as in
`Transform/FourierDecay.lean`; the norm `|·|₀` of the source is the supremum norm of the
coordinates.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set CliffordAlgebra
open scoped ContDiff Nat
open InnerProductSpace

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## Derivatives of the entire functions `C` and `S` -/

section Entire

variable {c : ℕ → ℝ}

/-- The complexification `∑ₖ cₖ wᵏ` of a real power series. -/
def complexScalarsSum (c : ℕ → ℝ) (w : ℂ) : ℂ :=
  FormalMultilinearSeries.ofScalarsSum (E := ℂ) (fun k => (c k : ℂ)) w

theorem radius_ofScalars_complex_eq_top (hc : ∀ k, |c k| ≤ (((2 * k).factorial : ℝ))⁻¹) :
    (FormalMultilinearSeries.ofScalars ℂ fun k => (c k : ℂ)).radius = ⊤ := by
  refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r => ?_
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    (Real.summable_pow_div_factorial (r : ℝ))
  rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real, Real.norm_eq_abs,
    div_eq_mul_inv, mul_comm]
  gcongr
  refine (hc k).trans ?_
  gcongr
  omega

theorem differentiable_complexScalarsSum (hc : ∀ k, |c k| ≤ (((2 * k).factorial : ℝ))⁻¹) :
    Differentiable ℂ (complexScalarsSum c) := by
  have hr := radius_ofScalars_complex_eq_top hc
  have h := (FormalMultilinearSeries.ofScalars ℂ fun k => (c k : ℂ)).hasFPowerSeriesOnBall
    (by rw [hr]; exact ENNReal.zero_lt_top)
  rw [hr] at h
  intro w
  exact (h.analyticOnNhd w (by simp)).differentiableAt

theorem norm_complexScalarsSum_le (hc : ∀ k, |c k| ≤ (((2 * k).factorial : ℝ))⁻¹) (w : ℂ) :
    ‖complexScalarsSum c w‖ ≤ Real.cosh √‖w‖ := by
  rw [complexScalarsSum, FormalMultilinearSeries.ofScalars_sum_eq]
  refine tsum_of_norm_bounded (Real.hasSum_cosh √‖w‖) fun k => ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_pow, pow_mul,
    Real.sq_sqrt (norm_nonneg w), div_eq_inv_mul]
  gcongr
  exact hc k

theorem complexScalarsSum_ofReal (z : ℝ) :
    complexScalarsSum c z = (FormalMultilinearSeries.ofScalarsSum (E := ℝ) c z : ℂ) := by
  rw [complexScalarsSum, FormalMultilinearSeries.ofScalars_sum_eq,
    FormalMultilinearSeries.ofScalars_sum_eq, Complex.ofReal_tsum]
  congr 1
  funext k
  simp

/-- **Cauchy's estimate for the derivatives of `C` and `S`**: for a real power series with
`|cₖ| ≤ 1/(2k)!`, `‖D^i f(z)‖ ≤ i! e^{√(|z| + 1)}`. -/
theorem norm_iteratedFDeriv_ofScalarsSum_le (hc : ∀ k, |c k| ≤ (((2 * k).factorial : ℝ))⁻¹)
    (i : ℕ) (z : ℝ) :
    ‖iteratedFDeriv ℝ i (FormalMultilinearSeries.ofScalarsSum (E := ℝ) c) z‖ ≤
      i ! * Real.exp √(|z| + 1) := by
  have hd := differentiable_complexScalarsSum hc
  have hcd : ContDiff ℂ ∞ (complexScalarsSum c) := hd.contDiff
  have hfun : FormalMultilinearSeries.ofScalarsSum (E := ℝ) c =
      Complex.reCLM ∘ (complexScalarsSum c ∘ Complex.ofRealCLM) := by
    funext z
    simp [complexScalarsSum_ofReal]
  have hR : ContDiff ℝ ∞ (complexScalarsSum c) := hcd.restrict_scalars ℝ
  rw [hfun]
  refine (Complex.reCLM.norm_iteratedFDeriv_comp_left
    (hR.comp Complex.ofRealCLM.contDiff).contDiffAt (mod_cast le_top)).trans ?_
  have hci : ContDiffAt ℂ i (complexScalarsSum c) (z : ℂ) :=
    (hcd.of_le (by exact_mod_cast le_top)).contDiffAt
  refine (mul_le_mul_of_nonneg_right Complex.reCLM_norm.le (norm_nonneg _)).trans ?_
  rw [one_mul, Complex.ofRealCLM.iteratedFDeriv_comp_right hR z (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Complex.ofRealCLM_norm, Finset.prod_const_one, mul_one, Complex.ofRealCLM_apply]
  rw [← ContDiffAt.restrictScalars_iteratedFDeriv (𝕜 := ℝ) hci, Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f := complexScalarsSum c)
    (c := (z : ℂ)) (R := 1) (C := Real.exp √(|z| + 1)) i one_pos hd.diffContOnCl
    (fun w hw => by
      refine (norm_complexScalarsSum_le hc w).trans ((cosh_le_exp_abs _).trans ?_)
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      gcongr
      have h1 : ‖w‖ ≤ ‖(z : ℂ)‖ + ‖w - z‖ := by
        simpa using norm_add_le (z : ℂ) (w - z)
      rw [mem_sphere_iff_norm.1 hw, Complex.norm_real, Real.norm_eq_abs] at h1
      exact h1)
  simpa using h

end Entire

/-! ## Derivatives of `t ↦ G(|t|² x₀²)` -/

section Radial

variable {n : ℕ} {c : ℕ → ℝ}

/-- The derivatives of a continuous linear map. -/
theorem norm_iteratedFDeriv_continuousLinearMap_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (k : ℕ) (t : E) :
    ‖iteratedFDeriv ℝ k L t‖ ≤ ‖L t‖ + ‖L‖ := by
  rcases k with _ | m
  · rw [norm_iteratedFDeriv_zero]; linarith [norm_nonneg L]
  · rw [← norm_iteratedFDeriv_fderiv]
    have hf : fderiv ℝ L = fun _ => L := funext fun x => L.fderiv
    rw [hf]
    rcases m with _ | m
    · rw [norm_iteratedFDeriv_zero]; linarith [norm_nonneg (L t)]
    · rw [iteratedFDeriv_const_of_ne (by omega)]
      simp only [Pi.zero_apply, norm_zero]
      positivity

theorem norm_proj_le_one (j : Fin n) :
    ‖(ContinuousLinearMap.proj j : EuclideanPoint n →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => by
    simpa using norm_le_pi_norm t j

/-- `‖D^k (tⱼ²)‖ ≤ 2^k (‖t‖ + 1)²`. -/
theorem norm_iteratedFDeriv_coord_mul_self_le (j : Fin n) (k : ℕ) (t : EuclideanPoint n) :
    ‖iteratedFDeriv ℝ k (fun t : EuclideanPoint n => t j * t j) t‖ ≤ 2 ^ k * (‖t‖ + 1) ^ 2 := by
  set P : EuclideanPoint n →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hP : ∀ i, ‖iteratedFDeriv ℝ i P t‖ ≤ ‖t‖ + 1 := fun i =>
    (norm_iteratedFDeriv_continuousLinearMap_le P i t).trans (add_le_add
      (by simpa [P] using norm_le_pi_norm t j) (norm_proj_le_one j))
  have h := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞) (f := fun t => P t) (g := fun t => P t)
    P.contDiff P.contDiff t (n := k) (mod_cast le_top)
  refine h.trans ?_
  have hsum : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = 2 ^ k := by
    exact_mod_cast Nat.sum_range_choose k
  calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun t => P t) t‖ *
        ‖iteratedFDeriv ℝ (k - i) (fun t => P t) t‖
      ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (‖t‖ + 1) * (‖t‖ + 1) := by
        gcongr with i
        · exact hP i
        · exact hP (k - i)
    _ = 2 ^ k * (‖t‖ + 1) ^ 2 := by
        rw [← hsum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring

/-- `‖D^k (|t|² x₀²)‖ ≤ n 2^k x₀² (‖t‖ + 1)²`. -/
theorem norm_iteratedFDeriv_sqNorm_mul_le (x₀ : ℝ) (k : ℕ) (t : EuclideanPoint n) :
    ‖iteratedFDeriv ℝ k (fun t : EuclideanPoint n => (∑ i, t i ^ 2) * x₀ ^ 2) t‖ ≤
      n * 2 ^ k * x₀ ^ 2 * (‖t‖ + 1) ^ 2 := by
  have hfun : (fun t : EuclideanPoint n => (∑ i, t i ^ 2) * x₀ ^ 2) =
      x₀ ^ 2 • fun t : EuclideanPoint n => ∑ i, t i * t i := by
    funext t; simp only [Pi.smul_apply, smul_eq_mul, sq]; ring
  have hc : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      ContDiff ℝ k fun t : EuclideanPoint n => t j * t j := fun j _ => by fun_prop
  rw [hfun, iteratedFDeriv_const_smul_apply (ContDiff.contDiffAt (ContDiff.sum hc)),
    iteratedFDeriv_sum hc, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h : ‖(∑ j : Fin n, iteratedFDeriv ℝ k (fun t : EuclideanPoint n => t j * t j)) t‖ ≤
      n * (2 ^ k * (‖t‖ + 1) ^ 2) := by
    rw [Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => norm_iteratedFDeriv_coord_mul_self_le j k t).trans ?_
    simp
  calc x₀ ^ 2 * ‖(∑ j : Fin n, iteratedFDeriv ℝ k (fun t : EuclideanPoint n => t j * t j)) t‖
      ≤ x₀ ^ 2 * (n * (2 ^ k * (‖t‖ + 1) ^ 2)) := by gcongr
    _ = _ := by ring

theorem contDiff_ofScalarsSum (hc : ∀ k, |c k| ≤ (((2 * k).factorial : ℝ))⁻¹) :
    ContDiff ℝ ∞ (FormalMultilinearSeries.ofScalarsSum (E := ℝ) c) := by
  have hcd : ContDiff ℂ ∞ (complexScalarsSum c) := (differentiable_complexScalarsSum hc).contDiff
  have hfun : FormalMultilinearSeries.ofScalarsSum (E := ℝ) c =
      Complex.reCLM ∘ (complexScalarsSum c ∘ Complex.ofRealCLM) := by
    funext z
    simp [complexScalarsSum_ofReal]
  rw [hfun]
  exact Complex.reCLM.contDiff.comp ((hcd.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff)

/-- **The derivatives of `t ↦ G(|t|² x₀²)`**, `G` with `|cₖ| ≤ 1/(2k)!`, by Faà di Bruno:
`‖D^k‖ ≤ k!² e^{√(|t|² x₀² + 1)} (2 (n + 1)(x₀² + 1)(‖t‖ + 1)²)^k`. -/
theorem norm_iteratedFDeriv_ofScalarsSum_sqNorm_le
    (hc : ∀ k, |c k| ≤ (((2 * k).factorial : ℝ))⁻¹) (x₀ : ℝ) (k : ℕ) (t : EuclideanPoint n) :
    ‖iteratedFDeriv ℝ k (fun t : EuclideanPoint n =>
      FormalMultilinearSeries.ofScalarsSum (E := ℝ) c ((∑ i, t i ^ 2) * x₀ ^ 2)) t‖ ≤
      k ! * (k ! * Real.exp √((∑ i, t i ^ 2) * x₀ ^ 2 + 1)) *
        (2 * ((n + 1) * (x₀ ^ 2 + 1) * (‖t‖ + 1) ^ 2)) ^ k := by
  set X := (n + 1) * (x₀ ^ 2 + 1) * (‖t‖ + 1) ^ 2
  have hX : 1 ≤ X := by
    have h1 : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h2 : (1 : ℝ) ≤ x₀ ^ 2 + 1 := by nlinarith [sq_nonneg x₀]
    have h3 : (1 : ℝ) ≤ (‖t‖ + 1) ^ 2 := by nlinarith [norm_nonneg t]
    have h4 : (1 : ℝ) * 1 * 1 ≤ (n + 1) * (x₀ ^ 2 + 1) * (‖t‖ + 1) ^ 2 := by gcongr
    exact (by norm_num : (1 : ℝ) ≤ 1 * 1 * 1).trans h4
  have hq : 0 ≤ (∑ i, t i ^ 2) * x₀ ^ 2 :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have h := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (N := ∞) (n := k)
    (g := FormalMultilinearSeries.ofScalarsSum (E := ℝ) c)
    (f := fun t : EuclideanPoint n => (∑ i, t i ^ 2) * x₀ ^ 2) (contDiff_ofScalarsSum hc)
    (by fun_prop) (mod_cast le_top) t
    (C := k ! * Real.exp √((∑ i, t i ^ 2) * x₀ ^ 2 + 1)) (D := 2 * X)
    (fun i hi => by
      refine (norm_iteratedFDeriv_ofScalarsSum_le hc i _).trans ?_
      rw [abs_of_nonneg hq]
      gcongr)
    (fun i hi1 _ => by
      refine (norm_iteratedFDeriv_sqNorm_mul_le x₀ i t).trans ?_
      have hXi : X ≤ X ^ i := le_self_pow₀ hX (by omega)
      have hle : (n : ℝ) * x₀ ^ 2 * (‖t‖ + 1) ^ 2 ≤ X := by
        have : (n : ℝ) * x₀ ^ 2 ≤ (n + 1) * (x₀ ^ 2 + 1) := by nlinarith [sq_nonneg x₀,
          (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        exact mul_le_mul_of_nonneg_right this (by positivity)
      rw [mul_pow]
      calc (n : ℝ) * 2 ^ i * x₀ ^ 2 * (‖t‖ + 1) ^ 2 = 2 ^ i * (n * x₀ ^ 2 * (‖t‖ + 1) ^ 2) := by
            ring
        _ ≤ 2 ^ i * X ^ i := by gcongr; exact hle.trans hXi)
  exact h

/-- **The integrals of the derivatives of `G(|t|² x₀²) w(t)`** grow at most like
`(x₀² + 1)^k e^{R |x₀|}` for `w` a test function supported in `|t| ≤ R`. -/
theorem exists_integral_norm_iteratedFDeriv_smul_le
    (hc : ∀ k, |c k| ≤ (((2 * k).factorial : ℝ))⁻¹)
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : ContDiff ℝ ∞ w)
    (hws : HasCompactSupport w) {R : ℝ} (hR : ∀ t ∈ tsupport w, √(∑ i, t i ^ 2) ≤ R) (k : ℕ) :
    ∃ K, ∀ x₀ : ℝ, ∫ t, ‖iteratedFDeriv ℝ k (fun t =>
      FormalMultilinearSeries.ofScalarsSum (E := ℝ) c ((∑ i, t i ^ 2) * x₀ ^ 2) • w t) t‖ ≤
        K * (x₀ ^ 2 + 1) ^ k * Real.exp (R * |x₀|) := by
  set Y : ℝ := 2 * ((n + 1) * (|R| + 1) ^ 2)
  set I : ℝ := ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * ∫ t, ‖iteratedFDeriv ℝ (k - j) w t‖
  refine ⟨k ! * k ! * Real.exp 1 * Y ^ k * I, fun x₀ => ?_⟩
  set M : ℝ := k ! * k ! * Real.exp 1 * Y ^ k * (x₀ ^ 2 + 1) ^ k * Real.exp (R * |x₀|)
  have hM : 0 ≤ M := by positivity
  set a : EuclideanPoint n → ℝ := fun t =>
    FormalMultilinearSeries.ofScalarsSum (E := ℝ) c ((∑ i, t i ^ 2) * x₀ ^ 2)
  have ha : ContDiff ℝ ∞ a := (contDiff_ofScalarsSum hc).comp (by fun_prop)
  have hterm : ∀ t, ∀ j ∈ Finset.range (k + 1),
      ‖iteratedFDeriv ℝ j a t‖ * ‖iteratedFDeriv ℝ (k - j) w t‖ ≤
        M * ‖iteratedFDeriv ℝ (k - j) w t‖ := fun t j hj => by
    by_cases h0 : iteratedFDeriv ℝ (k - j) w t = 0
    · rw [h0, norm_zero, mul_zero, mul_zero]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have ht : t ∈ tsupport w := support_iteratedFDeriv_subset (k - j) h0
    have hRt := hR t ht
    have hS : 0 ≤ ∑ i, t i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hnt : ‖t‖ ≤ |R| := by
      refine ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_).trans
        (hRt.trans (le_abs_self R))
      rw [Real.norm_eq_abs]
      exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => t i ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    have hsq : √((∑ i, t i ^ 2) * x₀ ^ 2 + 1) ≤ R * |x₀| + 1 := by
      have h1 : √((∑ i, t i ^ 2) * x₀ ^ 2) = √(∑ i, t i ^ 2) * |x₀| := by
        rw [Real.sqrt_mul hS, Real.sqrt_sq_eq_abs]
      have h2 : √((∑ i, t i ^ 2) * x₀ ^ 2 + 1) ≤ √((∑ i, t i ^ 2) * x₀ ^ 2) + 1 := by
        rw [Real.sqrt_le_left]
        · nlinarith [Real.sq_sqrt (mul_nonneg hS (sq_nonneg x₀)),
            Real.sqrt_nonneg ((∑ i, t i ^ 2) * x₀ ^ 2)]
        · positivity
      rw [h1] at h2
      refine h2.trans ?_
      gcongr
    have hX : 2 * ((n + 1) * (x₀ ^ 2 + 1) * (‖t‖ + 1) ^ 2) ≤ Y * (x₀ ^ 2 + 1) := by
      have h4 : (‖t‖ + 1) ^ 2 ≤ (|R| + 1) ^ 2 := by gcongr
      have h5 : 0 ≤ (n + 1 : ℝ) * (x₀ ^ 2 + 1) := by positivity
      calc 2 * ((n + 1) * (x₀ ^ 2 + 1) * (‖t‖ + 1) ^ 2)
          = 2 * ((n + 1) * (x₀ ^ 2 + 1)) * (‖t‖ + 1) ^ 2 := by ring
        _ ≤ 2 * ((n + 1) * (x₀ ^ 2 + 1)) * (|R| + 1) ^ 2 := by gcongr
        _ = Y * (x₀ ^ 2 + 1) := by simp only [Y]; ring
    have hX1 : 1 ≤ 2 * ((n + 1) * (x₀ ^ 2 + 1) * (‖t‖ + 1) ^ 2) := by
      have h1 : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have h2 : (1 : ℝ) ≤ x₀ ^ 2 + 1 := by nlinarith [sq_nonneg x₀]
      have h3 : (1 : ℝ) ≤ (‖t‖ + 1) ^ 2 := by nlinarith [norm_nonneg t]
      have : (1 : ℝ) ≤ (n + 1) * (x₀ ^ 2 + 1) * (‖t‖ + 1) ^ 2 := by
        calc (1 : ℝ) = 1 * 1 * 1 := by ring
          _ ≤ _ := by gcongr
      linarith
    refine (norm_iteratedFDeriv_ofScalarsSum_sqNorm_le hc x₀ j t).trans ?_
    have hf : (j ! : ℝ) ≤ k ! := by exact_mod_cast Nat.factorial_le hjk
    have he : Real.exp √((∑ i, t i ^ 2) * x₀ ^ 2 + 1) ≤ Real.exp 1 * Real.exp (R * |x₀|) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have hp : (2 * ((n + 1) * (x₀ ^ 2 + 1) * (‖t‖ + 1) ^ 2)) ^ j ≤ Y ^ k * (x₀ ^ 2 + 1) ^ k := by
      rw [← mul_pow]
      exact (pow_le_pow_right₀ hX1 hjk).trans (pow_le_pow_left₀ (by positivity) hX k)
    calc (j ! : ℝ) * (j ! * Real.exp √((∑ i, t i ^ 2) * x₀ ^ 2 + 1)) *
          (2 * ((n + 1) * (x₀ ^ 2 + 1) * (‖t‖ + 1) ^ 2)) ^ j
        ≤ k ! * (k ! * (Real.exp 1 * Real.exp (R * |x₀|))) * (Y ^ k * (x₀ ^ 2 + 1) ^ k) := by
          gcongr
      _ = M := by simp only [M]; ring
  have hint : ∀ j, Integrable fun t => ‖iteratedFDeriv ℝ j w t‖ := fun j =>
    (hw.continuous_iteratedFDeriv (mod_cast le_top)).norm.integrable_of_hasCompactSupport
      (hws.iteratedFDeriv j).norm
  have hpt : ∀ t, ‖iteratedFDeriv ℝ k (fun t => a t • w t) t‖ ≤
      M * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * ‖iteratedFDeriv ℝ (k - j) w t‖ := by
    intro t
    refine (norm_iteratedFDeriv_smul_le ha hw t (mod_cast le_top)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have := hterm t j hj
    calc (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j a t‖ * ‖iteratedFDeriv ℝ (k - j) w t‖
        = (k.choose j : ℝ) * (‖iteratedFDeriv ℝ j a t‖ * ‖iteratedFDeriv ℝ (k - j) w t‖) := by
          ring
      _ ≤ (k.choose j : ℝ) * (M * ‖iteratedFDeriv ℝ (k - j) w t‖) := by gcongr
      _ = _ := by ring
  have hsumint : Integrable fun t =>
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * ‖iteratedFDeriv ℝ (k - j) w t‖ :=
    integrable_finsetSum _ fun j _ => (hint (k - j)).const_mul _
  refine (integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _)
    (hsumint.const_mul M) (Eventually.of_forall hpt)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_finsetSum _ fun j _ => (hint (k - j)).const_mul _]
  simp only [integral_const_mul, M, I]
  ring

end Radial

/-! ## The slices `x₀ = const` -/

section Slice

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝕄" => cliffordMulCoord n
local notation "𝔢 " k:max => ι (euclideanQuadraticForm n) (standardBasisVector k)

/-- `D K(t, x) = −∑ᵢ tᵢ K(t, S₁ ⋯ Sᵢ₋₁ x)`. -/
theorem smoothDirac_cliffordExpBoundary_eq (t x : EuclideanPoint n) :
    smoothDirac (cliffordExpBoundary t) x =
      -∑ i, t i • cliffordExpBoundary t (coordReflect (Finset.univ.filter (· < i)) x) := by
  unfold smoothDirac
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cliffordExpBoundary, smoothPartial_cliffordExpProduct_of_mem t (List.pairwise_lt_finRange n)
    (List.mem_finRange i), smul_eq_mul, mul_smul_comm, ← mul_assoc, gen_mul_gen_self,
    neg_one_mul, smul_neg]

/-- **`Fφ` on the slice `x₀ = const`** through the transform `F` on `ℝⁿ`:
`Fφ(x₀, x) = F(C(|t|² x₀²) φ)(x) + x₀ ∑ᵢ F(S(|t|² x₀²) tᵢ φ)(S₁ ⋯ Sᵢ₋₁ x)`. -/
theorem cliffordFourier_eq_boundaryFourier_series
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) (x₀ : ℝ) (x : EuclideanPoint n) :
    𝔈 (cliffordFourier u (x₀, x)) =
      boundaryFourier (fun t => coshSqrtSeries ((∑ i, t i ^ 2) * x₀ ^ 2) • u t) x +
        x₀ • ∑ i, boundaryFourier (fun t => sinhSqrtSeries ((∑ i, t i ^ 2) * x₀ ^ 2) • (t i • u t))
          (coordReflect (Finset.univ.filter (· < i)) x) := by
  have hC : Continuous fun t : EuclideanPoint n => coshSqrtSeries ((∑ i, t i ^ 2) * x₀ ^ 2) :=
    contDiff_coshSqrtSeries.continuous.comp (by fun_prop)
  have hS : Continuous fun t : EuclideanPoint n => sinhSqrtSeries ((∑ i, t i ^ 2) * x₀ ^ 2) :=
    contDiff_sinhSqrtSeries.continuous.comp (by fun_prop)
  have hi0 : Integrable fun t => coshSqrtSeries ((∑ i, t i ^ 2) * x₀ ^ 2) • u t :=
    (hC.smul hu).integrable_of_hasCompactSupport (huc.smul_left)
  have hi : ∀ i : Fin n, Integrable fun t =>
      sinhSqrtSeries ((∑ i, t i ^ 2) * x₀ ^ 2) • (t i • u t) := fun i =>
    (hS.smul ((continuous_apply i).smul hu)).integrable_of_hasCompactSupport
      (huc.smul_left.smul_left)
  rw [cliffordFourier, LinearEquiv.apply_symm_apply]
  have hpt : ∀ t, 𝕄 (𝔈 (cliffordExp t (x₀, x))) (u t) =
      𝕄 (𝔈 (cliffordExpBoundary t x)) (coshSqrtSeries ((∑ i, t i ^ 2) * x₀ ^ 2) • u t) +
        x₀ • ∑ i, 𝕄 (𝔈 (cliffordExpBoundary t (coordReflect (Finset.univ.filter (· < i)) x)))
          (sinhSqrtSeries ((∑ i, t i ^ 2) * x₀ ^ 2) • (t i • u t)) := fun t => by
    have hE : cliffordExp t (x₀, x) = coshSqrtSeries ((∑ i, t i ^ 2) * x₀ ^ 2) •
        cliffordExpBoundary t x + ∑ i, (x₀ * sinhSqrtSeries ((∑ i, t i ^ 2) * x₀ ^ 2) * t i) •
          cliffordExpBoundary t (coordReflect (Finset.univ.filter (· < i)) x) := by
      rw [cliffordExp_eq_series, smoothDirac_cliffordExpBoundary_eq, smul_neg, sub_neg_eq_add,
        Finset.smul_sum]
      simp only [smul_smul]
    rw [hE, map_add, map_sum, map_add, add_apply, map_smul, map_smul,
      smul_apply, ← map_smul, map_sum, sum_apply, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_apply, map_smul, map_smul, smul_smul, smul_smul]
  simp_rw [hpt]
  have hsum : Integrable fun t => x₀ • ∑ i, 𝕄 (𝔈 (cliffordExpBoundary t
      (coordReflect (Finset.univ.filter (· < i)) x)))
        (sinhSqrtSeries ((∑ i, t i ^ 2) * x₀ ^ 2) • (t i • u t)) :=
    (integrable_finsetSum _ fun i _ => integrable_boundaryFourier_integrand (hi i) _).smul x₀
  rw [integral_add (integrable_boundaryFourier_integrand hi0 x) hsum, integral_smul,
    integral_finsetSum _ fun i _ => integrable_boundaryFourier_integrand (hi i) _]
  rfl

/-! ## The decay of `F` on `ℝⁿ` with constants -/

/-- A bound for the multiplications by all `eᵢ` in coordinates. -/
def unitMulBound (n : ℕ) : ℝ :=
  ∑ i : Fin n, ‖cliffordMulCoord n (euclideanCliffordCoordinateEquiv n
    (ι (euclideanQuadraticForm n) (standardBasisVector i)))‖

theorem norm_unitMul_le (i : Fin n) : ‖𝕄 (𝔈 (𝔢 i))‖ ≤ unitMulBound n :=
  Finset.single_le_sum (f := fun i : Fin n => ‖𝕄 (𝔈 (𝔢 i))‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)

theorem unitMulBound_nonneg : 0 ≤ unitMulBound n :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_standardBasisVector_le (i : Fin n) : ‖standardBasisVector i‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    simp only [standardBasisVector, Pi.single_apply]; split_ifs <;> simp

/-- **`|x^β| ‖Fφ(x)‖ ≤ A^{|β|} B ∫ ‖D^{|β|} φ‖`** for `φ` a test function, the multi-index `β`
given as a list of coordinates: [BDS82, 30.9 on `x₀ = 0`] with the constant made explicit. -/
theorem prod_abs_mul_norm_boundaryFourier_le_integral (L : List (Fin n)) :
    ∀ {u : EuclideanPoint n → EuclideanCliffordCoordinates n}, ContDiff ℝ ∞ u →
      HasCompactSupport u → ∀ x, (L.map fun j => |x j|).prod * ‖boundaryFourier u x‖ ≤
        unitMulBound n ^ L.length * (‖𝕄‖ * (‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n)) *
          ∫ t, ‖iteratedFDeriv ℝ L.length u t‖ := by
  induction L with
  | nil =>
    intro u hu hs x
    simpa [norm_iteratedFDeriv_zero] using
      norm_boundaryFourier_le (hu.continuous.integrable_of_hasCompactSupport hs) x
  | cons i L ih =>
    intro u hu hs x
    set u' := fun t => fderiv ℝ u t (standardBasisVector i)
    have hu' : ContDiff ℝ ∞ u' := (hu.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    have hs' : HasCompactSupport u' := hs.fderiv_apply (𝕜 := ℝ) _
    have hd : ∀ t, HasLineDerivAt ℝ u (u' t) t (standardBasisVector i) := fun t =>
      ((hu.differentiable (by simp)) t).hasFDerivAt.hasLineDerivAt _
    have h1 := abs_mul_norm_boundaryFourier_le i
      (hu.continuous.integrable_of_hasCompactSupport hs)
      (hu'.continuous.integrable_of_hasCompactSupport hs') hd x
    set y := coordReflect (Finset.univ.filter (· < i)) x
    have h2 := ih hu' hs' y
    have hprod : (L.map fun j => |x j|).prod = (L.map fun j => |y j|).prod := by
      congr 1; exact List.map_congr_left fun j _ => (abs_coordReflect_apply _ x j).symm
    have hP : 0 ≤ (L.map fun j => |y j|).prod :=
      List.prod_nonneg fun a ha => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha; exact abs_nonneg _
    have hint : ∫ t, ‖iteratedFDeriv ℝ L.length u' t‖ ≤
        ∫ t, ‖iteratedFDeriv ℝ (L.length + 1) u t‖ := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _) ?_
        (Eventually.of_forall fun t => ?_)
      · exact (hu.continuous_iteratedFDeriv (mod_cast le_top)).norm.integrable_of_hasCompactSupport
          (hs.iteratedFDeriv _).norm
      · have h := norm_iteratedFDeriv_clm_apply_const (c := standardBasisVector i)
          (f := fderiv ℝ u) (x := t) (N := ∞) (n := L.length)
          (hu.fderiv_right (m := ∞) le_rfl).contDiffAt (mod_cast le_top)
        rw [norm_iteratedFDeriv_fderiv] at h
        refine h.trans ?_
        calc ‖standardBasisVector i‖ * ‖iteratedFDeriv ℝ (L.length + 1) u t‖
            ≤ 1 * ‖iteratedFDeriv ℝ (L.length + 1) u t‖ := by
              gcongr; exact norm_standardBasisVector_le i
          _ = _ := one_mul _
    set B := ‖𝕄‖ * (‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n)
    have hB : 0 ≤ B := by
      have := cliffordExpFactorBound_nonneg (n := n)
      positivity
    have hA := unitMulBound_nonneg (n := n)
    rw [List.map_cons, List.prod_cons, List.length_cons]
    calc |x i| * (L.map fun j => |x j|).prod * ‖boundaryFourier u x‖
        = (L.map fun j => |y j|).prod * (|x i| * ‖boundaryFourier u x‖) := by rw [hprod]; ring
      _ ≤ (L.map fun j => |y j|).prod * (‖𝕄 (𝔈 (𝔢 i))‖ * ‖boundaryFourier u' y‖) :=
          mul_le_mul_of_nonneg_left h1 hP
      _ = ‖𝕄 (𝔈 (𝔢 i))‖ * ((L.map fun j => |y j|).prod * ‖boundaryFourier u' y‖) := by ring
      _ ≤ unitMulBound n * (unitMulBound n ^ L.length * B *
            ∫ t, ‖iteratedFDeriv ℝ (L.length + 1) u t‖) :=
          mul_le_mul (norm_unitMul_le i)
            (h2.trans (mul_le_mul_of_nonneg_left hint (by positivity)))
            (mul_nonneg hP (norm_nonneg _)) hA
      _ = _ := by ring

/-! ## The estimate [BDS82, 30.9] -/

/-- `(1 + y)^N ≤ C e^{ε y}` for `y ≥ 0`. -/
theorem exists_one_add_pow_le_exp {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ C, ∀ y : ℝ, 0 ≤ y → (1 + y) ^ N ≤ C * Real.exp (ε * y) := by
  refine ⟨N ! / ε ^ N * Real.exp ε, fun y hy => ?_⟩
  have h := Real.pow_div_factorial_le_exp (x := ε * (1 + y)) (by positivity) N
  rw [mul_pow, div_le_iff₀ (by positivity)] at h
  have hεN : 0 < ε ^ N := by positivity
  rw [mul_add, mul_one, Real.exp_add] at h
  calc (1 + y) ^ N = ε ^ N * (1 + y) ^ N / ε ^ N := by field_simp
    _ ≤ Real.exp ε * Real.exp (ε * y) * N ! / ε ^ N := by gcongr
    _ = _ := by ring

/-- **The estimate [BDS82, 30.9, pp. 248–249]**: for `φ` a test function with support in
`|t| ≤ R`, every multi-index `β` (a list of coordinates) and `ε > 0`, there is `C` with
`|x^β| ‖Fφ(x)‖ ≤ C e^{(R + ε)|x₀|}` on all of `ℝ^{n+1}`. -/
theorem exists_prod_abs_mul_norm_cliffordFourier_le (L : List (Fin n))
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) {R : ℝ} (hR : ∀ t, u t ≠ 0 → √(∑ i, t i ^ 2) ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∀ p : ℝ × EuclideanPoint n,
      (L.map fun j => |p.2 j|).prod * ‖𝔈 (cliffordFourier u p)‖ ≤
        C * Real.exp ((R + ε) * |p.1|) := by
  set k := L.length
  have hRs : ∀ t ∈ tsupport u, √(∑ i, t i ^ 2) ≤ R := by
    have hcl : IsClosed {t : EuclideanPoint n | √(∑ i, t i ^ 2) ≤ R} :=
      isClosed_le (by fun_prop) continuous_const
    exact fun t ht => closure_minimal (fun t ht => hR t ht) hcl ht
  have hci : ∀ k, |(((2 * k).factorial : ℝ))⁻¹| ≤ (((2 * k).factorial : ℝ))⁻¹ := fun k =>
    (abs_of_nonneg (by positivity)).le
  have hsi : ∀ k, |(((2 * k + 1).factorial : ℝ))⁻¹| ≤ (((2 * k).factorial : ℝ))⁻¹ := fun k => by
    rw [abs_of_nonneg (by positivity)]
    gcongr
    omega
  obtain ⟨K₀, hK₀⟩ := exists_integral_norm_iteratedFDeriv_smul_le
    (c := fun k => (((2 * k).factorial : ℝ))⁻¹) hci hu huc hRs k
  have hw : ∀ i : Fin n, ContDiff ℝ ∞ fun t : EuclideanPoint n => t i • u t := fun i => by
    have h := (contDiff_apply ℝ (fun _ => ℝ) i).smul hu
    exact h
  have hws : ∀ i : Fin n, HasCompactSupport fun t : EuclideanPoint n => t i • u t := fun i => by
    have h := huc.smul_left (f := fun t : EuclideanPoint n => t i)
    exact h
  have hwR : ∀ i : Fin n, ∀ t ∈ tsupport (fun t : EuclideanPoint n => t i • u t),
      √(∑ i, t i ^ 2) ≤ R := fun i t ht => by
    have h := tsupport_smul_subset_right (fun t : EuclideanPoint n => t i) u
    exact hRs t (h ht)
  choose K hK using fun i => exists_integral_norm_iteratedFDeriv_smul_le
    (c := fun k => (((2 * k + 1).factorial : ℝ))⁻¹) hsi (hw i) (hws i) (hwR i) k
  set A := unitMulBound n ^ k * (‖𝕄‖ * (‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n))
  have hA : 0 ≤ A := by
    have := cliffordExpFactorBound_nonneg (n := n)
    have := unitMulBound_nonneg (n := n)
    positivity
  set K' := |K₀| + ∑ i, |K i|
  obtain ⟨C₁, hC₁⟩ := exists_one_add_pow_le_exp hε (2 * k + 1)
  refine ⟨A * K' * C₁, fun p => ?_⟩
  obtain ⟨x₀, x⟩ := p
  dsimp only
  have hy := abs_nonneg x₀
  set P : EuclideanPoint n → ℝ := fun z => (L.map fun j => |z j|).prod
  have hPn : ∀ z, 0 ≤ P z := fun z => List.prod_nonneg fun a ha => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha; exact abs_nonneg _
  have hPr : ∀ s, P (coordReflect s x) = P x := fun s => by
    simp only [P]
    congr 1; exact List.map_congr_left fun j _ => abs_coordReflect_apply _ x j
  set E := (x₀ ^ 2 + 1) ^ k * Real.exp (R * |x₀|)
  have hE : 0 ≤ E := by positivity
  have h0 : P x * ‖boundaryFourier (fun t => coshSqrtSeries ((∑ i, t i ^ 2) * x₀ ^ 2) • u t) x‖ ≤
      A * (|K₀| * E) := by
    refine (prod_abs_mul_norm_boundaryFourier_le_integral L
      ((contDiff_coshSqrtSeries.comp (by fun_prop)).smul hu) huc.smul_left x).trans ?_
    refine mul_le_mul_of_nonneg_left ((hK₀ x₀).trans ?_) hA
    simp only [E, ← mul_assoc]
    gcongr
    exact le_abs_self _
  have hi : ∀ i : Fin n, P x * ‖boundaryFourier (fun t =>
      sinhSqrtSeries ((∑ i, t i ^ 2) * x₀ ^ 2) • (t i • u t))
        (coordReflect (Finset.univ.filter (· < i)) x)‖ ≤ A * (|K i| * E) := fun i => by
    rw [← hPr (Finset.univ.filter (· < i))]
    refine (prod_abs_mul_norm_boundaryFourier_le_integral L
      ((contDiff_sinhSqrtSeries.comp (by fun_prop)).smul (hw i)) (hws i).smul_left _).trans ?_
    refine mul_le_mul_of_nonneg_left ((hK i x₀).trans ?_) hA
    simp only [E, ← mul_assoc]
    gcongr
    exact le_abs_self _
  rw [cliffordFourier_eq_boundaryFourier_series hu.continuous huc]
  have hsplit : P x * ‖boundaryFourier (fun t => coshSqrtSeries ((∑ i, t i ^ 2) * x₀ ^ 2) • u t) x +
      x₀ • ∑ i, boundaryFourier (fun t => sinhSqrtSeries ((∑ i, t i ^ 2) * x₀ ^ 2) • (t i • u t))
        (coordReflect (Finset.univ.filter (· < i)) x)‖ ≤
      A * (|K₀| * E) + |x₀| * ∑ i, A * (|K i| * E) := by
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (hPn x)).trans ?_
    rw [mul_add, norm_smul, Real.norm_eq_abs, mul_left_comm]
    refine add_le_add h0 (mul_le_mul_of_nonneg_left ?_ hy)
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hPn x)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hi i
  refine hsplit.trans ?_
  have hpoly : (x₀ ^ 2 + 1) ^ k * (1 + |x₀|) ≤ (1 + |x₀|) ^ (2 * k + 1) := by
    have h1 : x₀ ^ 2 + 1 ≤ (1 + |x₀|) ^ 2 := by nlinarith [sq_abs x₀, abs_nonneg x₀]
    calc (x₀ ^ 2 + 1) ^ k * (1 + |x₀|) ≤ ((1 + |x₀|) ^ 2) ^ k * (1 + |x₀|) := by gcongr
      _ = _ := by rw [← pow_mul, pow_succ]
  have hexp : Real.exp ((R + ε) * |x₀|) = Real.exp (R * |x₀|) * Real.exp (ε * |x₀|) := by
    rw [← Real.exp_add]; ring_nf
  have hsK : 0 ≤ ∑ i, |K i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hK' : |K₀| + |x₀| * ∑ i, |K i| ≤ K' * (1 + |x₀|) := by
    simp only [K']
    nlinarith [abs_nonneg K₀]
  have hK'0 : 0 ≤ K' := by positivity
  calc A * (|K₀| * E) + |x₀| * ∑ i, A * (|K i| * E)
      = A * (|K₀| + |x₀| * ∑ i, |K i|) * E := by
        rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ ≤ A * (K' * (1 + |x₀|)) * E := by gcongr
    _ = A * K' * ((x₀ ^ 2 + 1) ^ k * (1 + |x₀|)) * Real.exp (R * |x₀|) := by
        simp only [E]; ring
    _ ≤ A * K' * (C₁ * Real.exp (ε * |x₀|)) * Real.exp (R * |x₀|) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpoly.trans (hC₁ _ hy))
          (mul_nonneg hA hK'0)) (Real.exp_pos _).le
    _ = A * K' * C₁ * Real.exp ((R + ε) * |x₀|) := by rw [hexp]; ring

/-- The estimate of [BDS82, 30.9] with the weights `|x^{β'}| ∏_{j ∈ β} (|xⱼ| + 1)`. -/
theorem exists_prod_abs_mul_prod_abs_add_one_mul_norm_cliffordFourier_le (L L' : List (Fin n))
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) {R : ℝ} (hR : ∀ t, u t ≠ 0 → √(∑ i, t i ^ 2) ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∀ p : ℝ × EuclideanPoint n,
      (L'.map fun j => |p.2 j|).prod * (L.map fun j => |p.2 j| + 1).prod *
        ‖𝔈 (cliffordFourier u p)‖ ≤ C * Real.exp ((R + ε) * |p.1|) := by
  induction L generalizing L' with
  | nil =>
    obtain ⟨C, hC⟩ := exists_prod_abs_mul_norm_cliffordFourier_le L' hu huc hR hε
    exact ⟨C, fun p => by simpa using hC p⟩
  | cons i L ih =>
    obtain ⟨C₁, h₁⟩ := ih (i :: L')
    obtain ⟨C₂, h₂⟩ := ih L'
    refine ⟨C₁ + C₂, fun p => ?_⟩
    have e₁ := h₁ p
    have e₂ := h₂ p
    simp only [List.map_cons, List.prod_cons] at e₁ ⊢
    calc (L'.map fun j => |p.2 j|).prod * ((|p.2 i| + 1) * (L.map fun j => |p.2 j| + 1).prod) *
          ‖𝔈 (cliffordFourier u p)‖
        = |p.2 i| * (L'.map fun j => |p.2 j|).prod * (L.map fun j => |p.2 j| + 1).prod *
            ‖𝔈 (cliffordFourier u p)‖ + (L'.map fun j => |p.2 j|).prod *
              (L.map fun j => |p.2 j| + 1).prod * ‖𝔈 (cliffordFourier u p)‖ := by ring
      _ ≤ C₁ * Real.exp ((R + ε) * |p.1|) + C₂ * Real.exp ((R + ε) * |p.1|) := add_le_add e₁ e₂
      _ = _ := by ring

theorem list_prod_le_prod_of_le {L : List (Fin n)} {a b : Fin n → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hab : ∀ j, a j ≤ b j) : (L.map a).prod ≤ (L.map b).prod := by
  induction L with
  | nil => simp
  | cons j L ih =>
    simp only [List.map_cons, List.prod_cons]
    have h0 : 0 ≤ (L.map a).prod := List.prod_nonneg fun x hx => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 hx; exact ha k
    exact mul_le_mul (hab j) ih h0 ((ha j).trans (hab j))

/-- **The estimate [BDS82, 30.10, p. 249]**, `n ≥ 1`: for `φ` a test function with support in
`|t| ≤ R`, every multi-index `β` (a list of coordinates), every list of directions `v₁, …, vₖ` in
`ℝ^{n+1}` (for `∂^α`, `α ∈ ℕ^{n+1}`, the coordinate directions), every coordinate `s` of the
Clifford number and `ε > 0`, there is `C` with `|x^β ∂_{v₁} ⋯ ∂_{vₖ} (Fφ)_s(x)| ≤ C e^{(R+ε)|x₀|}`;
by the interior estimates for the harmonic coordinates of `Fφ`, the source's "Cauchy's
Representation Theorem", on balls of radius `1`. -/
theorem exists_prod_abs_mul_abs_iteratedDirDeriv_cliffordFourier_le (hn : 1 ≤ n)
    (L : List (Fin n)) (vs : List (EuclideanSpace ℝ (Fin (n + 1)))) (s : Finset (Fin n))
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : ContDiff ℝ ∞ u)
    (huc : HasCompactSupport u) {R : ℝ} (hR : ∀ t, u t ≠ 0 → √(∑ i, t i ^ 2) ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
      (L.map fun j => |y j.succ|).prod * |iteratedDirDeriv vs
        (fun y => (ckCoordinates (cliffordFourier u) ∘ ckSpaceEquiv n) y s) y| ≤
          C * Real.exp ((R + ε) * |y 0|) := by
  obtain ⟨C, hC⟩ := exists_prod_abs_mul_prod_abs_add_one_mul_norm_cliffordFourier_le L [] hu
    huc hR hε
  set K : ℝ := (((n + 1 : ℕ) : ℝ) * vs.length / 1) ^ vs.length * (vs.map fun v => ‖v‖).prod
  have hK : 0 ≤ K := by
    refine mul_nonneg (by positivity) (List.prod_nonneg fun a ha => ?_)
    obtain ⟨v, _, rfl⟩ := List.mem_map.1 ha; exact norm_nonneg _
  refine ⟨K * (|C| * Real.exp |R + ε|), fun y => ?_⟩
  set g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun y => (ckCoordinates (cliffordFourier u) ∘ ckSpaceEquiv n) y s
  have hg : HarmonicOnNhd g univ := by
    have h := (harmonicOnNhd_ckCoordinates_comp isOpen_univ
      (smoothCKMonogenicOnNhd_cliffordFourier hu.continuous huc)).comp_CLM
      (ContinuousLinearMap.proj s : (Finset (Fin n) → ℝ) →L[ℝ] ℝ)
    exact h
  set c := (L.map fun j => |y j.succ|).prod
  have hc : 0 ≤ c := List.prod_nonneg fun a ha => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha; exact abs_nonneg _
  set B := |C| * Real.exp |R + ε| * Real.exp ((R + ε) * |y 0|)
  have hB : ∀ z ∈ Metric.closedBall y 1, c * |g z| ≤ B := fun z hz => by
    have hd : ∀ k, |y k - z k| ≤ 1 := fun k => by
      have h1 := PiLp.norm_apply_le (y - z) k
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hz
      simpa [Real.norm_eq_abs] using h1.trans hz
    have hcz : c ≤ (L.map fun j => |(ckSpaceEquiv n z).2 j| + 1).prod :=
      list_prod_le_prod_of_le (fun _ => abs_nonneg _) fun j => by
        have := hd j.succ
        simp only [ckSpaceEquiv_apply]
        have := abs_sub_abs_le_abs_sub (y j.succ) (z j.succ)
        linarith
    have hgz : |g z| ≤ ‖𝔈 (cliffordFourier u (ckSpaceEquiv n z))‖ := by
      simpa [g, ckCoordinates, Real.norm_eq_abs] using
        norm_le_pi_norm (𝔈 (cliffordFourier u (ckSpaceEquiv n z))) s
    have hz0 : (R + ε) * |(ckSpaceEquiv n z).1| ≤ |R + ε| + (R + ε) * |y 0| := by
      simp only [ckSpaceEquiv_apply]
      have h1 : |(R + ε) * (|z 0| - |y 0|)| ≤ |R + ε| := by
        rw [abs_mul]
        have : |(|z 0| - |y 0|)| ≤ 1 := (abs_abs_sub_abs_le_abs_sub _ _).trans
          (by rw [abs_sub_comm]; exact hd 0)
        nlinarith [abs_nonneg (R + ε)]
      have := le_abs_self ((R + ε) * (|z 0| - |y 0|))
      nlinarith
    have hCz := hC (ckSpaceEquiv n z)
    simp only [List.map_nil, List.prod_nil, one_mul] at hCz
    calc c * |g z| ≤ (L.map fun j => |(ckSpaceEquiv n z).2 j| + 1).prod *
          ‖𝔈 (cliffordFourier u (ckSpaceEquiv n z))‖ :=
          mul_le_mul hcz hgz (abs_nonneg _) (hc.trans hcz)
      _ ≤ C * Real.exp ((R + ε) * |(ckSpaceEquiv n z).1|) := hCz
      _ ≤ |C| * Real.exp (|R + ε| + (R + ε) * |y 0|) := by
          gcongr
          exact le_abs_self C
      _ = B := by rw [Real.exp_add]; ring
  rcases hc.lt_or_eq with hcpos | hc0
  · have h := abs_iteratedDirDeriv_le (by omega) hg vs (x := y) (R := 1) (M := B / c) one_pos
      (subset_univ _) fun z hz => by
        rw [le_div_iff₀ hcpos, mul_comm]; exact hB z hz
    calc c * |iteratedDirDeriv vs g y| ≤ c * (K * (B / c)) := by
          gcongr
      _ = K * B := by field_simp
      _ = _ := by simp only [B]; ring
  · rw [← hc0, zero_mul]
    positivity

/-- **The printed order of the quantifiers in 30.10 fails** [BDS82, 30.10, p. 249]: a constant
`C_{β,α,ε}` chosen before "for all `φ`", even for the test functions with support in `|t| ≤ R`,
`R > 0`: for `β = α = 0`, `φ_c = c b · 1` with `b ≥ 0` a bump about `0` gives
`(Fφ_c)(0) = c (∫ b) · 1`, unbounded in `c`, since `φ ↦ Fφ` is linear. -/
theorem not_forall_exists_forall_abs_iteratedDirDeriv_cliffordFourier_le {R : ℝ} (hR : 0 < R) :
    ¬ ∀ (L : List (Fin n)) (vs : List (EuclideanSpace ℝ (Fin (n + 1)))) (s : Finset (Fin n))
      (ε : ℝ), 0 < ε → ∃ C, ∀ u : EuclideanPoint n → EuclideanCliffordCoordinates n,
        ContDiff ℝ ∞ u → HasCompactSupport u → (∀ t, u t ≠ 0 → √(∑ i, t i ^ 2) ≤ R) →
        ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
          (L.map fun j => |y j.succ|).prod * |iteratedDirDeriv vs
            (fun y => (ckCoordinates (cliffordFourier u) ∘ ckSpaceEquiv n) y s) y| ≤
              C * Real.exp ((R + ε) * |y 0|) := by
  intro h
  have h1 : 𝔈 (1 : EuclideanCliffordAlgebra n) ≠ 0 := fun h1 =>
    euclideanClifford_one_ne_zero (n := n) ((𝔈).map_eq_zero_iff.1 h1)
  obtain ⟨s, hs⟩ := Function.ne_iff.1 h1
  obtain ⟨C, hC⟩ := h [] [] s 1 one_pos
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  let b : ContDiffBump (0 : EuclideanPoint n) :=
    ⟨R / (2 * (n + 1)), R / (n + 1), by positivity,
      div_lt_div_of_pos_left hR hn1 (by linarith)⟩
  have hb : 0 < ∫ t, b t := b.integral_pos
  obtain ⟨K, hK⟩ : ∃ K, K = (∫ t, b t) * |𝔈 (1 : EuclideanCliffordAlgebra n) s| := ⟨_, rfl⟩
  have hKpos : 0 < K := by rw [hK]; exact mul_pos hb (abs_pos.2 hs)
  obtain ⟨c, hc⟩ : ∃ c, c = (|C| + 1) / K := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : EuclideanPoint n → EuclideanCliffordCoordinates n,
      u = fun t => (c * b t) • 𝔈 (1 : EuclideanCliffordAlgebra n) := ⟨_, rfl⟩
  have hus : ContDiff ℝ ∞ u := by
    rw [hu]; exact (contDiff_const.mul b.contDiff).smul contDiff_const
  have huc : HasCompactSupport u := by
    refine b.hasCompactSupport.mono fun t ht hb0 => ht ?_
    rw [hu]
    change (c * b t) • _ = _
    rw [hb0, mul_zero, zero_smul]
  have huR : ∀ t, u t ≠ 0 → √(∑ i, t i ^ 2) ≤ R := fun t ht => by
    have hbt : b t ≠ 0 := fun h0 => ht (by simp [hu, h0])
    have hmem : t ∈ Metric.ball (0 : EuclideanPoint n) (R / (n + 1)) := by
      rw [← b.support_eq]; exact hbt
    rw [Metric.mem_ball, dist_zero_right] at hmem
    have hsq : ∑ i, t i ^ 2 ≤ R ^ 2 := by
      calc ∑ i, t i ^ 2 ≤ ∑ _i : Fin n, (R / (n + 1)) ^ 2 :=
            Finset.sum_le_sum fun i _ => by
              have := (norm_le_pi_norm t i).trans hmem.le
              rw [Real.norm_eq_abs] at this
              exact sq_le_sq' (by linarith [neg_abs_le (t i)]) (le_trans (le_abs_self _) this)
        _ = n * (R / (n + 1)) ^ 2 := by simp
        _ ≤ R ^ 2 := by
            rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith [sq_nonneg R, sq_nonneg (n : ℝ)]
    calc √(∑ i, t i ^ 2) ≤ √(R ^ 2) := Real.sqrt_le_sqrt hsq
      _ = R := Real.sqrt_sq hR.le
  have h0 := hC u hus huc huR 0
  have hF : cliffordFourier u (0, 0) = (c * ∫ t, b t) • (1 : EuclideanCliffordAlgebra n) := by
    rw [cliffordFourier]
    have : ∀ t : EuclideanPoint n, 𝕄 (𝔈 (cliffordExp t (0, 0))) (u t) =
        (c * b t) • 𝔈 (1 : EuclideanCliffordAlgebra n) := fun t => by
      rw [cliffordExp_zero_fst, hu]
      simp only [map_smul]
      rw [show cliffordExpBoundary t 0 = 1 by
        simp [cliffordExpBoundary, cliffordExpProduct, cliffordExpFactor], cliffordMulCoord_apply,
        one_mul]
    simp only [this, integral_smul_const, integral_const_mul, map_smul,
      LinearEquiv.symm_apply_apply]
  have hy : ckSpaceEquiv n (0 : EuclideanSpace ℝ (Fin (n + 1))) = (0, 0) := map_zero _
  simp only [List.map_nil, List.prod_nil, one_mul, Function.comp_apply, hy, ckCoordinates, hF,
    map_smul, Pi.smul_apply, smul_eq_mul, iteratedDirDeriv, List.foldr_nil, abs_mul,
    PiLp.zero_apply, abs_zero, mul_zero, Real.exp_zero, mul_one] at h0
  have : |c| * |∫ t, b t| * |𝔈 (1 : EuclideanCliffordAlgebra n) s| = |C| + 1 := by
    rw [abs_of_pos hb, mul_assoc, ← hK, hc, abs_of_pos (div_pos (by positivity) hKpos),
      div_mul_cancel₀ _ hKpos.ne']
  linarith [le_abs_self C]

end Slice

end CliffordAnalysis

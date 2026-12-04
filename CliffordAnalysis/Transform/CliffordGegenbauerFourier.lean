/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordGegenbauerWavelet
public import CliffordAnalysis.Transform.CliffordLaguerreAdmissibility
public import ClassicalAnalysis.Gaussian.RadialHobson
public import ClassicalAnalysis.Fourier.BesselPotential
public import ClassicalAnalysis.SpecialFunctions.HankelMacdonald
public import CliffordAnalysis.Spherical.HermiteFilterGaussianFourier

/-!
# The Fourier transform of the Clifford–Gegenbauer wavelets

[BDeSS04b, §§4.2, 5.2]: with `f̂(u) = ∫ e^{−i⟨x, u⟩} f(x) dx` (`cliffordHat`) and `0 < t < (−2α − m + 1 − k)/2`,

`ψ̂_{t,m,k,α}(u) = (−i)^{t+k} (2π)^{m/2} 2^{α+t+1}/Γ(−α−t) uᵗ P_k(u) |u|^{−m/2−α−t−k} K_{m/2+α+t+k}(|u|)`

(`cliffordHat_cliffordGegenbauerWavelet`), the paper's (5) for `k = 0` and its (7) with the constant corrected.
The weight `(1 + |x|²)^{α+t}` need not be integrable here; the proof transforms
`∂((1 + |x|²)^{α+t} P_k) = 2(α + t)(1 + |x|²)^{α+t−1} x P_k`, which is (Hecke's identity under Gaussian
subordination, `ClassicalAnalysis/Fourier/BesselPotential.lean`), and the `t − 1` further derivatives by
`𝓕(∂f) = iu 𝓕f` (`cliffordHat_diracC_of_integrable`).

Also: **Proposition 3** with its constant corrected, `S_k(∂)(|x|^{−ν} K_ν(|x|)) = (−1)^k S_k(x) |x|^{−ν−k} K_{ν+k}(|x|)`
(`scalarPolynomialDiffOp_macdonald`, Hobson's formula for radial functions); the Fourier transform of
`(1 + |x|²)^β` with its spherical and Bessel forms and of `S_k(x)(1 + |x|²)^β` with Hecke's step; and the printed
Proposition 3 and last display of its proof refuted.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Set Polynomial ClassicalAnalysis Metric
open scoped RealInnerProductSpace ContDiff

namespace CliffordAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝔈" => euclideanCliffordCoordinateEquiv m

/-! ## `𝓕(∂f) = iu 𝓕f` -/

/-- **`𝓕(∂f)(u) = i u 𝓕f(u)`** for `f : ℝᵐ → ℂ_m` differentiable off the origin with `f`, `∂ⱼf` integrable and
`|x|⁻¹|f|` integrable on the unit ball, `m ≥ 1`. -/
theorem cliffordHat_diracC_of_integrable (hm : 0 < m) {f : E → V}
    (hdiff : ∀ x ≠ 0, DifferentiableAt ℝ f x) (hint : Integrable f)
    (hint' : ∀ j : Fin m, Integrable fun x => fderiv ℝ f x (EuclideanSpace.single j 1))
    (h0 : IntegrableOn (fun x => ‖x‖⁻¹ * ‖f x‖) (ball 0 1)) (u : E) :
    cliffordHat (diracC m f) u = Complex.I • cliffordCoordMul (cliffordVecCL m u) (cliffordHat f u) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set φ : E → ℂ := fun x => Complex.exp (-(Complex.I * ⟪x, u⟫))
  have hφm : MemLp φ ⊤ := by
    refine memLp_top_of_bound (by fun_prop : Continuous φ).aestronglyMeasurable 1
      (Eventually.of_forall fun x => ?_)
    simp only [φ, Complex.norm_exp]; simp
  have hj : ∀ j : Fin m, ∫ x, φ x • fderiv ℝ f x (EuclideanSpace.single j 1) =
      (Complex.I * (u j : ℂ)) • cliffordHat f u := by
    intro j
    rw [integral_cexp_smul_fderiv _ u hdiff hint (hint' j) h0, cliffordHat, EuclideanSpace.inner_single_left]
    simp
  have hint'' : ∀ j : Fin m, Integrable fun x => φ x • fderiv ℝ f x (EuclideanSpace.single j 1) :=
    fun j => (hint' j).smul_of_top_right hφm
  have hpt : ∀ x, φ x • diracC m f x = ∑ j : Fin m, cliffordMulC (euclideanCliffordGenerator j)
      (φ x • fderiv ℝ f x (EuclideanSpace.single j 1)) := fun x => by
    simp only [diracC, Finset.smul_sum, map_smul]
  rw [cliffordHat]
  rw [show (fun x => φ x • diracC m f x) = fun x => ∑ j : Fin m, cliffordMulC (euclideanCliffordGenerator j)
      (φ x • fderiv ℝ f x (EuclideanSpace.single j 1)) from funext hpt]
  rw [integral_finsetSum _ fun j _ => (cliffordMulC (euclideanCliffordGenerator j)).integrable_comp (hint'' j)]
  simp_rw [ContinuousLinearMap.integral_comp_comm _ (hint'' _), hj, map_smul]
  rw [cliffordVecCL_eq_sum, cliffordCoordMul_sum_left, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cliffordCoordMul_smul_left, cliffordCoordMul_cliffordC_left, smul_smul]

/-! ## The weighted functions in `ℂ_m` -/

/-- A function `F` on `ℝᵐ` with values in `ℝ_{0,m}`, read in `ℂ_m` on `EuclideanSpace`. -/
def cliffordCFun (F : EuclideanPoint m → EuclideanCliffordAlgebra m) : E → V :=
  fun x => cliffordC m (F (WithLp.ofLp x))

theorem norm_cliffordC_le (a : EuclideanCliffordAlgebra m) : ‖cliffordC m a‖ ≤ ‖cliffordCoordsC m‖ * ‖𝔈 a‖ := by
  rw [← cliffordCoordsC_coords]; exact (cliffordCoordsC m).le_opNorm _

theorem norm_ofLp_le (x : E) : ‖(WithLp.ofLp x : EuclideanPoint m)‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => ?_
  exact (EuclideanSpace.norm_eq x ▸ (Real.abs_le_sqrt (Finset.single_le_sum
    (f := fun j => ‖x j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)) |>.trans (le_of_eq rfl))
    |> fun h => by simpa [Real.norm_eq_abs, sq_abs] using h)

/-- The coordinates of an integrable `ℝ_{0,m}`-valued function on `EuclideanPoint m` give an integrable
`ℂ_m`-valued function on `EuclideanSpace`. -/
theorem integrable_cliffordCFun {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hF : Integrable fun x => 𝔈 (F x)) : Integrable (cliffordCFun F) := by
  have h1 : Integrable fun x : EuclideanPoint m => cliffordC m (F x) := by
    simpa [cliffordCoordsC_coords] using (cliffordCoordsC m).integrable_comp hF
  exact (PiLp.volume_preserving_ofLp (Fin m)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).symm.measurableEmbedding |>.2 h1

theorem cliffordCFun_apply (F : EuclideanPoint m → EuclideanCliffordAlgebra m) (x : E) :
    cliffordCFun F x = cliffordC m (F (WithLp.ofLp x)) := rfl

/-- `fderiv (F in ℂ_m) x eⱼ = (∂ⱼF)(x)` in `ℂ_m`. -/
theorem fderiv_cliffordCFun_single {F : EuclideanPoint m → EuclideanCliffordAlgebra m} (hF : CliffordSmooth F)
    (x : E) (j : Fin m) :
    fderiv ℝ (cliffordCFun F) x (EuclideanSpace.single j 1) = cliffordC m (smoothPartial j F (WithLp.ofLp x)) := by
  have hf : DifferentiableAt ℝ (fun z => 𝔈 (F z)) (WithLp.ofLp x) := hF.differentiable_cliffordCoordinates _
  have hF' : HasFDerivAt (cliffordCFun F)
      ((cliffordCoordsC m).comp ((fderiv ℝ (fun z => 𝔈 (F z)) (WithLp.ofLp x)).comp
        (euclideanSpaceEquiv m : E →L[ℝ] EuclideanPoint m))) x :=
    (cliffordCoordsC m).hasFDerivAt.comp x (hf.hasFDerivAt.comp x (euclideanSpaceEquiv m).hasFDerivAt)
  rw [hF'.fderiv, smoothPartial_eq_fderiv j hf, ← cliffordCoordsC_coords, LinearEquiv.apply_symm_apply]
  rfl

theorem differentiableAt_cliffordCFun {F : EuclideanPoint m → EuclideanCliffordAlgebra m} (hF : CliffordSmooth F)
    (x : E) : DifferentiableAt ℝ (cliffordCFun F) x :=
  differentiableAt_cliffordC_comp (hF.differentiable_cliffordCoordinates _)

theorem diracC_cliffordCFun {F : EuclideanPoint m → EuclideanCliffordAlgebra m} (hF : CliffordSmooth F) :
    diracC m (cliffordCFun F) = cliffordCFun (smoothDirac F) :=
  funext fun _ => diracC_cliffordC_comp (hF.differentiable_cliffordCoordinates _)

/-- A power bound on `EuclideanPoint m` gives integrability in `ℂ_m`. -/
theorem integrable_cliffordCFun_of_le {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hF : Continuous fun x => 𝔈 (F x)) {C r : ℝ} (hr : (m : ℝ) < -r)
    (hb : ∀ x, ‖𝔈 (F x)‖ ≤ C * (1 + ‖x‖) ^ r) : Integrable (cliffordCFun F) := by
  refine integrable_cliffordCFun ((((integrable_one_add_norm_rpow_euclideanPoint (m := m) hr).const_mul C).mono'
    hF.aestronglyMeasurable (Eventually.of_forall fun x => ?_)))
  simpa using hb x

/-- **The hypotheses of `𝓕(∂f) = iu𝓕f`** for `f = (1 + |x|²)^γ R(x)` in `ℂ_m`, `γ ≤ 0`, `R` of growth `e`,
`2γ + e + m < 0`, `m ≥ 2`. -/
theorem cliffordHat_diracC_gegenbauerWeight (hm : 2 ≤ m) {γ e : ℝ} (hγ : γ ≤ 0) {R : CliffordPolynomial m}
    (hR : RealizeGrowth m e R) (hγe : 2 * γ + e + m < 0) (u : E) :
    cliffordHat (cliffordCFun (smoothDirac fun y => gegenbauerWeight γ y • cliffordPolynomialRealize m R y)) u =
      Complex.I • cliffordCoordMul (cliffordVecCL m u)
        (cliffordHat (cliffordCFun fun y => gegenbauerWeight γ y • cliffordPolynomialRealize m R y) u) := by
  have hm0 : 0 < m := by omega
  set F := fun y => gegenbauerWeight γ y • cliffordPolynomialRealize m R y with hFdef
  have hFs : CliffordSmooth F := cliffordSmooth_gegenbauerWeight_smul_realize γ R
  obtain ⟨C, hC⟩ := norm_gegenbauerWeight_smul_le hγ hR
  have hCn : ∀ x : EuclideanPoint m, ‖𝔈 (F x)‖ ≤ C * (1 + ‖x‖) ^ (2 * γ + e) := fun x => (hC x).1
  rw [← diracC_cliffordCFun hFs]
  refine cliffordHat_diracC_of_integrable hm0 (fun x _ => differentiableAt_cliffordCFun hFs x)
    (integrable_cliffordCFun_of_le (ContDiff.continuous hFs) (by linarith) hCn) (fun j => ?_) ?_ u
  · simp only [fderiv_cliffordCFun_single hFs]
    exact integrable_cliffordCFun_of_le (ContDiff.continuous (hFs.smoothPartial j)) (by linarith) (fun x => (hC x).2 j)
  · -- `‖f‖ ≤ C'`, so `|x|⁻¹ |f| ≤ C' |x|⁻¹`, integrable on the unit ball for `m ≥ 2`
    have hC0 : 0 ≤ C := by have h0 := (norm_nonneg _).trans (hCn 0); simpa using h0
    refine integrableOn_ball_of_norm_le_rpow (by rw [finrank_euclideanSpace_fin]; omega) (α := 1)
      (C := ‖cliffordCoordsC m‖ * C) (by rw [finrank_euclideanSpace_fin]; exact_mod_cast hm)
      (Eventually.of_forall fun x => ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg_one, mul_comm]
      gcongr
      refine (norm_cliffordC_le _).trans ?_
      gcongr
      refine (hCn _).trans ?_
      have h1 := one_le_one_add_norm (WithLp.ofLp x : EuclideanPoint m)
      calc C * (1 + ‖(WithLp.ofLp x : EuclideanPoint m)‖) ^ (2 * γ + e) ≤ C * 1 := by
            gcongr; exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
        _ = C := mul_one C
    · exact (measurable_norm.inv.aestronglyMeasurable).mul
        (integrable_cliffordCFun_of_le (ContDiff.continuous hFs) (by linarith) hCn).aestronglyMeasurable.norm

/-! ## Hecke's identity, Clifford form -/

/-- `x ↦ xⁿ P_k(x)` in `ℂ_m`, `n = 0, 1`: continuous, homogeneous of degree `n + k`, with the Hecke transform
of its Gaussian. -/
theorem hecke_hypotheses {k : ℕ} {P : CliffordPolynomial m} (hm : 0 < m) (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) (hn : n ≤ 1) :
    Continuous (fun x : E => cliffordC m (ιₘ (WithLp.ofLp x) ^ n * cliffordPolynomialRealize m P (WithLp.ofLp x))) ∧
      (∃ C, ∀ x : E, ‖cliffordC m (ιₘ (WithLp.ofLp x) ^ n * cliffordPolynomialRealize m P (WithLp.ofLp x))‖ ≤
        C * ‖x‖ ^ (n + k)) ∧
      (∀ c : ℝ, 0 < c → ∀ x : E, cliffordC m (ιₘ (WithLp.ofLp (c • x)) ^ n *
          cliffordPolynomialRealize m P (WithLp.ofLp (c • x))) =
        (c ^ (n + k) : ℝ) • cliffordC m (ιₘ (WithLp.ofLp x) ^ n * cliffordPolynomialRealize m P (WithLp.ofLp x))) ∧
      (∀ v : E, ∫ y : E, Complex.exp (-(Complex.I * ⟪y, v⟫)) • (Real.exp (-(‖y‖ ^ 2) / 2) •
          cliffordC m (ιₘ (WithLp.ofLp y) ^ n * cliffordPolynomialRealize m P (WithLp.ofLp y))) =
        ((((2 * π) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * (-Complex.I) ^ (n + k) * (Real.exp (-(‖v‖ ^ 2) / 2) : ℂ)) •
          cliffordC m (ιₘ (WithLp.ofLp v) ^ n * cliffordPolynomialRealize m P (WithLp.ofLp v))) := by
  have hpos : polynomialPositionPower n P ∈ homogeneousCliffordSubmodule m (k + n) :=
    polynomialPositionPower_mem_homogeneous n hP
  have hreal : ∀ x : EuclideanPoint m, ιₘ x ^ n * cliffordPolynomialRealize m P x =
      cliffordPolynomialRealize m (polynomialPositionPower n P) x := fun x =>
    (cliffordPolynomialRealize_polynomialPositionPower n P x).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [hreal]
    exact (cliffordCoordsC m).continuous.comp ((ContDiff.continuous (cliffordPolynomialRealize_smooth _)).comp
      (euclideanSpaceEquiv m).continuous)
  · obtain ⟨C, hC0, hC⟩ := exists_norm_realize_le_of_mem_homogeneous hpos
    refine ⟨‖cliffordCoordsC m‖ * C, fun x => ?_⟩
    rw [hreal]
    refine (norm_cliffordC_le _).trans ?_
    rw [mul_assoc]
    gcongr
    refine (hC _).trans ?_
    rw [add_comm n k]
    gcongr
    exact norm_ofLp_le x
  · intro c hc x
    rw [hreal, hreal, WithLp.ofLp_smul, cliffordPolynomialRealize_smul_of_mem_homogeneous hpos, map_smul,
      add_comm n k]
  · intro v
    have h := integral_cexp_smul_genCliffordHermiteWavelet hP hPm hm n v
    have hH : ∀ x : EuclideanPoint m, cliffordHermiteRadial m k n x = ιₘ x ^ n := fun x => by
      interval_cases n
      · rw [(cliffordHermiteRadial_even_le_four k x).1, pow_zero]
      · rw [(cliffordHermiteRadial_odd_le_five k x).2.1, pow_one]
    simp only [genCliffordHermiteWavelet, hH, map_smul, ← norm_sq_eq_euclideanNormSq_ofLp] at h
    rw [← h]

/-- **Hecke's identity under subordination, Clifford form**: for `P_k ∈ M_k`, `n ∈ {0, 1}`,
`s > (m + n + k)/2` and `u ≠ 0`,
`∫ e^{−i⟨x,u⟩} (1 + |x|²)^{−s} xⁿ P_k(x) dx = (−i)^{n+k} (2π)^{m/2} 2^{1−s}/Γ(s) |u|^{s−m/2−n−k}
  K_{m/2+n+k−s}(|u|) uⁿ P_k(u)`. -/
theorem integral_cexp_smul_one_add_sq_rpow_smul_realize (hm : 0 < m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (n : ℕ) (hn : n ≤ 1) {s : ℝ}
    (hs : ((m : ℝ) + (n + k : ℕ)) / 2 < s) {u : E} (hu : u ≠ 0) :
    ∫ x : E, Complex.exp (-(Complex.I * ⟪x, u⟫)) • ((1 + ‖x‖ ^ 2) ^ (-s) •
        cliffordC m (ιₘ (WithLp.ofLp x) ^ n * cliffordPolynomialRealize m P (WithLp.ofLp x))) =
      (((-Complex.I) ^ (n + k) * (((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (1 - s) / Gamma s *
        ‖u‖ ^ (s - m / 2 - (n + k : ℕ)) * macdonaldK (m / 2 + (n + k : ℕ) - s) ‖u‖ : ℝ) : ℂ))) •
        cliffordC m (ιₘ (WithLp.ofLp u) ^ n * cliffordPolynomialRealize m P (WithLp.ofLp u)) := by
  obtain ⟨hc, ⟨C, hC⟩, hhom, hg⟩ := hecke_hypotheses hm hP hPm n hn
  exact integral_cexp_smul_one_add_sq_rpow_smul hc hC hhom hg hs hu

/-! ## The Fourier transform of the wavelets -/

theorem euclideanNormSq_ofLp (x : E) : euclideanNormSq (WithLp.ofLp x) = ‖x‖ ^ 2 :=
  (norm_sq_eq_euclideanNormSq_ofLp x).symm

/-- `∂((1 + |x|²)^β P_k) = 2β (1 + |x|²)^{β−1} x P_k`, in `ℂ_m`. -/
theorem cliffordCFun_smoothDirac_gegenbauerWeight_smul {P : CliffordPolynomial m}
    (hPm : PolynomialMonogenic P) (β : ℝ) (x : E) :
    cliffordCFun (smoothDirac fun y => gegenbauerWeight β y • cliffordPolynomialRealize m P y) x =
      ((1 + ‖x‖ ^ 2) ^ (-(1 - β)) * (2 * β)) • cliffordC m (ιₘ (WithLp.ofLp x) ^ 1 *
        cliffordPolynomialRealize m P (WithLp.ofLp x)) := by
  rw [cliffordCFun_apply, smoothDirac_gegenbauerWeight_smul_realize, show polynomialDirac P = 0 from hPm,
    show polynomialPosition (polynomialPosition (0 : CliffordPolynomial m)) = 0 by simp [polynomialPosition],
    add_zero, sub_zero]
  simp only [map_smul, Pi.smul_apply, cliffordPolynomialRealize_polynomialPosition, smoothPosition, smul_smul,
    pow_one, gegenbauerWeight, euclideanNormSq_ofLp]
  congr 1; ring_nf

/-- `𝓕(∂^t((1 + |x|²)^β P_k))(u) = i^{t−1} u^{t−1} 𝓕(∂((1 + |x|²)^β P_k))(u)` for `t ≥ 1`, `2β + k + m < 1`. -/
theorem cliffordHat_iterate_smoothDirac_gegenbauerWeight (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {β : ℝ}
    (hβ : 2 * β + k + m < 1) (u : E) :
    ∀ j : ℕ, cliffordHat (cliffordCFun (smoothDirac^[j + 1]
        fun y => gegenbauerWeight β y • cliffordPolynomialRealize m P y)) u =
      Complex.I ^ j • cliffordCoordMul (cliffordC m (ιₘ (WithLp.ofLp u) ^ j))
        (cliffordHat (cliffordCFun (smoothDirac fun y => gegenbauerWeight β y • cliffordPolynomialRealize m P y)) u) := by
  intro j
  induction j with
  | zero => simp [cliffordCoordMul_cliffordC_one_left]
  | succ j ih =>
    have hm0 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hR := (realizeGrowth_vecPolyAct hP (p := gegenbauerVector ((m : ℝ) + 2 * k) β (j + 1))
      (natDegree_gegenbauerVector_le _ β (j + 1))).smul ((-1 : ℝ) ^ (j + 1))
    rw [Function.iterate_succ_apply', iterate_smoothDirac_gegenbauerWeight_smul hP hPm,
      cliffordHat_diracC_gegenbauerWeight hm (γ := β - ↑(j + 1)) (by push_cast; linarith) hR
        (by push_cast; linarith),
      ← iterate_smoothDirac_gegenbauerWeight_smul hP hPm, ih, cliffordCoordMul_smul_right, smul_smul,
      ← cliffordCoordMul_assoc, cliffordVecCL_apply, euclideanVec, cliffordCoordMul_cliffordC,
      ← pow_succ' (ιₘ (WithLp.ofLp u)) j, pow_succ' Complex.I j]

/-- **The Fourier transform of the generalized Clifford–Gegenbauer wavelets** [BDeSS04b, (7)], corrected
(see `formula_7_printed`): for `0 < t < (−2α − m + 1 − k)/2`, `m ≥ 2` and `u ≠ 0`,
`ψ̂_{t,m,k,α}(u) = (−i)^{t+k} (2π)^{m/2} 2^{α+t+1}/Γ(−α − t) |u|^{−m/2−α−t−k} K_{m/2+α+t+k}(|u|) uᵗ P_k(u)`. -/
theorem cliffordHat_cliffordGegenbauerWavelet (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2) {u : E} (hu : u ≠ 0) :
    cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) u =
      ((-Complex.I) ^ (t + k) * (((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (α + t + 1) / Gamma (-α - t) *
        ‖u‖ ^ (-(m : ℝ) / 2 - α - t - k) * macdonaldK (m / 2 + α + t + k) ‖u‖ : ℝ) : ℂ)) •
        cliffordC m (ιₘ (WithLp.ofLp u) ^ t * cliffordPolynomialRealize m P (WithLp.ofLp u)) := by
  have hm0 : 0 < m := by omega
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  set β := α + (j + 1 : ℕ) with hβdef
  have hβ : 2 * β + k + m < 1 := by rw [hβdef]; push_cast at htα ⊢; linarith
  have hβ0 : β < 0 := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  -- `ψ = (−1)^t ∂^t F`
  have hψ : cliffordCFun (cliffordGegenbauerWavelet m P k (j + 1) α) =
      (-1 : ℝ) ^ (j + 1) • cliffordCFun (smoothDirac^[j + 1]
        fun y => gegenbauerWeight β y • cliffordPolynomialRealize m P y) := by
    funext x
    simp only [cliffordCFun_apply, Pi.smul_apply, cliffordGegenbauerWavelet_eq hP hPm, map_smul, hβdef]
  have hsmul : ∀ (c : ℝ) (f : E → V), cliffordHat (c • f) u = (c : ℂ) • cliffordHat f u := fun c f => by
    rw [cliffordHat, cliffordHat, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply]
    rw [smul_comm, ← Complex.coe_smul]
  rw [hψ, hsmul, cliffordHat_iterate_smoothDirac_gegenbauerWeight hm hP hPm hβ u j]
  -- the transform of `∂F = 2β (1 + |x|²)^{β−1} x P`
  have hdF : cliffordHat (cliffordCFun (smoothDirac fun y => gegenbauerWeight β y • cliffordPolynomialRealize m P y)) u =
      (2 * β : ℂ) • ∫ x : E, Complex.exp (-(Complex.I * ⟪x, u⟫)) • ((1 + ‖x‖ ^ 2) ^ (-(1 - β)) •
        cliffordC m (ιₘ (WithLp.ofLp x) ^ 1 * cliffordPolynomialRealize m P (WithLp.ofLp x))) := by
    rw [cliffordHat, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [cliffordCFun_smoothDirac_gegenbauerWeight_smul hPm, ← Complex.coe_smul, smul_smul]
    congr 1; push_cast; ring
  rw [hdF, integral_cexp_smul_one_add_sq_rpow_smul_realize hm0 hP hPm 1 le_rfl (by push_cast; linarith) hu]
  -- collect the constants
  have hΓ : Gamma (1 - β) = -β * Gamma (-β) := by
    rw [show 1 - β = -β + 1 by ring, Real.Gamma_add_one (by linarith)]
  rw [cliffordCoordMul_smul_right, cliffordCoordMul_smul_right, cliffordCoordMul_cliffordC, ← mul_assoc,
    ← pow_add, smul_smul, smul_smul, smul_smul, add_comm j 1]
  congr 1
  have hb : β = α + ((1 + j : ℕ) : ℝ) := by rw [hβdef]; push_cast; ring
  have e0 : -α - ((1 + j : ℕ) : ℝ) = -β := by rw [hb]; ring
  have e1 : 1 - β - (m : ℝ) / 2 - ((1 + k : ℕ) : ℝ) = -(m : ℝ) / 2 - α - ((1 + j : ℕ) : ℝ) - k := by
    rw [hb]; push_cast; ring
  have e2 : (m : ℝ) / 2 + ((1 + k : ℕ) : ℝ) - (1 - β) = m / 2 + α + ((1 + j : ℕ) : ℝ) + k := by
    rw [hb]; push_cast; ring
  have e3 : (2 : ℝ) ^ (1 - (1 - β)) = 2 ^ (β + 1) / 2 := by
    rw [show 1 - (1 - β) = (β + 1) - 1 by ring, Real.rpow_sub_one two_ne_zero]
  rw [e0, e1, e2, e3, hΓ]
  have hG : Gamma (-β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG' : (Gamma (-β) : ℂ) ≠ 0 := by exact_mod_cast hG
  have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ0.ne
  push_cast
  field_simp
  rw [neg_pow Complex.I, neg_pow Complex.I (1 + j + k)]
  ring

/-- **The Fourier transform of the radial Clifford–Gegenbauer wavelets** [BDeSS04b, (5)]: for
`0 < t < (−2α − m + 1)/2`, `m ≥ 2` and `u ≠ 0`,
`ψ̂_{t,m,α}(u) = (−i)^t (2π)^{m/2} 2^{α+t+1}/Γ(−α − t) |u|^{−m/2−α−t} K_{m/2+α+t}(|u|) uᵗ`. -/
theorem cliffordHat_cliffordGegenbauerWavelet_radial (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1) / 2) {u : E} (hu : u ≠ 0) :
    cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) u =
      ((-Complex.I) ^ t * (((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (α + t + 1) / Gamma (-α - t) *
        ‖u‖ ^ (-(m : ℝ) / 2 - α - t) * macdonaldK (m / 2 + α + t) ‖u‖ : ℝ) : ℂ)) •
        cliffordC m (ιₘ (WithLp.ofLp u) ^ t) := by
  have h := cliffordHat_cliffordGegenbauerWavelet hm ofClifford_one_mem_homogeneousCliffordSubmodule
    polynomialMonogenic_ofClifford_one ht (α := α) (by push_cast; linarith) hu
  simpa [cliffordPolynomialRealize_ofClifford_one] using h

/-! ## Proposition 3 -/

/-- The radial profiles `gᵢ(q) = (−1)ⁱ (2q)^{−(ν+i)/2} K_{ν+i}(√(2q))` with `gᵢ′ = gᵢ₊₁`. -/
def macdonaldRadialFamily (ν : ℝ) (i : ℕ) (q : ℝ) : ℝ :=
  (-1) ^ i * (√(2 * q) ^ (-(ν + i)) * macdonaldK (ν + i) (√(2 * q)))

theorem hasDerivAt_macdonaldRadialFamily (ν : ℝ) (i : ℕ) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (macdonaldRadialFamily ν i) (macdonaldRadialFamily ν (i + 1) q) q := by
  have hs : 0 < √(2 * q) := Real.sqrt_pos.2 (by positivity)
  have hsq : HasDerivAt (fun q : ℝ => √(2 * q)) (2 / (2 * √(2 * q))) q := by
    have := ((hasDerivAt_id q).const_mul 2).sqrt (by simpa using (mul_pos two_pos hq).ne')
    simpa using this
  have hK := (hasDerivAt_rpow_neg_mul_macdonaldK (ν + i) hs).comp q hsq
  have := hK.const_mul ((-1 : ℝ) ^ i)
  unfold macdonaldRadialFamily
  refine this.congr_deriv ?_
  push_cast
  rw [show (ν + ((i : ℝ) + 1)) = (ν + i) + 1 by ring, Real.rpow_neg hs.le, Real.rpow_neg hs.le,
    Real.rpow_add hs (ν + i) 1, Real.rpow_one, pow_succ]
  field_simp

theorem macdonaldRadialFamily_zero (ν : ℝ) (y : EuclideanPoint m) :
    macdonaldRadialFamily ν 0 (euclideanNormSq y / 2) =
      euclideanNorm y ^ (-ν) * macdonaldK ν (euclideanNorm y) := by
  simp [macdonaldRadialFamily, euclideanNorm, show 2 * (euclideanNormSq y / 2) = euclideanNormSq y by ring]

/-- **Proposition 3** [BDeSS04b, p. 24], corrected (see `proposition_3_printed`): for `S_k ∈ 𝓗(k)` and every
real `ν`, `x ≠ 0`, `S_k(∂ₓ)(|x|^{−ν} K_ν(|x|)) = (−1)^k S_k(x) |x|^{−ν−k} K_{ν+k}(|x|)`. -/
theorem scalarPolynomialDiffOp_macdonald {k : ℕ} {S : MvPolynomial (Fin m) ℝ} (hS : S.IsHomogeneous k)
    (hH : ScalarHarmonic S) (ν : ℝ) {x : EuclideanPoint m} (hx : x ≠ 0) :
    scalarPolynomialDiffOp S (fun y => euclideanNorm y ^ (-ν) * macdonaldK ν (euclideanNorm y)) x =
      (-1) ^ k * MvPolynomial.eval x S * (euclideanNorm x ^ (-ν - k) * macdonaldK (ν + k) (euclideanNorm x)) := by
  have hfun : (fun y : EuclideanPoint m => euclideanNorm y ^ (-ν) * macdonaldK ν (euclideanNorm y)) =
      fun y => macdonaldRadialFamily ν 0 (euclideanNormSq y / 2) :=
    funext fun y => (macdonaldRadialFamily_zero ν y).symm
  rw [hfun, scalarPolynomialDiffOp_radial_of_harmonic (macdonaldRadialFamily ν)
    (fun i q hq => hasDerivAt_macdonaldRadialFamily ν i hq) hS hH (euclideanNormSq_pos hx)]
  simp only [macdonaldRadialFamily, show 2 * (euclideanNormSq x / 2) = euclideanNormSq x by ring]
  rw [show -(ν + (k : ℝ)) = -ν - k by ring]
  simp only [euclideanNorm]
  ring

/-! ## The Fourier transform of `S_k(x)(1 + |x|²)^β` -/

/-- **The Fourier transform of `S_k(x)(1 + |x|²)^β`** [BDeSS04b, p. 25], the last display of the proof of
Proposition 3 with its constant corrected (see `not_forall_integral_cexp_mul_one_add_sq_rpow_mul_polyEval_printed`):
for `S_k` harmonic and homogeneous of degree `k`, `2β + m + k < 0` and `y ≠ 0`,
`∫ e^{−i⟨x, y⟩} (1 + |x|²)^β S_k(x) dx = (−i)^k (2π)^{m/2} 2^{1+β}/Γ(−β) S_k(y) |y|^{−m/2−β−k} K_{m/2+β+k}(|y|)`. -/
theorem integral_cexp_mul_one_add_sq_rpow_mul_polyEval (hm : 0 < m) {k : ℕ} {S : MvPolynomial (Fin m) ℝ}
    (hS : S.IsHomogeneous k) (hH : ScalarHarmonic S) {β : ℝ} (hβ : 2 * β + m + k < 0) {y : E} (hy : y ≠ 0) :
    ∫ x : E, Complex.exp (-(Complex.I * ⟪x, y⟫)) * (((1 + ‖x‖ ^ 2) ^ β * polyEval S x : ℝ) : ℂ) =
      (-Complex.I) ^ k * (((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (1 + β) / Gamma (-β) * polyEval S y *
        (‖y‖ ^ (-(m : ℝ) / 2 - β - k) * macdonaldK (m / 2 + β + k) ‖y‖) : ℝ) : ℂ) := by
  obtain ⟨C, -, hC⟩ := exists_abs_polyEval_le_norm_pow hS
  have hQc : Continuous fun x : E => ((polyEval S x : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_polyEval S)
  have hQb : ∀ x : E, ‖((polyEval S x : ℝ) : ℂ)‖ ≤ C * ‖x‖ ^ k := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hC x
  have hhom : ∀ c : ℝ, 0 < c → ∀ x : E, ((polyEval S (c • x) : ℝ) : ℂ) = (c ^ k : ℝ) • ((polyEval S x : ℝ) : ℂ) :=
    fun c _ x => by rw [polyEval_smul hS, Complex.real_smul]; push_cast; ring
  have hg : ∀ v : E, ∫ z : E, Complex.exp (-(Complex.I * ⟪z, v⟫)) • (Real.exp (-(‖z‖ ^ 2) / 2) •
      ((polyEval S z : ℝ) : ℂ)) = ((((2 * π) ^ ((m : ℝ) / 2) : ℝ) : ℂ) * (-Complex.I) ^ k *
        (Real.exp (-(‖v‖ ^ 2) / 2) : ℂ)) • ((polyEval S v : ℝ) : ℂ) := fun v => by
    have h := integral_cexp_mul_polyEval_gaussian hm hS hH v
    have hi : ∫ z : E, Complex.exp (-(Complex.I * ⟪z, v⟫)) • (Real.exp (-(‖z‖ ^ 2) / 2) •
        ((polyEval S z : ℝ) : ℂ)) = ∫ z : E, Complex.exp (-(Complex.I * ⟪z, v⟫)) *
          ((polyEval S z * Real.exp (-(‖z‖ ^ 2) / 2) : ℝ) : ℂ) :=
      integral_congr_ae (Eventually.of_forall fun z => by
        simp only [smul_eq_mul, Complex.real_smul]; push_cast; ring)
    rw [hi, h, smul_eq_mul]; push_cast; ring
  have h := integral_cexp_smul_one_add_sq_rpow_smul hQc hQb hhom hg (s := -β) (by linarith) hy
  have hi : ∫ x : E, Complex.exp (-(Complex.I * ⟪x, y⟫)) * (((1 + ‖x‖ ^ 2) ^ β * polyEval S x : ℝ) : ℂ) =
      ∫ x : E, Complex.exp (-(Complex.I * ⟪x, y⟫)) • ((1 + ‖x‖ ^ 2) ^ (-(-β)) • ((polyEval S x : ℝ) : ℂ)) :=
    integral_congr_ae (Eventually.of_forall fun x => by
      simp only [neg_neg, smul_eq_mul, Complex.real_smul]; push_cast; ring)
  rw [hi, h, smul_eq_mul, sub_neg_eq_add, show (m : ℝ) / 2 + k - -β = m / 2 + β + k by ring,
    show -β - (m : ℝ) / 2 - k = -(m : ℝ) / 2 - β - k by ring]
  push_cast; ring

theorem polyEval_eq_eval_ofLp (S : MvPolynomial (Fin m) ℝ) (y : E) :
    polyEval S y = MvPolynomial.eval (WithLp.ofLp y) S := rfl

theorem euclideanNorm_ofLp (y : E) : euclideanNorm (WithLp.ofLp y) = ‖y‖ := by
  rw [euclideanNorm, euclideanNormSq_ofLp, Real.sqrt_sq (norm_nonneg _)]

/-- **Hecke's step in the proof of Proposition 3** [BDeSS04b, p. 24]: for `S_k` harmonic and homogeneous of
degree `k`, `2β + m + k < 0` and `y ≠ 0`,
`𝓕[S_k(x)(1 + |x|²)^β](y) = (2π)^{m/2} 2^{1+β} i^k/Γ(−β) S_k(∂_y)(|y|^{−m/2−β} K_{m/2+β}(|y|))`. -/
theorem integral_cexp_mul_one_add_sq_rpow_mul_polyEval_eq_diffOp (hm : 0 < m) {k : ℕ}
    {S : MvPolynomial (Fin m) ℝ} (hS : S.IsHomogeneous k) (hH : ScalarHarmonic S) {β : ℝ}
    (hβ : 2 * β + m + k < 0) {y : E} (hy : y ≠ 0) :
    ∫ x : E, Complex.exp (-(Complex.I * ⟪x, y⟫)) * (((1 + ‖x‖ ^ 2) ^ β * polyEval S x : ℝ) : ℂ) =
      Complex.I ^ k * (((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (1 + β) / Gamma (-β) *
        scalarPolynomialDiffOp S (fun z => euclideanNorm z ^ (-(m / 2 + β)) * macdonaldK (m / 2 + β) (euclideanNorm z))
          (WithLp.ofLp y) : ℝ) : ℂ) := by
  have hy' : (WithLp.ofLp y : EuclideanPoint m) ≠ 0 := by simpa using hy
  rw [integral_cexp_mul_one_add_sq_rpow_mul_polyEval hm hS hH hβ hy,
    scalarPolynomialDiffOp_macdonald hS hH (m / 2 + β) hy', euclideanNorm_ofLp, ← polyEval_eq_eval_ofLp,
    show -((m : ℝ) / 2 + β) - k = -(m : ℝ) / 2 - β - k by ring]
  have hI : Complex.I ^ k = (-Complex.I) ^ k * (-1) ^ k := by rw [← mul_pow]; ring_nf
  rw [hI]
  push_cast
  have h1 : ((-1 : ℂ)) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  have key : ∀ a B P Z : ℂ, a * (B * P * Z) = a * (-1) ^ k * (B * ((-1) ^ k * P * Z)) := fun a B P Z => by
    linear_combination (-(a * B * P * Z)) * h1
  exact key _ _ _ _

/-- `2^{γ+3/2} √π · 4π = 2 (2π)^{3/2} 2^{γ+1}`: the factor `2` of the printed Funk–Hecke constant at `m = 3`. -/
theorem two_rpow_mul_sqrt_pi_mul_four_pi (γ : ℝ) :
    2 ^ (γ + 3 / 2) * √π * (4 * π) = 2 * ((2 * π) ^ ((3 : ℝ) / 2) * 2 ^ (γ + 1)) := by
  have hπ : (0 : ℝ) < π := pi_pos
  rw [Real.mul_rpow (by norm_num) hπ.le, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
    show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_add hπ, Real.rpow_one,
    Real.rpow_one, Real.sqrt_eq_rpow]
  ring

/-- **The printed Fourier transform of `S_k(x)(1 + |x|²)^β` fails** [BDeSS04b, p. 25]: with
`2^{m/2+β} √π Γ((m − 1)/2) A_{m−1}` for `(2π)^{m/2} 2^{1+β}` (the Funk–Hecke constant `A_{m−1}` for `A_{m−2}`), the
last display of the proof of Proposition 3 is false at `m = 3`, `k = 0`, `S_0 = 1`, for every `β < −3/2`. -/
theorem not_forall_integral_cexp_mul_one_add_sq_rpow_mul_polyEval_printed {β : ℝ} (hβ : 2 * β + 3 < 0) :
    ¬ ∀ y : EuclideanSpace ℝ (Fin 3), y ≠ 0 →
      ∫ x : EuclideanSpace ℝ (Fin 3), Complex.exp (-(Complex.I * ⟪x, y⟫)) *
          (((1 + ‖x‖ ^ 2) ^ β * polyEval (1 : MvPolynomial (Fin 3) ℝ) x : ℝ) : ℂ) =
        (-Complex.I) ^ 0 * ((2 ^ ((3 : ℝ) / 2 + β) * √π * Gamma ((3 - 1) / 2) * sphereArea 3 / Gamma (-β) *
          polyEval (1 : MvPolynomial (Fin 3) ℝ) y *
            (‖y‖ ^ (-(3 : ℝ) / 2 - β - 0) * macdonaldK (β + 0 + 3 / 2) ‖y‖) : ℝ) : ℂ) := by
  intro h
  set y : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hy : ‖y‖ = 1 := by simp [y]
  have hy0 : y ≠ 0 := by rw [← norm_pos_iff, hy]; exact one_pos
  have hH : ScalarHarmonic (1 : MvPolynomial (Fin 3) ℝ) := by
    rw [ScalarHarmonic, scalarLaplacian_apply]; simp
  have h1 := h y hy0
  rw [integral_cexp_mul_one_add_sq_rpow_mul_polyEval (m := 3) (by norm_num) (MvPolynomial.isHomogeneous_one _ _) hH
    (by push_cast; linarith) hy0] at h1
  simp only [pow_zero, one_mul, Nat.cast_ofNat, CharP.cast_eq_zero, sub_zero, add_zero] at h1
  have h2 := Complex.ofReal_injective h1
  rw [sphereArea_three, show ((3 : ℝ) - 1) / 2 = 1 by norm_num, Real.Gamma_one, hy, Real.one_rpow,
    show (2 : ℝ) ^ ((3 : ℝ) / 2 + β) * √π * 1 * (4 * π) = 2 * ((2 * π) ^ ((3 : ℝ) / 2) * 2 ^ (β + 1)) by
      rw [mul_one, add_comm, two_rpow_mul_sqrt_pi_mul_four_pi], add_comm 1 β,
    show β + 3 / 2 = (3 : ℝ) / 2 + β by ring] at h2
  have hK := macdonaldK_pos ((3 : ℝ) / 2 + β) one_pos
  have hΓ := Real.Gamma_pos_of_pos (show 0 < -β by linarith)
  have hp : polyEval (1 : MvPolynomial (Fin 3) ℝ) y = 1 := by simp [polyEval]
  rw [hp] at h2
  have : 0 < (2 * π) ^ ((3 : ℝ) / 2) * 2 ^ (β + 1) / Gamma (-β) * macdonaldK ((3 : ℝ) / 2 + β) 1 := by positivity
  field_simp at h2
  rw [show (3 + 2 * β) / 2 = (3 : ℝ) / 2 + β by ring] at h2
  linarith

/-! ## The Fourier transform of `(1 + |x|²)^β` -/

theorem integrable_one_add_sq_rpow {β : ℝ} (hβ : 2 * β + m < 0) : Integrable fun x : E => (1 + ‖x‖ ^ 2) ^ β := by
  have h := integrable_one_add_sq_rpow_mul_pow (m := m) (d := 0) (s := -β) (by push_cast; linarith)
  simpa using h

/-- **The Fourier transform of `(1 + |x|²)^β`** [BDeSS04b, p. 16], citing Ditkin–Prudnikov: for `2β + m < 0` and
`u ≠ 0`, `∫ e^{−i⟨x, u⟩} (1 + |x|²)^β dx = (2π)^{m/2} 2^{β+1}/Γ(−β) |u|^{−m/2−β} K_{m/2+β}(|u|)`. -/
theorem integral_cexp_mul_one_add_sq_rpow (hm : 0 < m) {β : ℝ} (hβ : 2 * β + m < 0) {u : E} (hu : u ≠ 0) :
    ∫ x : E, Complex.exp (-(Complex.I * ⟪x, u⟫)) * (((1 + ‖x‖ ^ 2) ^ β : ℝ) : ℂ) =
      (((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (β + 1) / Gamma (-β) * ‖u‖ ^ (-(m : ℝ) / 2 - β) *
        macdonaldK (m / 2 + β) ‖u‖ : ℝ) : ℂ) := by
  have hH : ScalarHarmonic (1 : MvPolynomial (Fin m) ℝ) := by
    rw [ScalarHarmonic, scalarLaplacian_apply]; simp
  have h := integral_cexp_mul_one_add_sq_rpow_mul_polyEval hm (MvPolynomial.isHomogeneous_one _ _) hH
    (β := β) (by push_cast; linarith) hu
  simp only [pow_zero, one_mul, CharP.cast_eq_zero, sub_zero, add_zero] at h
  have hp : ∀ x : E, polyEval (1 : MvPolynomial (Fin m) ℝ) x = 1 := fun x => by simp [polyEval]
  simp only [hp, mul_one] at h
  rw [h, add_comm 1 β]
  congr 1; ring

/-- **The Fourier transform of `(1 + |x|²)^β` in spherical coordinates** [BDeSS04b, p. 16]: for `2β + m < 0`,
`ρ ≥ 0` and `ξ ∈ S^{m−1}`, `∫ e^{−i⟨x, ρξ⟩} (1 + |x|²)^β dx = ∫₀^∞ (1 + r²)^β r^{m−1}
∫_{S^{m−1}} e^{−irρ⟨ω, ξ⟩} dS(ω) dr`. -/
theorem integral_cexp_mul_one_add_sq_rpow_polar (hm : 0 < m) {β : ℝ} (hβ : 2 * β + m < 0) (ρ : ℝ)
    (ξ : unitSphere m) :
    ∫ x : E, Complex.exp (-(Complex.I * ⟪x, ρ • (ξ : E)⟫)) * (((1 + ‖x‖ ^ 2) ^ β : ℝ) : ℂ) =
      ∫ r in Ioi (0 : ℝ), (((1 + r ^ 2) ^ β * r ^ (m - 1) : ℝ) : ℂ) *
        ∫ η : unitSphere m, Complex.exp (-(Complex.I * (r * ρ * ⟪(η : E), (ξ : E)⟫))) ∂sphereMeasure m := by
  have hint : Integrable fun x : E => Complex.exp (-(Complex.I * ⟪x, ρ • (ξ : E)⟫)) *
      (((1 + ‖x‖ ^ 2) ^ β : ℝ) : ℂ) := by
    refine ((integrable_one_add_sq_rpow hβ).ofReal (𝕜 := ℂ)).bdd_mul (c := 1) ?_ (Eventually.of_forall fun x => ?_)
    · exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const))).neg).aestronglyMeasurable
    · exact (norm_cexp_neg_I_mul _).le
  rw [integral_eq_integral_Ioi_sphere hm hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : (0 : ℝ) < r := hr
  have hη : ∀ η : unitSphere m, ‖r • (η : E)‖ = r := fun η => by
    rw [norm_smul, norm_eq_of_mem_sphere η, mul_one, Real.norm_of_nonneg hr.le]
  simp only [hη, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [← integral_smul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  simp only [Complex.real_smul]
  push_cast; ring_nf

/-- **The Fourier transform of `(1 + |x|²)^β` in Bessel form** [BDeSS04b, p. 16]: for `2β + m < 0`, `ρ > 0` and
`ξ ∈ S^{m−1}`, `∫ e^{−i⟨x, ρξ⟩} (1 + |x|²)^β dx = (2π)^{m/2} ρ^{(1−m)/2} ∫₀^∞ (1 + r²)^β r^{(m−1)/2} J_{m/2−1}(rρ)
ρ^{1/2} r^{1/2} dr`. -/
theorem integral_cexp_mul_one_add_sq_rpow_bessel (hm : 0 < m) {β : ℝ} (hβ : 2 * β + m < 0) {ρ : ℝ} (hρ : 0 < ρ)
    (ξ : unitSphere m) :
    ∫ x : E, Complex.exp (-(Complex.I * ⟪x, ρ • (ξ : E)⟫)) * (((1 + ‖x‖ ^ 2) ^ β : ℝ) : ℂ) =
      (((2 * π) ^ ((m : ℝ) / 2) * ρ ^ ((1 - (m : ℝ)) / 2) * ∫ r in Ioi (0 : ℝ), (1 + r ^ 2) ^ β *
        r ^ (((m : ℝ) - 1) / 2) * besselJ ((m : ℝ) / 2 - 1) (r * ρ) * ρ ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
  rw [integral_cexp_mul_one_add_sq_rpow_polar hm hβ ρ ξ, Complex.ofReal_mul, ← integral_complex_ofReal,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : (0 : ℝ) < r := hr
  rw [integral_sphere_cexp_neg_inner hm ξ hr hρ, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have e1 : r ^ (m - 1) = r ^ (((m : ℝ) - 1) / 2) * r ^ (1 / 2 : ℝ) * r ^ ((m : ℝ) / 2 - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega), ← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1; push_cast; ring
  have e2 : (ρ ^ ((m : ℝ) / 2 - 1))⁻¹ = ρ ^ ((1 - (m : ℝ)) / 2) * ρ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_neg hρ.le, ← Real.rpow_add hρ]
    congr 1; ring
  have hp : 0 < r ^ ((m : ℝ) / 2 - 1) := Real.rpow_pos_of_pos hr _
  calc (1 + r ^ 2) ^ β * r ^ (m - 1) * ((2 * π) ^ ((m : ℝ) / 2) * besselJ ((m : ℝ) / 2 - 1) (r * ρ) /
        (r ^ ((m : ℝ) / 2 - 1) * ρ ^ ((m : ℝ) / 2 - 1)))
      = (2 * π) ^ ((m : ℝ) / 2) * (1 + r ^ 2) ^ β * besselJ ((m : ℝ) / 2 - 1) (r * ρ) *
          (r ^ (((m : ℝ) - 1) / 2) * r ^ (1 / 2 : ℝ)) * (r ^ ((m : ℝ) / 2 - 1) / r ^ ((m : ℝ) / 2 - 1)) *
          (ρ ^ ((m : ℝ) / 2 - 1))⁻¹ := by rw [e1]; ring
    _ = (2 * π) ^ ((m : ℝ) / 2) * (1 + r ^ 2) ^ β * besselJ ((m : ℝ) / 2 - 1) (r * ρ) *
          (r ^ (((m : ℝ) - 1) / 2) * r ^ (1 / 2 : ℝ)) * 1 * (ρ ^ ((1 - (m : ℝ)) / 2) * ρ ^ (1 / 2 : ℝ)) := by
        rw [div_self hp.ne', e2]
    _ = _ := by ring

/-- **The Fourier transform of the radial wavelets through that of the weight** [BDeSS04b, p. 16]: for `t > 0`,
`2(α + t) + m < 0` and `u ≠ 0`, `ψ̂_{t,m,α}(u) = (−1)^t (iu)^t 𝓕[(1 + |x|²)^{α+t}](u)`. -/
theorem cliffordHat_cliffordGegenbauerWavelet_radial_eq_weight (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : 2 * (α + t) + m < 0) {u : E} (hu : u ≠ 0) :
    cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) u =
      ((-1 : ℂ) ^ t * Complex.I ^ t * ∫ x : E, Complex.exp (-(Complex.I * ⟪x, u⟫)) *
        (((1 + ‖x‖ ^ 2) ^ (α + t) : ℝ) : ℂ)) • cliffordC m (ιₘ (WithLp.ofLp u) ^ t) := by
  rw [cliffordHat_cliffordGegenbauerWavelet_radial hm ht (by linarith) hu,
    integral_cexp_mul_one_add_sq_rpow (by omega) (by linarith) hu, ← mul_pow]
  congr 2
  · ring
  · push_cast; ring_nf

/-! ## Errata -/

/-- **[BDeSS04b, Proposition 3]**, p. 24, **as printed fails**: with the constant
`Γ((m − 1)/2) A_{m−1}/(2π^{(m−1)/2})` (`= 2` for `m = 3`), the identity is false at `m = 3`, `k = 1`,
`S₁ = x₁`, for every `ν` (`scalarPolynomialDiffOp_macdonald`). -/
theorem not_forall_scalarPolynomialDiffOp_macdonald_printed (ν : ℝ) :
    ¬ ∀ x : EuclideanPoint 3, x ≠ 0 →
      scalarPolynomialDiffOp (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ)
          (fun y => euclideanNorm y ^ (-ν) * macdonaldK ν (euclideanNorm y)) x =
        (-1) ^ 1 * Real.Gamma ((3 - 1) / 2) * sphereArea 3 / (2 * π ^ (((3 : ℝ) - 1) / 2)) *
          MvPolynomial.eval x (MvPolynomial.X 0) *
            (euclideanNorm x ^ (-ν - 1) * macdonaldK (ν + 1) (euclideanNorm x)) := by
  intro h
  set x : EuclideanPoint 3 := Pi.single 0 1 with hxdef
  have hx : x ≠ 0 := by
    intro h0; have := congrFun h0 0; simp [hxdef] at this
  have hS : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X _ _
  have hH : ScalarHarmonic (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) := by
    rw [ScalarHarmonic, scalarLaplacian_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [MvPolynomial.pderiv_X]
    by_cases h : i = 0
    · subst h; simp
    · simp [h]
  have h1 := h x hx
  rw [scalarPolynomialDiffOp_macdonald hS hH ν hx] at h1
  have hN : euclideanNorm x = 1 := by
    simp [euclideanNorm, euclideanNormSq, hxdef, Fin.sum_univ_three]
  have hev : MvPolynomial.eval x (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) = 1 := by simp [hxdef]
  have hK := macdonaldK_pos (ν + 1) one_pos
  rw [hN, hev, sphereArea_three, show ((3 : ℝ) - 1) / 2 = 1 by norm_num, Real.Gamma_one, Real.rpow_one] at h1
  push_cast at h1
  have hπ := Real.pi_pos
  field_simp at h1
  nlinarith


end CliffordAnalysis

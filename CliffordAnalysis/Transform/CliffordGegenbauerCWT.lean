/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordGegenbauerFourier

/-!
# The (generalized) Clifford–Gegenbauer continuous wavelet transform

[BDeSS04b, §§4.3, 5.3]: for `0 < t < (−2α − m + 1 − k)/2` the wavelet `ψ_{t,m,k,α}` read in `ℂ_m` is integrable
and square integrable (`integrable_cliffordGegenbauerWaveletC`); `ψ̂ ψ̂‾ = c(u)² uᵗ P_k P̄_k (−u)ᵗ`
(`cliffordHat_mul_dagger_cliffordGegenbauerWavelet`) is real valued exactly when `P_k P̄_k` is
(`exists_cliffordHat_mul_dagger_iff`), and then the wavelet is admissible
(`cliffordHatAdmissible_cliffordGegenbauerWavelet`): the Parseval formula and the isometry of the transform with
rotations hold (`cliffordSpinWaveletBracket_gegenbauerCWT`, `lintegral_norm_sq_gegenbauerCWT`) with
`C_{t,m,k,α} = ∫ |ψ̂|²/|u|ᵐ = (2π)^m 2^{2α+2t+2}/Γ(−α − t)² ∫₀^∞ K_{m/2+α+t+k}(r)² r^{−m−2α−1} dr
∫_{S^{m−1}} |P_k(ω)|² dS(ω)` (`gegenbauerAdmissibility_eq`), finite and positive.  For `k = 0` the wavelet is
`Spin(m)`-invariant and the transform without rotations satisfies the Parseval formula with
`C_{t,m,α} = A_{m−1}^{−1} ∫ ψ̂ ψ̂‾/|u|ᵐ = (2π)^m 2^{2α+2t+2}/Γ(−α − t)² ∫₀^∞ ρ^{−m−2α−1} K_{m/2+α+t}(ρ)² dρ`
(`cliffordWaveletBracket_gegenbauerRadialCWT`, `gegenbauerRadialAdmissibility_eq`).  The printed (7), `ψ̂ ψ̂‾` and
`C_{t,m,k,α}`, which carry the Funk–Hecke constant `A_{m−1}` for `A_{m−2}`, are refuted at `m = 3`.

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
local notation "𝔈" => euclideanCliffordCoordinateEquiv m
local notation "Spin" => spinGroup (euclideanQuadraticForm m)

/-! ## `L¹ ∩ L²` -/

/-- **The wavelets are `L¹ ∩ L²`-functions** [BDeSS04b, pp. 14, 23], for `2α + t + k + m < 0` (in particular for
`0 < t < (−2α − m + 1 − k)/2`). -/
theorem integrable_cliffordGegenbauerWaveletC {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) {t : ℕ} {α : ℝ} (h : 2 * α + t + k + m < 0) :
    Integrable (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) ∧
      MemLp (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) 2 := by
  have hα : α ≤ 0 := by
    have : (0 : ℝ) ≤ t + k + m := by positivity
    linarith
  have hR := realizeGrowth_vecPolyAct hP (p := gegenbauerVector ((m : ℝ) + 2 * k) (α + t) t)
    (natDegree_gegenbauerVector_le _ _ t)
  obtain ⟨C, hC⟩ := norm_gegenbauerWeight_smul_le hα hR
  have hψ : cliffordGegenbauerWavelet m P k t α =
      fun y => gegenbauerWeight α y • cliffordPolynomialRealize m
        (vecPolyAct (gegenbauerVector ((m : ℝ) + 2 * k) (α + t) t) P) y := by
    funext y; rw [cliffordGegenbauerWavelet, cliffordPolynomialRealize_vecPolyAct_gegenbauer]
  have hcont : Continuous fun y => 𝔈 (cliffordGegenbauerWavelet m P k t α y) := by
    rw [hψ]; exact ContDiff.continuous (cliffordSmooth_gegenbauerWeight_smul_realize _ _)
  have hb : ∀ y, ‖𝔈 (cliffordGegenbauerWavelet m P k t α y)‖ ≤ C * (1 + ‖y‖) ^ (2 * α + (t + k)) := by
    intro y; rw [hψ]; exact (hC y).1
  have hI := integrable_cliffordCFun_of_le hcont (by linarith) hb
  refine ⟨hI, (memLp_two_iff_integrable_sq_norm hI.aestronglyMeasurable).2 ?_⟩
  have hC0 : 0 ≤ C := by have h0 := (norm_nonneg _).trans (hb 0); simpa using h0
  set M := ‖cliffordCoordsC m‖ * C with hM
  have hbd : ∀ x : E, ‖cliffordCFun (cliffordGegenbauerWavelet m P k t α) x‖ ≤ M := fun x => by
    refine (norm_cliffordC_le _).trans ?_
    rw [hM]
    gcongr
    refine (hb _).trans ?_
    have h1 := one_le_one_add_norm (WithLp.ofLp x : EuclideanPoint m)
    calc C * (1 + ‖(WithLp.ofLp x : EuclideanPoint m)‖) ^ (2 * α + (t + k)) ≤ C * 1 := by
          gcongr; exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
      _ = C := mul_one C
  refine (hI.norm.const_mul M).mono' (hI.aestronglyMeasurable.norm.pow 2) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_two]
  exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _)

/-! ## `ψ̂ ψ̂†` and the admissibility condition -/

variable (m) in
/-- The real factor `c(u) = (2π)^{m/2} 2^{α+t+1}/Γ(−α − t) |u|^{−m/2−α−t−k} K_{m/2+α+t+k}(|u|)` of `ψ̂_{t,m,k,α}`. -/
def gegenbauerHatCoeff (k t : ℕ) (α r : ℝ) : ℝ :=
  (2 * π) ^ ((m : ℝ) / 2) * 2 ^ (α + t + 1) / Gamma (-α - t) * r ^ (-(m : ℝ) / 2 - α - t - k) *
    macdonaldK (m / 2 + α + t + k) r

theorem gegenbauerHatCoeff_pos {k t : ℕ} {α : ℝ} (htα : 0 < -α - t) {r : ℝ} (hr : 0 < r) :
    0 < gegenbauerHatCoeff m k t α r := by
  unfold gegenbauerHatCoeff
  have := Real.Gamma_pos_of_pos htα
  have := macdonaldK_pos (m / 2 + α + t + k) hr
  positivity

/-- `(uᵗ)‾ = (−u)ᵗ`. -/
theorem cliffordConj_ι_pow_eq_neg_pow (x : EuclideanPoint m) (t : ℕ) : cliffordConj (ιₘ x ^ t) = (-ιₘ x) ^ t := by
  rw [cliffordConj_pow, cliffordConj_ι]

/-- `ψ̂ = (−i)^{t+k} c(u) uᵗ P_k(u)`. -/
theorem cliffordHat_cliffordGegenbauerWavelet_eq (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2) {u : E} (hu : u ≠ 0) :
    cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) u =
      ((-Complex.I) ^ (t + k) * (gegenbauerHatCoeff m k t α ‖u‖ : ℂ)) •
        cliffordC m (ιₘ (WithLp.ofLp u) ^ t * cliffordPolynomialRealize m P (WithLp.ofLp u)) :=
  cliffordHat_cliffordGegenbauerWavelet hm hP hPm ht htα hu

/-- **`ψ̂ ψ̂†`** [BDeSS04b, p. 28], corrected (see `hat_mul_dagger_printed`): for `u ≠ 0`,
`ψ̂(u) ψ̂(u)‾ = c(u)² uᵗ P_k(u) (uᵗ P_k(u))‾ = c(u)² uᵗ P_k(u) P̄_k(u) (−u)ᵗ`. -/
theorem cliffordHat_mul_dagger_cliffordGegenbauerWavelet (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2) {u : E} (hu : u ≠ 0) :
    cliffordCoordMul (cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) u)
        (cliffordDagger m (cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) u)) =
      ((gegenbauerHatCoeff m k t α ‖u‖ ^ 2 : ℝ) : ℂ) • cliffordC m (ιₘ (WithLp.ofLp u) ^ t *
        (cliffordPolynomialRealize m P (WithLp.ofLp u) * cliffordConj (cliffordPolynomialRealize m P (WithLp.ofLp u))) *
          (-ιₘ (WithLp.ofLp u)) ^ t) := by
  rw [cliffordHat_cliffordGegenbauerWavelet_eq hm hP hPm ht htα hu, cliffordDagger_smul_cliffordC,
    cliffordCoordMul_smul_left, cliffordCoordMul_smul_right, cliffordCoordMul_cliffordC, smul_smul,
    Complex.mul_conj', cliffordConj_mul, cliffordConj_ι_pow_eq_neg_pow]
  have hz : ‖(-Complex.I) ^ (t + k) * (gegenbauerHatCoeff m k t α ‖u‖ : ℂ)‖ ^ 2 =
      gegenbauerHatCoeff m k t α ‖u‖ ^ 2 := by
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  rw [← Complex.ofReal_pow, hz]
  simp only [mul_assoc]

/-- `uᵗ A (−u)ᵗ` is real iff `A` is, for `u ≠ 0`. -/
theorem exists_ι_pow_mul_mul_neg_pow_iff {x : EuclideanPoint m} (hx : x ≠ 0) (t : ℕ) (A : EuclideanCliffordAlgebra m) :
    (∃ r : ℝ, ιₘ x ^ t * A * (-ιₘ x) ^ t = r • 1) ↔ ∃ r : ℝ, A = r • 1 := by
  have hN : 0 < euclideanNormSq x := euclideanNormSq_pos hx
  have h1 : (-ιₘ x) ^ t * ιₘ x ^ t = (euclideanNormSq x ^ t) • 1 := by
    rw [← cliffordConj_ι_pow_eq_neg_pow, cliffordConj_ι_pow_mul_ι_pow]
  have h2 : ιₘ x ^ t * (-ιₘ x) ^ t = (euclideanNormSq x ^ t) • 1 := by
    rw [((Commute.refl (ιₘ x)).neg_right.pow_pow t t).eq, h1]
  have hp : euclideanNormSq x ^ t ≠ 0 := pow_ne_zero _ hN.ne'
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r / euclideanNormSq x ^ t, ?_⟩
    have h : (-ιₘ x) ^ t * (ιₘ x ^ t * A * (-ιₘ x) ^ t) * ιₘ x ^ t = (-ιₘ x) ^ t * (r • 1) * ιₘ x ^ t := by
      rw [hr]
    rw [show (-ιₘ x) ^ t * (ιₘ x ^ t * A * (-ιₘ x) ^ t) * ιₘ x ^ t =
      ((-ιₘ x) ^ t * ιₘ x ^ t) * A * ((-ιₘ x) ^ t * ιₘ x ^ t) by noncomm_ring, h1, smul_mul_assoc, one_mul,
      mul_smul_comm, mul_one, smul_smul, mul_smul_comm, mul_one, smul_mul_assoc, h1, smul_smul] at h
    calc A = (1 / (euclideanNormSq x ^ t * euclideanNormSq x ^ t)) •
          ((euclideanNormSq x ^ t * euclideanNormSq x ^ t) • A) := by
          rw [smul_smul, one_div, inv_mul_cancel₀ (mul_ne_zero hp hp), one_smul]
      _ = _ := by rw [h, smul_smul]; congr 1; field_simp
  · rintro ⟨r, rfl⟩
    exact ⟨r * euclideanNormSq x ^ t, by rw [mul_smul_comm, mul_one, smul_mul_assoc, h2, smul_smul]⟩

/-- **The reality condition** [BDeSS04b, p. 28]: for `u ≠ 0`, `ψ̂(u) ψ̂(u)‾` is real valued iff `P_k(u) P̄_k(u)` is. -/
theorem exists_cliffordHat_mul_dagger_iff (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2) {u : E} (hu : u ≠ 0) :
    (∃ r : ℝ, cliffordCoordMul (cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) u)
        (cliffordDagger m (cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) u)) = (r : ℂ) • cliffordC m 1) ↔
      ∃ r : ℝ, cliffordPolynomialRealize m P (WithLp.ofLp u) * cliffordConj (cliffordPolynomialRealize m P (WithLp.ofLp u)) =
        r • 1 := by
  have hu' : (WithLp.ofLp u : EuclideanPoint m) ≠ 0 := by simpa using hu
  have hc := gegenbauerHatCoeff_pos (m := m) (k := k) (t := t) (α := α) (by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    linarith) (norm_pos_iff.2 hu)
  rw [cliffordHat_mul_dagger_cliffordGegenbauerWavelet hm hP hPm ht htα hu, ← exists_ι_pow_mul_mul_neg_pow_iff hu' t]
  have hc2 : gegenbauerHatCoeff m k t α ‖u‖ ^ 2 ≠ 0 := pow_ne_zero _ hc.ne'
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r / gegenbauerHatCoeff m k t α ‖u‖ ^ 2, cliffordC_injective ?_⟩
    rw [map_smul]
    have := congrArg (fun z => (((gegenbauerHatCoeff m k t α ‖u‖ ^ 2)⁻¹ : ℝ) : ℂ) • z) hr
    simp only [smul_smul] at this
    rw [show (((gegenbauerHatCoeff m k t α ‖u‖ ^ 2)⁻¹ : ℝ) : ℂ) * ((gegenbauerHatCoeff m k t α ‖u‖ ^ 2 : ℝ) : ℂ) = 1 by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hc2, Complex.ofReal_one], one_smul] at this
    rw [this, ← Complex.coe_smul]
    congr 1; push_cast; field_simp
  · rintro ⟨r, hr⟩
    refine ⟨gegenbauerHatCoeff m k t α ‖u‖ ^ 2 * r, ?_⟩
    rw [hr, map_smul, ← Complex.coe_smul, smul_smul]
    push_cast; ring_nf

/-! ## `|ψ̂|²` and the admissibility constant -/

/-- `|ψ̂_{t,m,k,α}(u)|² = c(u)² |u|^{2t} |P_k(u)|²` for `u ≠ 0`. -/
theorem norm_sq_cliffordHat_cliffordGegenbauerWavelet (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2) {u : E} (hu : u ≠ 0) :
    ‖cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) u‖ ^ 2 =
      gegenbauerHatCoeff m k t α ‖u‖ ^ 2 * ‖u‖ ^ (2 * t) *
        ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp u))‖ ^ 2 := by
  rw [cliffordHat_cliffordGegenbauerWavelet_eq hm hP hPm ht htα hu, norm_smul, mul_pow,
    norm_sq_cliffordC_ι_pow_mul, euclideanNormSq_ofLp, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow,
    one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← pow_mul, mul_assoc]

variable (m) in
/-- The radial factor `c(r)² r^{2t} r^{2k}/rᵐ` that dominates `|ψ̂(u)|²/|u|ᵐ`. -/
def gegenbauerRadialDensity (k t : ℕ) (α r : ℝ) : ℝ :=
  gegenbauerHatCoeff m k t α r ^ 2 * r ^ (2 * t) * r ^ (2 * k) / r ^ m

variable (m) in
/-- The constant `(2π)^m 2^{2α+2t+2}/Γ(−α − t)²` of the admissibility constant. -/
def gegenbauerAdmissibilityFactor (t : ℕ) (α : ℝ) : ℝ :=
  (2 * π) ^ m * 2 ^ (2 * α + 2 * t + 2) / Gamma (-α - t) ^ 2

theorem gegenbauerAdmissibilityFactor_pos {t : ℕ} {α : ℝ} (htα : 0 < -α - t) :
    0 < gegenbauerAdmissibilityFactor m t α := by
  unfold gegenbauerAdmissibilityFactor
  have := Real.Gamma_pos_of_pos htα
  positivity

/-- `r^{m−1} c(r)² r^{2t} r^{2k}/rᵐ = (2π)^m 2^{2α+2t+2}/Γ(−α − t)² r^{−m−2α−1} K_{m/2+α+t+k}(r)²`. -/
theorem rpow_mul_gegenbauerRadialDensity (hm : 0 < m) (k t : ℕ) (α : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ (m - 1) * gegenbauerRadialDensity m k t α r =
      gegenbauerAdmissibilityFactor m t α * (r ^ (-(m : ℝ) - 2 * α - 1) * macdonaldK (m / 2 + α + t + k) r ^ 2) := by
  have e1 : ((2 * π) ^ ((m : ℝ) / 2)) ^ 2 = (2 * π) ^ m := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), show (m : ℝ) / 2 * ((2 : ℕ) : ℝ) = m by
      push_cast; ring, Real.rpow_natCast]
  have e2 : ((2 : ℝ) ^ (α + t + 1)) ^ 2 = 2 ^ (2 * α + 2 * t + 2) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  have e3 : r ^ (m - 1) * ((r ^ (-(m : ℝ) / 2 - α - t - k)) ^ 2 * r ^ (2 * t) * r ^ (2 * k) / r ^ m) =
      r ^ (-(m : ℝ) - 2 * α - 1) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r (m - 1), ← Real.rpow_natCast r (2 * t),
      ← Real.rpow_natCast r (2 * k), ← Real.rpow_natCast r m, Nat.cast_sub (by omega)]
    simp only [Real.rpow_def_of_pos hr, ← Real.exp_add, ← Real.exp_sub]
    congr 1; push_cast; ring
  unfold gegenbauerRadialDensity gegenbauerHatCoeff gegenbauerAdmissibilityFactor
  rw [← e1, ← e2, ← e3]
  ring

theorem two_mul_abs_sub_one_lt {m k t : ℕ} (ht : 0 < t) {α : ℝ} (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2) :
    2 * |(m : ℝ) / 2 + α + t + k| - 1 < -(m : ℝ) - 2 * α - 1 := by
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have h : |(m : ℝ) / 2 + α + t + k| < (-(m : ℝ) - 2 * α) / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  linarith

/-- The radial factor is integrable on `ℝᵐ`. -/
theorem integrable_gegenbauerRadialDensity (hm : 0 < m) {k t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2) :
    Integrable fun u : E => gegenbauerRadialDensity m k t α ‖u‖ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine (integrable_fun_norm_addHaar (μ := (volume : Measure E))
    (f := gegenbauerRadialDensity m k t α)).2 ?_
  rw [finrank_euclideanSpace_fin]
  refine IntegrableOn.congr_fun ((integrableOn_rpow_mul_macdonaldK_sq (two_mul_abs_sub_one_lt ht htα)).const_mul
    (gegenbauerAdmissibilityFactor m t α)) (fun r hr => ?_) measurableSet_Ioi
  rw [smul_eq_mul, rpow_mul_gegenbauerRadialDensity hm k t α hr]

/-- `|ψ̂(u)|²/|u|ᵐ ≤ B c(u)² |u|^{2t+2k}/|u|ᵐ`. -/
theorem norm_sq_cliffordHat_cliffordGegenbauerWavelet_div_le (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2) :
    ∃ B, ∀ u : E, u ≠ 0 → ‖cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) u‖ ^ 2 / ‖u‖ ^ m ≤
      B * gegenbauerRadialDensity m k t α ‖u‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_realize_le_of_mem_homogeneous hP
  refine ⟨(‖cliffordCoordsC m‖ * C) ^ 2, fun u hu => ?_⟩
  have hr : 0 < ‖u‖ := norm_pos_iff.2 hu
  rw [norm_sq_cliffordHat_cliffordGegenbauerWavelet hm hP hPm ht htα hu]
  have hb : ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp u))‖ ^ 2 ≤
      (‖cliffordCoordsC m‖ * C) ^ 2 * ‖u‖ ^ (2 * k) := by
    rw [pow_mul', ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (norm_cliffordC_le _).trans ?_
    rw [mul_assoc]
    gcongr
    exact (hC _).trans (by gcongr; exact norm_ofLp_le u)
  unfold gegenbauerRadialDensity
  rw [mul_div_assoc', div_le_div_iff_of_pos_right (pow_pos hr m)]
  calc gegenbauerHatCoeff m k t α ‖u‖ ^ 2 * ‖u‖ ^ (2 * t) *
        ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp u))‖ ^ 2 ≤
      gegenbauerHatCoeff m k t α ‖u‖ ^ 2 * ‖u‖ ^ (2 * t) * ((‖cliffordCoordsC m‖ * C) ^ 2 * ‖u‖ ^ (2 * k)) := by
        gcongr
    _ = _ := by ring

/-- **The admissibility constant is finite** [BDeSS04b, p. 28]: `u ↦ |ψ̂_{t,m,k,α}(u)|²/|u|ᵐ` is integrable for
`0 < t < (−2α − m + 1 − k)/2`, `m ≥ 2`. -/
theorem integrable_norm_sq_cliffordHat_cliffordGegenbauerWavelet_div (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2) :
    Integrable fun u : E => ‖cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) u‖ ^ 2 / ‖u‖ ^ m := by
  have hm0 : 0 < m := by omega
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hint := (integrable_cliffordGegenbauerWaveletC hP (t := t) (α := α) (by
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith)).1
  have hcont := continuous_cliffordHat_of_integrable hint
  obtain ⟨B, hB⟩ := norm_sq_cliffordHat_cliffordGegenbauerWavelet_div_le hm hP hPm ht htα
  refine ((integrable_gegenbauerRadialDensity hm0 ht htα).const_mul B).mono'
    ((hcont.norm.pow 2).measurable.div (measurable_norm.pow_const m)).aestronglyMeasurable ?_
  filter_upwards [CliffordAnalysis.ae_ne_zero hm0] with u hu
  rw [Real.norm_of_nonneg (by positivity)]
  exact hB u hu

/-- **The generalized Clifford–Gegenbauer wavelets are admissible** [BDeSS04b, p. 28]: for
`0 < t < (−2α − m + 1 − k)/2`, `m ≥ 2` and `P_k P̄_k` real valued, `ψ_{t,m,k,α} ∈ L¹`, `ψ̂ ψ̂‾` is real valued and
`|ψ̂|²/|u|ᵐ` is integrable. -/
theorem cliffordHatAdmissible_cliffordGegenbauerWavelet (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2)
    (hPP : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize m P x * cliffordConj (cliffordPolynomialRealize m P x) = r • 1) :
    CliffordHatAdmissible (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) := by
  have hm0 : 0 < m := by omega
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hint := (integrable_cliffordGegenbauerWaveletC hP (t := t) (α := α) (by
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith)).1
  have hdiv := integrable_norm_sq_cliffordHat_cliffordGegenbauerWavelet_div hm hP hPm ht htα
  refine ⟨hint, fun u => ?_, hdiv⟩
  rcases eq_or_ne u 0 with rfl | hu
  · refine ⟨0, ?_⟩
    rw [cliffordHat_zero_eq_zero_of_integrable hm0 (continuous_cliffordHat_of_integrable hint).continuousAt hdiv]
    simp [cliffordCoordMul]
  · exact (exists_cliffordHat_mul_dagger_iff hm hP hPm ht htα hu).2 (hPP _)

variable (m) in
/-- **The admissibility constant** `C_{t,m,k,α} = ∫ |ψ̂_{t,m,k,α}(u)|²/|u|ᵐ dV(u)` [BDeSS04b, p. 28]. -/
def gegenbauerAdmissibility (P : CliffordPolynomial m) (k t : ℕ) (α : ℝ) : ℝ :=
  cliffordHatAdmissibility m (cliffordCFun (cliffordGegenbauerWavelet m P k t α))

/-- **The admissibility constant in spherical coordinates** [BDeSS04b, p. 28], corrected (see
`admissibility_printed`): `C_{t,m,k,α} = (2π)^m 2^{2α+2t+2}/Γ(−α − t)²
∫₀^∞ K_{m/2+α+t+k}(r)² r^{−m−2α−1} dr ∫_{S^{m−1}} |P_k(ω)|² dS(ω)`. -/
theorem gegenbauerAdmissibility_eq (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2) :
    gegenbauerAdmissibility m P k t α = gegenbauerAdmissibilityFactor m t α *
      (∫ r in Ioi (0 : ℝ), macdonaldK (m / 2 + α + t + k) r ^ 2 * r ^ (-(m : ℝ) - 2 * α - 1)) *
      ∫ ξ, ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (ξ : E)))‖ ^ 2 ∂sphereMeasure m := by
  have hm0 : 0 < m := by omega
  rw [gegenbauerAdmissibility, cliffordHatAdmissibility,
    integral_eq_integral_Ioi_sphere hm0 (integrable_norm_sq_cliffordHat_cliffordGegenbauerWavelet_div hm hP hPm ht htα)]
  set S := ∫ ξ, ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (ξ : E)))‖ ^ 2 ∂sphereMeasure m
  rw [mul_assoc, ← integral_mul_const, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : (0 : ℝ) < r := hr
  have hin : ∀ ξ : unitSphere m, ‖cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) (r • (ξ : E))‖ ^ 2 /
      ‖r • (ξ : E)‖ ^ m = gegenbauerRadialDensity m k t α r *
        ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (ξ : E)))‖ ^ 2 := fun ξ => by
    have hω : ‖(ξ : E)‖ = 1 := norm_eq_of_mem_sphere ξ
    have hn : ‖r • (ξ : E)‖ = r := by rw [norm_smul, hω, mul_one, Real.norm_of_nonneg hr.le]
    have hne : r • (ξ : E) ≠ 0 := by rw [← norm_pos_iff, hn]; exact hr
    rw [norm_sq_cliffordHat_cliffordGegenbauerWavelet hm hP hPm ht htα hne, hn, WithLp.ofLp_smul,
      cliffordPolynomialRealize_smul_of_mem_homogeneous hP, map_smul, norm_smul, mul_pow, Real.norm_eq_abs,
      abs_pow, abs_of_pos hr, ← pow_mul]
    unfold gegenbauerRadialDensity
    ring
  simp_rw [hin]
  rw [integral_const_mul, smul_eq_mul, ← mul_assoc, rpow_mul_gegenbauerRadialDensity hm0 k t α hr]
  ring

/-- **The admissibility constant is positive** for `P_k ≠ 0`. -/
theorem gegenbauerAdmissibility_pos (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2) (hP0 : ∃ x, cliffordPolynomialRealize m P x ≠ 0) :
    0 < gegenbauerAdmissibility m P k t α := by
  have hm0 : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  have hdiv := integrable_norm_sq_cliffordHat_cliffordGegenbauerWavelet_div hm hP hPm ht htα
  obtain ⟨x, hx⟩ := hP0
  have hcP : Continuous fun u : E => 𝔈 (cliffordPolynomialRealize m P (WithLp.ofLp u)) :=
    (cliffordPolynomialRealize_smooth P).continuous.comp (PiLp.continuous_ofLp 2 _)
  set U : Set E := {u | 𝔈 (cliffordPolynomialRealize m P (WithLp.ofLp u)) ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun hcP continuous_const
  have hU0 : (WithLp.toLp 2 x : E) ∈ U := by simpa [U] using hx
  have hpos : 0 < volume (U \ {0}) := by
    rw [measure_sdiff_null (measure_singleton 0)]; exact hU.measure_pos volume ⟨_, hU0⟩
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  refine (integral_pos_iff_support_of_nonneg (fun u => by positivity) hdiv).2 (hpos.trans_le (measure_mono ?_))
  rintro u ⟨huU, hu0⟩
  have hu : u ≠ 0 := hu0
  have hr : 0 < ‖u‖ := norm_pos_iff.2 hu
  rw [Function.mem_support, norm_sq_cliffordHat_cliffordGegenbauerWavelet hm hP hPm ht htα hu]
  have h1 := gegenbauerHatCoeff_pos (m := m) (k := k) (t := t) (α := α) (by linarith) hr
  have h2 : 0 < ‖cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp u))‖ := by
    rw [norm_pos_iff]
    intro h
    exact huU (by rw [cliffordC_injective (h.trans (map_zero _).symm), map_zero])
  positivity

/-! ## The generalized Clifford–Gegenbauer CWT -/

/-- `(ψ_{t,m,k,α}(x))‾ = (1 + |x|²)^α P̄_k(x) Ḡ_{t,m,k,α+t}(x)` [BDeSS04b, p. 27], in `ℂ_m`. -/
theorem cliffordDagger_cliffordGegenbauerWavelet (P : CliffordPolynomial m) (k t : ℕ) (α : ℝ) (x : E) :
    cliffordDagger m (cliffordCFun (cliffordGegenbauerWavelet m P k t α) x) =
      cliffordC m (gegenbauerWeight α (WithLp.ofLp x) • (cliffordConj (cliffordPolynomialRealize m P (WithLp.ofLp x)) *
        cliffordConj (cliffordGegenbauerVec m k (α + t) t (WithLp.ofLp x)))) := by
  rw [cliffordCFun_apply, cliffordDagger_cliffordC, cliffordGegenbauerWavelet, map_smul, cliffordConj_mul]

variable (m) in
/-- **The generalized Clifford–Gegenbauer CWT** [BDeSS04b, p. 27]:
`T_{t,m,k,α} f(a, b, s) = F_{t,m,k,α}(a, b, s) = ⟨ψ^{a,b,s}_{t,m,k,α}, f⟩`, the transform with rotations of
`Transform/CliffordWaveletRotation.lean` with the mother wavelet `ψ_{t,m,k,α}`. -/
def gegenbauerCWT (P : CliffordPolynomial m) (k t : ℕ) (α : ℝ) (f : E → V) (a : ℝ) (b : E) (s : Spin) : V :=
  cliffordSpinWaveletTransform (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) f a b s

/-- **The GCGCWT** [BDeSS04b, p. 27]: `F_{t,m,k,α}(a, b, s) = ∫ (ψ^{a,b,s}_{t,m,k,α}(x))† f(x) dV(x)`. -/
theorem gegenbauerCWT_eq (P : CliffordPolynomial m) (k t : ℕ) (α : ℝ) (f : E → V) (a : ℝ) (b : E) (s : Spin) :
    gegenbauerCWT m P k t α f a b s =
      ∫ x, cliffordPairingC m (cliffordSpinWaveletFamily (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) a b s x)
        (f x) := rfl

/-- **The continuous family of wavelets** [BDeSS04b, p. 26]:
`ψ^{a,b,s}_{t,m,k,α}(x) = a^{−m/2} s ψ_{t,m,k,α}(s̄(x − b)s/a) s̄`. -/
theorem gegenbauerWaveletFamily_apply (P : CliffordPolynomial m) (k t : ℕ) (α : ℝ) (a : ℝ) (b : E) (s : Spin)
    (x : E) :
    cliffordSpinWaveletFamily (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) a b s x =
      (a ^ (-(m : ℝ) / 2)) • cliffordSpinConj s
        (cliffordCFun (cliffordGegenbauerWavelet m P k t α) (a⁻¹ • (spinSandwich s).symm (x - b))) :=
  cliffordSpinWaveletFamily_apply _ a b s x

/-- **The GCGCWT as an inverse Fourier integral** [BDeSS04b, p. 26]: for Schwartz `f` and `a > 0`,
`F(a, b, s) = a^{m/2}(2π)^{−m} ∫ e^{i⟨b, ξ⟩} (s ψ̂(a s̄ξs) s̄)† f̂(ξ) dξ`. -/
theorem gegenbauerCWT_eq_integral_cexp {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    {t : ℕ} {α : ℝ} (h : 2 * α + t + k + m < 0) (f : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (b : E) (s : Spin) :
    gegenbauerCWT m P k t α f a b s = (a ^ ((m : ℝ) / 2) / (2 * π) ^ m : ℝ) •
      ∫ ξ, Complex.exp (Complex.I * ⟪b, ξ⟫) •
        cliffordSpinHatSymbol m (cliffordCFun (cliffordGegenbauerWavelet m P k t α)) f a s ξ :=
  cliffordSpinWaveletTransform_eq_integral_cexp (integrable_cliffordGegenbauerWaveletC hP h).1 f ha b s

/-- **The Parseval formula of the GCGCWT, unnormalized** [BDeSS04b, p. 27]: for
`0 < t < (−2α − m + 1 − k)/2`, `m ≥ 2`, `P_k P̄_k` real valued and Schwartz `f`, `g`,
`∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ F(a, b, s)† G(a, b, s) da/a^{m+1} dV(b) ds = C_{t,m,k,α} ∫ f† g`. -/
theorem integral_integral_gegenbauerCWT_pairing (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2)
    (hPP : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize m P x * cliffordConj (cliffordPolynomialRealize m P x) = r • 1)
    (f g : 𝓢(E, V)) :
    ∫ s, (∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) • cliffordPairingC m (gegenbauerCWT m P k t α f a b s)
        (gegenbauerCWT m P k t α g a b s)) ∂spinHaar m =
      gegenbauerAdmissibility m P k t α • ∫ x, cliffordPairingC m (f x) (g x) :=
  integral_integral_cliffordSpinWaveletTransform_pairing_of_integrable hm
    (cliffordHatAdmissible_cliffordGegenbauerWavelet hm hP hPm ht htα hPP) f g

/-- **The Parseval formula of the GCGCWT** [BDeSS04b, p. 27]: `[F_{t,m,k,α}, G_{t,m,k,α}] = ⟨f, g⟩` with
`[F, G] = C_{t,m,k,α}^{−1} ∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ F(a, b, s)† G(a, b, s) da/a^{m+1} dV(b) ds`, for Schwartz
signals, `P_k ≠ 0` and `P_k P̄_k` real valued. -/
theorem cliffordSpinWaveletBracket_gegenbauerCWT (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2) (hP0 : ∃ x, cliffordPolynomialRealize m P x ≠ 0)
    (hPP : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize m P x * cliffordConj (cliffordPolynomialRealize m P x) = r • 1)
    (f g : 𝓢(E, V)) :
    cliffordSpinWaveletBracket m (gegenbauerAdmissibility m P k t α) (gegenbauerCWT m P k t α f)
      (gegenbauerCWT m P k t α g) = ∫ x, cliffordPairingC m (f x) (g x) :=
  cliffordSpinWaveletBracket_eq_of_integrable hm (cliffordHatAdmissible_cliffordGegenbauerWavelet hm hP hPm ht htα hPP)
    (gegenbauerAdmissibility_pos hm hP hPm ht htα hP0).ne' f g

/-- **The GCGCWT is an isometry** [BDeSS04b, p. 27]: for Schwartz `f`,
`∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ |F_{t,m,k,α}(a, b, s)|² da/a^{m+1} dV(b) ds = C_{t,m,k,α} ∫ |f|²`. -/
theorem lintegral_norm_sq_gegenbauerCWT (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2)
    (hPP : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize m P x * cliffordConj (cliffordPolynomialRealize m P x) = r • 1)
    (f : 𝓢(E, V)) :
    ∫⁻ s, (∫⁻ b, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (m + 1))⁻¹ * ‖gegenbauerCWT m P k t α f a b s‖ ^ 2))
        ∂spinHaar m =
      ENNReal.ofReal (gegenbauerAdmissibility m P k t α * ∫ x, ‖f x‖ ^ 2) :=
  lintegral_norm_sq_cliffordSpinWaveletTransform_of_integrable hm
    (cliffordHatAdmissible_cliffordGegenbauerWavelet hm hP hPm ht htα hPP) f

/-- **`∫ ψ̂ ψ̂‾ dV(u)/|u|ᵐ = C`**: under the reality condition the admissibility integral of `ψ̂ ψ̂†` is the real
constant `∫ |ψ̂|²/|u|ᵐ`. -/
theorem integral_cliffordHat_mul_dagger_eq {ψ : E → V}
    (hi : ∀ u, ∃ r : ℝ, cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) =
      (r : ℂ) • cliffordC m 1) :
    ∫ u : E, (‖u‖ ^ m)⁻¹ • cliffordCoordMul (cliffordHat ψ u) (cliffordDagger m (cliffordHat ψ u)) =
      (cliffordHatAdmissibility m ψ : ℂ) • cliffordC m 1 := by
  simp_rw [cliffordCoordMul_dagger_eq_norm_sq_smul (hi _), ← Complex.coe_smul, smul_smul]
  rw [integral_smul_const, cliffordHatAdmissibility, ← integral_complex_ofReal]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  push_cast; ring

/-! ## The radial Clifford–Gegenbauer CWT -/

theorem aeval_ι_spinSandwich (p : ℝ[X]) (s : Spin) (x : E) :
    aeval (ιₘ (WithLp.ofLp (spinSandwich s x))) p =
      (s : EuclideanCliffordAlgebra m) * aeval (ιₘ (WithLp.ofLp x)) p * star (s : EuclideanCliffordAlgebra m) := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := star_mul_pow_mul (star s) (ιₘ (WithLp.ofLp x)) j
  rw [spinGroup.coe_star, star_star] at h
  rw [mul_smul_comm, smul_mul_assoc, ← h]
  congr 2
  exact euclideanVec_spinSandwich s x

/-- `ψ_{t,m,α}(s x s̄) = s ψ_{t,m,α}(x) s̄`. -/
theorem cliffordGegenbauerWavelet_radial_spinSandwich (t : ℕ) (α : ℝ) (s : Spin) (x : E) :
    cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α (WithLp.ofLp (spinSandwich s x)) =
      (s : EuclideanCliffordAlgebra m) * cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α
        (WithLp.ofLp x) * star (s : EuclideanCliffordAlgebra m) := by
  simp only [cliffordGegenbauerWavelet, cliffordPolynomialRealize_ofClifford_one, mul_one, gegenbauerWeight,
    euclideanNormSq_spinSandwich, cliffordGegenbauerVec, aeval_ι_spinSandwich, mul_smul_comm, smul_mul_assoc]

/-- **The radial Clifford–Gegenbauer wavelets are `Spin(m)`-invariant**: `s ψ_{t,m,α}(s̄ x s) s̄ = ψ_{t,m,α}(x)`. -/
theorem cliffordSpinRotate_cliffordGegenbauerWavelet_radial (t : ℕ) (α : ℝ) (s : Spin) :
    cliffordSpinRotate s (cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) =
      cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α) := by
  funext y
  rw [cliffordSpinRotate, cliffordCFun_apply, cliffordSpinConj_cliffordC, cliffordCFun_apply]
  congr 1
  obtain ⟨x, rfl⟩ : ∃ x, y = spinSandwich s x := ⟨(spinSandwich s).symm y, by simp⟩
  rw [LinearIsometryEquiv.symm_apply_apply, cliffordGegenbauerWavelet_radial_spinSandwich]

variable (m) in
/-- **The Clifford–Gegenbauer CWT** [BDeSS04b, p. 17]: `T_{t,m,α} f(a, b) = F_{t,m,α}(a, b) = ⟨ψ^{a,b}_{t,m,α}, f⟩`
with `ψ^{a,b}_{t,m,α}(x) = a^{−m/2} ψ_{t,m,α}((x − b)/a)`. -/
def gegenbauerRadialCWT (t : ℕ) (α : ℝ) (f : E → V) (a : ℝ) (b : E) : V :=
  cliffordWaveletTransform (cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) f a b

/-- **The CGCWT** [BDeSS04b, p. 17]: `F_{t,m,α}(a, b) = a^{−m/2} ∫ (ψ_{t,m,α}((x − b)/a))† f(x) dV(x)`. -/
theorem gegenbauerRadialCWT_eq (t : ℕ) (α : ℝ) (f : E → V) (a : ℝ) (b : E) :
    gegenbauerRadialCWT m t α f a b = ∫ x, cliffordPairingC m ((a ^ (-(m : ℝ) / 2)) •
      cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α) (a⁻¹ • (x - b))) (f x) := rfl

/-- The transform with rotations of the radial wavelet does not depend on `s`. -/
theorem gegenbauerCWT_radial (t : ℕ) (α : ℝ) (f : E → V) (a : ℝ) (b : E) (s : Spin) :
    gegenbauerCWT m (CliffordPolynomial.ofClifford 1) 0 t α f a b s = gegenbauerRadialCWT m t α f a b := by
  rw [gegenbauerCWT, cliffordSpinWaveletTransform, cliffordSpinRotate_cliffordGegenbauerWavelet_radial]
  rfl

theorem norm_cliffordC_one_sq : ‖cliffordC m 1‖ ^ 2 = 1 := by
  rw [norm_cliffordC_sq, cliffordConj_one, mul_one, cliffordScalarCoord_one]

theorem exists_realize_one_mul_conj (x : EuclideanPoint m) :
    ∃ r : ℝ, cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) x *
      cliffordConj (cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) x) = r • 1 :=
  ⟨1, by rw [cliffordPolynomialRealize_ofClifford_one, cliffordConj_one, mul_one, one_smul]⟩

variable (m) in
/-- **The admissibility constant of the CGCWT** [BDeSS04b, p. 17]:
`C_{t,m,α} = A_{m−1}^{−1} ∫ |ψ̂_{t,m,α}(u)|²/|u|ᵐ dV(u)`. -/
def gegenbauerRadialAdmissibility (t : ℕ) (α : ℝ) : ℝ :=
  (sphereArea m)⁻¹ * gegenbauerAdmissibility m (CliffordPolynomial.ofClifford 1) 0 t α

/-- **`C_{t,m,α} = A_{m−1}^{−1} ∫ ψ̂ ψ̂‾ dV(u)/|u|ᵐ`** [BDeSS04b, p. 17], a real multiple of `1`. -/
theorem gegenbauerRadialAdmissibility_eq_integral (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1) / 2) :
    (gegenbauerRadialAdmissibility m t α : ℂ) • cliffordC m 1 = ((sphereArea m)⁻¹ : ℝ) •
      ∫ u : E, (‖u‖ ^ m)⁻¹ • cliffordCoordMul
        (cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) u)
        (cliffordDagger m (cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α)) u)) := by
  rw [integral_cliffordHat_mul_dagger_eq (cliffordHatAdmissible_cliffordGegenbauerWavelet hm
    ofClifford_one_mem_homogeneousCliffordSubmodule polynomialMonogenic_ofClifford_one ht (by push_cast; linarith)
    exists_realize_one_mul_conj).real, ← Complex.coe_smul, smul_smul, gegenbauerRadialAdmissibility,
    gegenbauerAdmissibility]
  push_cast; rfl

/-- **The admissibility constant of the CGCWT in spherical coordinates** [BDeSS04b, p. 17]:
`C_{t,m,α} = (2π)^m 2^{2α+2t+2}/Γ(−α − t)² ∫₀^∞ ρ^{−m−2α−1} K_{m/2+α+t}(ρ)² dρ`. -/
theorem gegenbauerRadialAdmissibility_eq (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1) / 2) :
    gegenbauerRadialAdmissibility m t α = (2 * π) ^ m * 2 ^ (2 * α + 2 * t + 2) / Gamma (-α - t) ^ 2 *
      ∫ ρ in Ioi (0 : ℝ), ρ ^ (-(m : ℝ) - 2 * α - 1) * macdonaldK (m / 2 + α + t) ρ ^ 2 := by
  have hA := sphereArea_pos (n := m) (by omega)
  rw [gegenbauerRadialAdmissibility, gegenbauerAdmissibility_eq hm ofClifford_one_mem_homogeneousCliffordSubmodule
    polynomialMonogenic_ofClifford_one ht (by push_cast; linarith)]
  simp only [cliffordPolynomialRealize_ofClifford_one, norm_cliffordC_one_sq, integral_const, smul_eq_mul, mul_one,
    Nat.cast_zero, add_zero]
  rw [show (sphereMeasure m).real univ = sphereArea m from rfl, gegenbauerAdmissibilityFactor]
  rw [show (∫ r in Ioi (0 : ℝ), macdonaldK (m / 2 + α + t) r ^ 2 * r ^ (-(m : ℝ) - 2 * α - 1)) =
    ∫ ρ in Ioi (0 : ℝ), ρ ^ (-(m : ℝ) - 2 * α - 1) * macdonaldK (m / 2 + α + t) ρ ^ 2 from
    integral_congr_ae (Eventually.of_forall fun r => mul_comm _ _)]
  field_simp

/-- **The admissibility constant of the CGCWT** [BDeSS04b, p. 17]:
`C_{t,m,α} = (2π)^m 2^{2α+2t+2}/(A_{m−1} Γ(−α − t)²) ∫ |u|^{−m−2α} K_{m/2+α+t}(|u|)²/|u|ᵐ dV(u)`. -/
theorem gegenbauerRadialAdmissibility_eq_integral_norm (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1) / 2) :
    gegenbauerRadialAdmissibility m t α = (2 * π) ^ m * 2 ^ (2 * α + 2 * t + 2) / (sphereArea m * Gamma (-α - t) ^ 2) *
      ∫ u : E, ‖u‖ ^ (-(m : ℝ) - 2 * α) * macdonaldK (m / 2 + α + t) ‖u‖ ^ 2 / ‖u‖ ^ m := by
  have hm0 : 0 < m := by omega
  have hA := sphereArea_pos (n := m) hm0
  rw [gegenbauerRadialAdmissibility_eq hm ht htα, integral_norm_eq_sphereArea_mul hm0
    (fun ρ => ρ ^ (-(m : ℝ) - 2 * α) * macdonaldK (m / 2 + α + t) ρ ^ 2 / ρ ^ m)]
  have hI : (∫ ρ in Ioi (0 : ℝ), ρ ^ (m - 1) * (ρ ^ (-(m : ℝ) - 2 * α) * macdonaldK (m / 2 + α + t) ρ ^ 2 / ρ ^ m)) =
      ∫ ρ in Ioi (0 : ℝ), ρ ^ (-(m : ℝ) - 2 * α - 1) * macdonaldK (m / 2 + α + t) ρ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
    have hρ : (0 : ℝ) < ρ := hρ
    have e : ρ ^ (m - 1) * ρ ^ (-(m : ℝ) - 2 * α) / ρ ^ m = ρ ^ (-(m : ℝ) - 2 * α - 1) := by
      rw [← Real.rpow_natCast ρ (m - 1), ← Real.rpow_natCast ρ m, Nat.cast_sub (by omega)]
      simp only [Real.rpow_def_of_pos hρ, ← Real.exp_add, ← Real.exp_sub]
      congr 1; push_cast; ring
    rw [← e]; ring
  rw [hI]
  field_simp

/-- **The Parseval formula of the CGCWT** [BDeSS04b, p. 17]: `[F_{t,m,α}, G_{t,m,α}] = ⟨f, g⟩` for Schwartz
signals, with `[F, G] = C_{t,m,α}^{−1} ∫_{ℝᵐ} ∫₀^∞ F(a, b)† G(a, b) da/a^{m+1} dV(b)` and
`C_{t,m,α} = A_{m−1}^{−1} ∫ ψ̂ ψ̂‾ dV(u)/|u|ᵐ`. -/
theorem cliffordWaveletBracket_gegenbauerRadialCWT (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - m + 1) / 2) (f g : 𝓢(E, V)) :
    cliffordWaveletBracket (gegenbauerRadialAdmissibility m t α) (gegenbauerRadialCWT m t α f)
      (gegenbauerRadialCWT m t α g) = ∫ x, cliffordPairingC m (f x) (g x) := by
  have hm0 : 0 < m := by omega
  have hA := sphereArea_pos (n := m) hm0
  have htα' : (t : ℝ) < (-2 * α - m + 1 - ((0 : ℕ) : ℝ)) / 2 := by push_cast; linarith
  have hC := gegenbauerAdmissibility_pos hm ofClifford_one_mem_homogeneousCliffordSubmodule polynomialMonogenic_ofClifford_one ht
    htα' ⟨0, by rw [cliffordPolynomialRealize_ofClifford_one]; exact one_ne_zero⟩
  have h := integral_integral_gegenbauerCWT_pairing hm ofClifford_one_mem_homogeneousCliffordSubmodule
    polynomialMonogenic_ofClifford_one ht htα' exists_realize_one_mul_conj f g
  simp_rw [gegenbauerCWT_radial] at h
  rw [integral_const, spinHaar_real_univ_eq, show (sphereMeasure m).real univ = sphereArea m from rfl] at h
  rw [cliffordWaveletBracket, gegenbauerRadialAdmissibility]
  set X := ∫ b, ∫ a in Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) •
    cliffordPairingC m (gegenbauerRadialCWT m t α f a b) (gegenbauerRadialCWT m t α g a b)
  have hX : X = ((sphereArea m)⁻¹ * gegenbauerAdmissibility m (CliffordPolynomial.ofClifford 1) 0 t α) •
      ∫ x, cliffordPairingC m (f x) (g x) := by
    rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ hA.ne', one_smul]
  rw [hX, smul_smul, inv_mul_cancel₀ (mul_pos (inv_pos.2 hA) hC).ne', one_smul]

/-! ## Printed forms -/

/-- **The printed admissibility constant of the GCGCWT fails** [BDeSS04b, p. 28]: with
`π 2^{2α+2t+m} (Γ((m − 1)/2) A_{m−1}/Γ(−α − t))²` for `(2π)^m 2^{2α+2t+2}/Γ(−α − t)²` (the Funk–Hecke constant
`A_{m−1}` for `A_{m−2}` carried along), the spherical form of `C_{t,m,k,α}` is false at `m = 3` for every admissible
`t`, `α` and `P_k ≠ 0`: the printed value is four times the constant. -/
theorem gegenbauerAdmissibility_ne_printed {k : ℕ} {P : CliffordPolynomial 3}
    (hP : P ∈ homogeneousCliffordSubmodule 3 k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - 3 + 1 - k) / 2) (hP0 : ∃ x, cliffordPolynomialRealize 3 P x ≠ 0) :
    gegenbauerAdmissibility 3 P k t α ≠ π * 2 ^ (2 * α + 2 * t + 3) *
      (Gamma ((3 - 1) / 2) * sphereArea 3 / Gamma (-α - t)) ^ 2 *
      (∫ r in Ioi (0 : ℝ), macdonaldK (3 / 2 + α + t + k) r ^ 2 * r ^ (-(3 : ℝ) - 2 * α - 1)) *
      ∫ ξ, ‖cliffordC 3 (cliffordPolynomialRealize 3 P (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin 3))))‖ ^ 2
        ∂sphereMeasure 3 := by
  intro h
  have hpos := gegenbauerAdmissibility_pos (m := 3) (by norm_num) hP hPm ht (by exact_mod_cast htα) hP0
  have hc := gegenbauerAdmissibility_eq (m := 3) (by norm_num) hP hPm ht (by exact_mod_cast htα)
  simp only [Nat.cast_ofNat] at hc hpos
  rw [hc, gegenbauerAdmissibilityFactor, sphereArea_three, show (3 - 1 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one,
    show (2 : ℝ) ^ (2 * α + 2 * t + 3) = 2 * 2 ^ (2 * α + 2 * t + 2) by
      rw [show 2 * α + 2 * t + 3 = (2 * α + 2 * t + 2) + 1 by ring, Real.rpow_add_one two_ne_zero]; ring] at h
  rw [hc] at hpos
  set R := ∫ r in Ioi (0 : ℝ), macdonaldK (3 / 2 + α + t + k) r ^ 2 * r ^ (-(3 : ℝ) - 2 * α - 1)
  set S := ∫ ξ, ‖cliffordC 3 (cliffordPolynomialRealize 3 P (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin 3))))‖ ^ 2
    ∂sphereMeasure 3
  have hΓ : Gamma (-α - t) ≠ 0 := (Real.Gamma_pos_of_pos (by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith)).ne'
  have hz : 3 * ((2 * π) ^ 3 * 2 ^ (2 * α + 2 * t + 2) / Gamma (-α - t) ^ 2 * R * S) = 0 := by
    linear_combination (-1 : ℝ) * h
  rw [gegenbauerAdmissibilityFactor] at hpos
  linarith

/-- `uᵗ A (−u)ᵗ ≠ 0` for `u ≠ 0` and `A ≠ 0`. -/
theorem ι_pow_mul_mul_neg_pow_ne_zero {x : EuclideanPoint m} (hx : x ≠ 0) (t : ℕ) {A : EuclideanCliffordAlgebra m}
    (hA : A ≠ 0) : ιₘ x ^ t * A * (-ιₘ x) ^ t ≠ 0 := by
  intro h
  have hN : 0 < euclideanNormSq x := euclideanNormSq_pos hx
  have h1 : (-ιₘ x) ^ t * ιₘ x ^ t = (euclideanNormSq x ^ t) • 1 := by
    rw [← cliffordConj_ι_pow_eq_neg_pow, cliffordConj_ι_pow_mul_ι_pow]
  have h2 : (-ιₘ x) ^ t * (ιₘ x ^ t * A * (-ιₘ x) ^ t) * ιₘ x ^ t =
      (euclideanNormSq x ^ t * euclideanNormSq x ^ t) • A := by
    rw [show (-ιₘ x) ^ t * (ιₘ x ^ t * A * (-ιₘ x) ^ t) * ιₘ x ^ t =
      ((-ιₘ x) ^ t * ιₘ x ^ t) * A * ((-ιₘ x) ^ t * ιₘ x ^ t) by noncomm_ring, h1, smul_mul_assoc, one_mul,
      mul_smul_comm, mul_one, smul_smul]
  rw [h, mul_zero, zero_mul] at h2
  exact hA ((smul_eq_zero.1 h2.symm).resolve_left (mul_ne_zero (pow_ne_zero _ hN.ne') (pow_ne_zero _ hN.ne')))

/-- `a ā ≠ 0` for `a ≠ 0`: its scalar part is `|ā|²`. -/
theorem mul_cliffordConj_ne_zero {a : EuclideanCliffordAlgebra m} (ha : a ≠ 0) : a * cliffordConj a ≠ 0 := by
  intro h
  have h1 := norm_cliffordC_sq (cliffordConj a)
  rw [cliffordConj_cliffordConj, h, map_zero] at h1
  have hc : cliffordConj a ≠ 0 := fun h0 => ha (by rw [← cliffordConj_cliffordConj a, h0, map_zero])
  exact hc (cliffordC_injective (by rw [map_zero]; exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)))

/-- The printed constant of `ψ̂ ψ̂‾` at `m = 3` is four times `c(r)²`. -/
theorem printed_hat_mul_dagger_coeff_eq {k t : ℕ} {α r : ℝ} (hr : 0 < r) :
    π * 2 ^ (2 * α + 2 * t + 3) * (Gamma ((3 - 1) / 2) * sphereArea 3 / Gamma (-α - t)) ^ 2 *
      macdonaldK (3 / 2 + α + t + k) r ^ 2 * r ^ (-(3 : ℝ) - 2 * α - 2 * t - 2 * k) =
      4 * gegenbauerHatCoeff 3 k t α r ^ 2 := by
  have e1 : ((2 * π) ^ ((3 : ℝ) / 2)) ^ 2 = (2 * π) ^ 3 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), show (3 : ℝ) / 2 * ((2 : ℕ) : ℝ) = (3 : ℕ) by
      push_cast; ring, Real.rpow_natCast]
  have e2 : ((2 : ℝ) ^ (α + t + 1)) ^ 2 = 2 ^ (2 * α + 2 * t + 2) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  have e3 : (r ^ (-(3 : ℝ) / 2 - α - t - k)) ^ 2 = r ^ (-(3 : ℝ) - 2 * α - 2 * t - 2 * k) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr.le]
    congr 1; push_cast; ring
  have e4 : (2 : ℝ) ^ (2 * α + 2 * t + 3) = 2 * 2 ^ (2 * α + 2 * t + 2) := by
    rw [show 2 * α + 2 * t + 3 = (2 * α + 2 * t + 2) + 1 by ring, Real.rpow_add_one two_ne_zero]; ring
  have hc : gegenbauerHatCoeff 3 k t α r ^ 2 = ((2 * π) ^ ((3 : ℝ) / 2)) ^ 2 * ((2 : ℝ) ^ (α + t + 1)) ^ 2 /
      Gamma (-α - t) ^ 2 * (r ^ (-(3 : ℝ) / 2 - α - t - k)) ^ 2 * macdonaldK (3 / 2 + α + t + k) r ^ 2 := by
    unfold gegenbauerHatCoeff; push_cast; ring
  rw [hc, e1, e2, e3, e4, sphereArea_three, show ((3 : ℝ) - 1) / 2 = 1 by norm_num, Real.Gamma_one]
  ring

/-- **The printed `ψ̂ ψ̂‾` fails** [BDeSS04b, p. 28]: with `π 2^{2α+2t+m} (Γ((m − 1)/2) A_{m−1}/Γ(−α − t))²` for
`(2π)^m 2^{2α+2t+2}/Γ(−α − t)²` (`cliffordHat_mul_dagger_cliffordGegenbauerWavelet`), the display is false at `m = 3`
at every `u ≠ 0` with `P_k(u) ≠ 0`. -/
theorem cliffordHat_mul_dagger_cliffordGegenbauerWavelet_ne_printed {k : ℕ} {P : CliffordPolynomial 3}
    (hP : P ∈ homogeneousCliffordSubmodule 3 k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - 3 + 1 - k) / 2) {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0)
    (hPu : cliffordPolynomialRealize 3 P (WithLp.ofLp u) ≠ 0) :
    cliffordCoordMul (cliffordHat (cliffordCFun (cliffordGegenbauerWavelet 3 P k t α)) u)
        (cliffordDagger 3 (cliffordHat (cliffordCFun (cliffordGegenbauerWavelet 3 P k t α)) u)) ≠
      ((π * 2 ^ (2 * α + 2 * t + 3) * (Gamma ((3 - 1) / 2) * sphereArea 3 / Gamma (-α - t)) ^ 2 *
        macdonaldK (3 / 2 + α + t + k) ‖u‖ ^ 2 * ‖u‖ ^ (-(3 : ℝ) - 2 * α - 2 * t - 2 * k) : ℝ) : ℂ) •
        cliffordC 3 (CliffordAlgebra.ι (euclideanQuadraticForm 3) (WithLp.ofLp u) ^ t *
          (cliffordPolynomialRealize 3 P (WithLp.ofLp u) * cliffordConj (cliffordPolynomialRealize 3 P (WithLp.ofLp u))) *
          (-CliffordAlgebra.ι (euclideanQuadraticForm 3) (WithLp.ofLp u)) ^ t) := by
  intro h
  have hr : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hu' : (WithLp.ofLp u : EuclideanPoint 3) ≠ 0 := by simpa using hu
  rw [cliffordHat_mul_dagger_cliffordGegenbauerWavelet (m := 3) (by norm_num) hP hPm ht (by exact_mod_cast htα) hu,
    printed_hat_mul_dagger_coeff_eq hr] at h
  have hX : cliffordC 3 (CliffordAlgebra.ι (euclideanQuadraticForm 3) (WithLp.ofLp u) ^ t *
      (cliffordPolynomialRealize 3 P (WithLp.ofLp u) * cliffordConj (cliffordPolynomialRealize 3 P (WithLp.ofLp u))) *
      (-CliffordAlgebra.ι (euclideanQuadraticForm 3) (WithLp.ofLp u)) ^ t) ≠ 0 := by
    rw [Ne, ← map_zero (cliffordC 3)]
    exact fun h0 => ι_pow_mul_mul_neg_pow_ne_zero hu' t (mul_cliffordConj_ne_zero hPu) (cliffordC_injective h0)
  have hc := gegenbauerHatCoeff_pos (m := 3) (k := k) (t := t) (α := α) (by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith) hr
  have h2 := sub_eq_zero.2 h
  rw [← sub_smul, smul_eq_zero] at h2
  rcases h2 with h2 | h2
  · have h3 : gegenbauerHatCoeff 3 k t α ‖u‖ ^ 2 - 4 * gegenbauerHatCoeff 3 k t α ‖u‖ ^ 2 = 0 := by
      exact_mod_cast h2
    nlinarith
  · exact hX h2

/-- The printed constant of `ψ̂` at `m = 3` is twice `c(r)`. -/
theorem printed_hat_coeff_eq (k t : ℕ) (α r : ℝ) :
    √π * 2 ^ (α + t + 3 / 2) * Gamma ((3 - 1) / 2) * sphereArea 3 / Gamma (-α - t) *
      r ^ (-(3 : ℝ) / 2 - α - t - k) * macdonaldK (3 / 2 + α + t + k) r = 2 * gegenbauerHatCoeff 3 k t α r := by
  have h := two_rpow_mul_sqrt_pi_mul_four_pi (α + t)
  unfold gegenbauerHatCoeff
  rw [sphereArea_three, show ((3 : ℝ) - 1) / 2 = 1 by norm_num, Real.Gamma_one]
  push_cast
  rw [show √π * 2 ^ (α + t + 3 / 2) * 1 * (4 * π) = 2 ^ (α + t + 3 / 2) * √π * (4 * π) by ring, h]
  ring

/-- **The printed Fourier transform (7) of the generalized Clifford–Gegenbauer wavelets fails** [BDeSS04b, p. 26]:
with `√π 2^{α+t+m/2} Γ((m − 1)/2) A_{m−1}` for `(2π)^{m/2} 2^{α+t+1}` (`cliffordHat_cliffordGegenbauerWavelet`), the
display is false at `m = 3` at every `u ≠ 0` with `P_k(u) ≠ 0`: the printed value is twice `ψ̂(u)`. -/
theorem cliffordHat_cliffordGegenbauerWavelet_ne_printed {k : ℕ} {P : CliffordPolynomial 3}
    (hP : P ∈ homogeneousCliffordSubmodule 3 k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {α : ℝ}
    (htα : (t : ℝ) < (-2 * α - 3 + 1 - k) / 2) {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0)
    (hPu : cliffordPolynomialRealize 3 P (WithLp.ofLp u) ≠ 0) :
    cliffordHat (cliffordCFun (cliffordGegenbauerWavelet 3 P k t α)) u ≠
      ((-Complex.I) ^ (t + k) * ((√π * 2 ^ (α + t + 3 / 2) * Gamma ((3 - 1) / 2) * sphereArea 3 / Gamma (-α - t) *
        ‖u‖ ^ (-(3 : ℝ) / 2 - α - t - k) * macdonaldK (3 / 2 + α + t + k) ‖u‖ : ℝ) : ℂ)) •
        cliffordC 3 (CliffordAlgebra.ι (euclideanQuadraticForm 3) (WithLp.ofLp u) ^ t *
          cliffordPolynomialRealize 3 P (WithLp.ofLp u)) := by
  intro h
  have hr : 0 < ‖u‖ := norm_pos_iff.2 hu
  rw [cliffordHat_cliffordGegenbauerWavelet_eq (m := 3) (by norm_num) hP hPm ht (by exact_mod_cast htα) hu,
    printed_hat_coeff_eq] at h
  have hX : cliffordC 3 (CliffordAlgebra.ι (euclideanQuadraticForm 3) (WithLp.ofLp u) ^ t *
      cliffordPolynomialRealize 3 P (WithLp.ofLp u)) ≠ 0 := by
    intro h0
    have h1 := norm_sq_cliffordC_ι_pow_mul (WithLp.ofLp u) t (cliffordPolynomialRealize 3 P (WithLp.ofLp u))
    rw [h0, norm_zero, euclideanNormSq_ofLp] at h1
    have h2 : 0 < ‖cliffordC 3 (cliffordPolynomialRealize 3 P (WithLp.ofLp u))‖ := by
      rw [norm_pos_iff, Ne, ← map_zero (cliffordC 3)]
      exact fun h3 => hPu (cliffordC_injective h3)
    have : 0 < (‖u‖ ^ 2) ^ t * ‖cliffordC 3 (cliffordPolynomialRealize 3 P (WithLp.ofLp u))‖ ^ 2 := by positivity
    rw [← h1] at this
    norm_num at this
  have hc := gegenbauerHatCoeff_pos (m := 3) (k := k) (t := t) (α := α) (by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith) hr
  have h2 := sub_eq_zero.2 h
  rw [← sub_smul, smul_eq_zero] at h2
  rcases h2 with h2 | h2
  · rw [← mul_sub, mul_eq_zero] at h2
    rcases h2 with h2 | h2
    · exact pow_ne_zero _ (neg_ne_zero.2 Complex.I_ne_zero) h2
    · have h3 : gegenbauerHatCoeff 3 k t α ‖u‖ - 2 * gegenbauerHatCoeff 3 k t α ‖u‖ = 0 := by exact_mod_cast h2
      linarith
  · exact hX h2

end CliffordAnalysis

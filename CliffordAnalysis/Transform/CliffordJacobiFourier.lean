/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordJacobiWavelet

/-!
# The Fourier transform of the Clifford–Jacobi wavelets

[BDeSS06d, (4.1)] and Lemma 6.1 of its preprint: with `f̂(u) = ∫ e^{−i⟨x, u⟩} f(x) dx` (`cliffordHat`),
`0 < t < (−2β − m − k)/2`, `m ≥ 2`, `u ≠ 0`, `ν = m/2 + β + t + k`,

`ψ̂_{t,β,k}(u) = (−i)^{t+k} (2π)^{m/2} 2^{β+t+1}/Γ(−β − t) |u|^{−ν} uᵗ (K_ν(|u|) − i K_{ν+1}(|u|) u/|u|) P_k(u)`

(`cliffordHat_cliffordJacobiWavelet`).  The wavelet is the combination `ψ^{G}_{t,k,β} − ψ^{G}_{t+1,k,β}/(2(β + t + 1))` of
two Clifford–Gegenbauer wavelets; the second lies outside the range of [BDeSS04b, (7)]
(`cliffordHat_cliffordGegenbauerWavelet`), which transforms `∂((1 + |x|²)^γ P_k)` and needs it integrable.  Here the
chain starts at `∂²((1 + |x|²)^γ P_k) = 2γ(−(2γ − 2 + μ)(1 + |x|²)^{γ−1} + 2(γ − 1)(1 + |x|²)^{γ−2}) P_k`, whose two
terms are transformed by Hecke's identity and recombined by the recurrence `K_ν = K_{ν−2} + (2(ν − 1)/r) K_{ν−1}`
(`cliffordHat_iterate_two_smoothDirac_gegenbauerWeight`), so that [BDeSS04b, (7)] holds for every `n ≥ 2` with
`2(α + n) + k + m < 2` (`cliffordHat_cliffordGegenbauerWavelet_of_two_le`).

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

/-! ## Hecke's integrand is integrable -/

theorem integrable_cexp_smul_one_add_sq_rpow_smul_realize (hm : 0 < m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (n : ℕ) (hn : n ≤ 1) {s : ℝ}
    (hs : ((m : ℝ) + (n + k : ℕ)) / 2 < s) (u : E) :
    Integrable fun x : E => Complex.exp (-(Complex.I * ⟪x, u⟫)) • ((1 + ‖x‖ ^ 2) ^ (-s) •
      cliffordC m (ιₘ (WithLp.ofLp x) ^ n * cliffordPolynomialRealize m P (WithLp.ofLp x))) := by
  obtain ⟨hc, ⟨C, hC⟩, -, -⟩ := hecke_hypotheses hm hP hPm n hn
  have hw : Continuous fun x : E => (1 + ‖x‖ ^ 2) ^ (-s) :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x => Or.inl (by have := sq_nonneg ‖x‖; linarith : (0 : ℝ) < 1 + ‖x‖ ^ 2).ne'
  refine ((integrable_one_add_sq_rpow_mul_pow (m := m) (d := n + k) hs).const_mul C).mono'
    ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.inner continuous_const))).neg).smul (hw.smul hc)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [norm_smul, norm_cexp_neg_I_mul, one_mul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  calc _ ≤ (1 + ‖x‖ ^ 2) ^ (-s) * (C * ‖x‖ ^ (n + k)) := by gcongr; exact hC x
    _ = C * ((1 + ‖x‖ ^ 2) ^ (-s) * ‖x‖ ^ (n + k)) := by ring

/-! ## The second derivative of the weight -/

/-- **`∂²((1 + |x|²)^γ P_k) = 2γ(−(2γ − 2 + μ)(1 + |x|²)^{γ−1} + 2(γ − 1)(1 + |x|²)^{γ−2}) P_k`**, `μ = m + 2k`, in
`ℂ_m`. -/
theorem cliffordCFun_iterate_two_smoothDirac_gegenbauerWeight {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (γ : ℝ) (x : E) :
    cliffordCFun (smoothDirac^[2] fun y => gegenbauerWeight γ y • cliffordPolynomialRealize m P y) x =
      (2 * γ * (-(2 * γ - 2 + (m + 2 * k)))) • ((1 + ‖x‖ ^ 2) ^ (-(1 - γ)) •
          cliffordC m (ιₘ (WithLp.ofLp x) ^ 0 * cliffordPolynomialRealize m P (WithLp.ofLp x))) +
        (2 * γ * (2 * (γ - 1))) • ((1 + ‖x‖ ^ 2) ^ (-(2 - γ)) •
          cliffordC m (ιₘ (WithLp.ofLp x) ^ 0 * cliffordPolynomialRealize m P (WithLp.ofLp x))) := by
  rw [cliffordCFun_apply, iterate_smoothDirac_gegenbauerWeight_smul_apply hP hPm γ 2,
    (cliffordGegenbauerVec_one_two k γ (WithLp.ofLp x)).2, pow_two (ιₘ (WithLp.ofLp x)), ι_mul_ι_self,
    euclideanNormSq_ofLp, pow_zero, one_mul]
  have h1 : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  have hw1 : (1 + ‖x‖ ^ 2) ^ (-(1 - γ)) = (1 + ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2) ^ (-(2 - γ)) := by
    rw [show -(1 - γ) = 1 + -(2 - γ) by ring, Real.rpow_add h1, Real.rpow_one]
  have hw2 : gegenbauerWeight (γ - ((2 : ℕ) : ℝ)) (WithLp.ofLp x) = (1 + ‖x‖ ^ 2) ^ (-(2 - γ)) := by
    rw [gegenbauerWeight, euclideanNormSq_ofLp]; congr 1; push_cast; ring
  rw [hw2, hw1]
  simp only [sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, smul_smul, smul_sub]
  rw [← sub_eq_zero]
  module


/-- The two Hecke terms of `∂²((1 + |x|²)^γ P_k)` recombine by the recurrence of `K`:
`a A₁ + b A₂ = (2π)^{m/2} 2^{γ+1}/Γ(−γ) ρ^{2−ν} K_ν(ρ)`, `ν = m/2 + k + γ`, `γ < 0`. -/
theorem hecke_two_combination (m k : ℕ) {γ ρ : ℝ} (hγ : γ < 0) (hρ : 0 < ρ) :
    2 * γ * (-(2 * γ - 2 + (m + 2 * k))) * ((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (1 - (1 - γ)) / Gamma (1 - γ) *
        ρ ^ (1 - γ - m / 2 - ((0 + k : ℕ) : ℝ)) * macdonaldK (m / 2 + ((0 + k : ℕ) : ℝ) - (1 - γ)) ρ) +
      2 * γ * (2 * (γ - 1)) * ((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (1 - (2 - γ)) / Gamma (2 - γ) *
        ρ ^ (2 - γ - m / 2 - ((0 + k : ℕ) : ℝ)) * macdonaldK (m / 2 + ((0 + k : ℕ) : ℝ) - (2 - γ)) ρ) =
    (2 * π) ^ ((m : ℝ) / 2) * 2 ^ (γ + 1) / Gamma (-γ) * ρ ^ (2 - (m / 2 + k + γ)) *
      macdonaldK (m / 2 + k + γ) ρ := by
  set ν : ℝ := m / 2 + k + γ with hν
  have e1 : (m : ℝ) / 2 + ((0 + k : ℕ) : ℝ) - (1 - γ) = ν - 1 := by rw [hν]; push_cast; ring
  have e2 : (m : ℝ) / 2 + ((0 + k : ℕ) : ℝ) - (2 - γ) = ν - 1 - 1 := by rw [hν]; push_cast; ring
  have e3 : 1 - γ - (m : ℝ) / 2 - ((0 + k : ℕ) : ℝ) = 2 - ν - 1 := by rw [hν]; push_cast; ring
  have e4 : 2 - γ - (m : ℝ) / 2 - ((0 + k : ℕ) : ℝ) = 2 - ν := by rw [hν]; push_cast; ring
  have e5 : 2 * γ - 2 + ((m : ℝ) + 2 * k) = 2 * (ν - 1) := by rw [hν]; ring
  have hrec := macdonaldK_add_one (ν - 1) hρ
  rw [sub_add_cancel] at hrec
  have hG1 : Gamma (1 - γ) = -γ * Gamma (-γ) := by
    rw [show 1 - γ = -γ + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hG2 : Gamma (2 - γ) = (1 - γ) * (-γ * Gamma (-γ)) := by
    rw [show 2 - γ = (1 - γ) + 1 by ring, Real.Gamma_add_one (by linarith), hG1]
  have hG : 0 < Gamma (-γ) := Real.Gamma_pos_of_pos (by linarith)
  have hp1 : (2 : ℝ) ^ (1 - (1 - γ)) = 2 ^ (γ + 1) / 2 := by
    rw [show 1 - (1 - γ) = (γ + 1) - 1 by ring, Real.rpow_sub_one two_ne_zero]
  have hp2 : (2 : ℝ) ^ (1 - (2 - γ)) = 2 ^ (γ + 1) / 4 := by
    rw [show 1 - (2 - γ) = (γ + 1) - 2 by ring, Real.rpow_sub two_pos, Real.rpow_two]; norm_num
  have hr : ρ ^ (2 - ν - 1) = ρ ^ (2 - ν) / ρ := Real.rpow_sub_one hρ.ne' _
  rw [e1, e2, e3, e4, e5, hG1, hG2, hp1, hp2, hr, show 2 - (↑m / 2 + ↑k + γ) = 2 - ν by rw [hν], hrec]
  have hγ0 : γ ≠ 0 := hγ.ne
  have hγ1 : 1 - γ ≠ 0 := by linarith
  field_simp
  ring


theorem cliffordHat_real_smul_add (a b : ℝ) {f g : E → V} (hf : Integrable f) (hg : Integrable g) (u : E) :
    cliffordHat (fun x => a • f x + b • g x) u = a • cliffordHat f u + b • cliffordHat g u := by
  have hi : ∀ {h : E → V}, Integrable h → Integrable fun x => Complex.exp (-(Complex.I * ⟪x, u⟫)) • h x :=
    fun {h} hh => Integrable.mono' hh.norm (((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))).neg).aestronglyMeasurable).smul
        hh.aestronglyMeasurable) (Eventually.of_forall fun x => by rw [norm_smul, norm_cexp_neg_I_mul, one_mul])
  have i1 : Integrable fun x => a • (Complex.exp (-(Complex.I * ⟪x, u⟫)) • f x) := (hi hf).smul a
  have i2 : Integrable fun x => b • (Complex.exp (-(Complex.I * ⟪x, u⟫)) • g x) := (hi hg).smul b
  rw [cliffordHat, cliffordHat, cliffordHat, ← integral_smul, ← integral_smul, ← integral_add i1 i2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_add, smul_comm (Complex.exp _) a, smul_comm (Complex.exp _) b]

/-- **The Fourier transform of `∂²((1 + |x|²)^γ P_k)`**: for `2γ + k + m < 2`, `m ≥ 2`, `u ≠ 0`, `ν = m/2 + k + γ`,
`= (−i)^k (2π)^{m/2} 2^{γ+1}/Γ(−γ) |u|^{2−ν} K_ν(|u|) P_k(u)`. -/
theorem cliffordHat_iterate_two_smoothDirac_gegenbauerWeight (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {γ : ℝ} (hγ : 2 * γ + k + m < 2)
    {u : E} (hu : u ≠ 0) :
    cliffordHat (cliffordCFun (smoothDirac^[2] fun y => gegenbauerWeight γ y • cliffordPolynomialRealize m P y)) u =
      ((-Complex.I) ^ k * (((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (γ + 1) / Gamma (-γ) *
        ‖u‖ ^ (2 - (m / 2 + k + γ)) * macdonaldK (m / 2 + k + γ) ‖u‖ : ℝ) : ℂ)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp u)) := by
  have hm0 : 0 < m := by omega
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hγ0 : γ < 0 := by linarith
  have hs1 : ((m : ℝ) + (0 + k : ℕ)) / 2 < 1 - γ := by push_cast; linarith
  have hs2 : ((m : ℝ) + (0 + k : ℕ)) / 2 < 2 - γ := by push_cast; linarith
  have hw : ∀ s : ℝ, ((m : ℝ) + (0 + k : ℕ)) / 2 < s → Integrable fun x : E => (1 + ‖x‖ ^ 2) ^ (-s) •
      cliffordC m (ιₘ (WithLp.ofLp x) ^ 0 * cliffordPolynomialRealize m P (WithLp.ofLp x)) := fun s hs => by
    have h := integrable_cexp_smul_one_add_sq_rpow_smul_realize hm0 hP hPm 0 (Nat.zero_le 1) hs 0
    simpa using h
  have e : cliffordCFun (smoothDirac^[2] fun y => gegenbauerWeight γ y • cliffordPolynomialRealize m P y) =
      fun x => (2 * γ * (-(2 * γ - 2 + (m + 2 * k)))) • ((1 + ‖x‖ ^ 2) ^ (-(1 - γ)) •
          cliffordC m (ιₘ (WithLp.ofLp x) ^ 0 * cliffordPolynomialRealize m P (WithLp.ofLp x))) +
        (2 * γ * (2 * (γ - 1))) • ((1 + ‖x‖ ^ 2) ^ (-(2 - γ)) •
          cliffordC m (ιₘ (WithLp.ofLp x) ^ 0 * cliffordPolynomialRealize m P (WithLp.ofLp x))) :=
    funext (cliffordCFun_iterate_two_smoothDirac_gegenbauerWeight hP hPm γ)
  rw [e, cliffordHat_real_smul_add _ _ (hw _ hs1) (hw _ hs2), cliffordHat, cliffordHat,
    integral_cexp_smul_one_add_sq_rpow_smul_realize hm0 hP hPm 0 (Nat.zero_le 1) hs1 hu,
    integral_cexp_smul_one_add_sq_rpow_smul_realize hm0 hP hPm 0 (Nat.zero_le 1) hs2 hu, pow_zero, one_mul,
    ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, ← add_smul]
  congr 1
  rw [← hecke_two_combination m k hγ0 (norm_pos_iff.2 hu)]
  push_cast
  ring

/-- `𝓕(∂^{j+2}((1 + |x|²)^β P_k))(u) = i^j u^j 𝓕(∂²((1 + |x|²)^β P_k))(u)` for `2β + k + m < 2`. -/
theorem cliffordHat_iterate_smoothDirac_gegenbauerWeight_two (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {β : ℝ}
    (hβ : 2 * β + k + m < 2) (u : E) :
    ∀ j : ℕ, cliffordHat (cliffordCFun (smoothDirac^[j + 2]
        fun y => gegenbauerWeight β y • cliffordPolynomialRealize m P y)) u =
      Complex.I ^ j • cliffordCoordMul (cliffordC m (ιₘ (WithLp.ofLp u) ^ j))
        (cliffordHat (cliffordCFun (smoothDirac^[2] fun y => gegenbauerWeight β y • cliffordPolynomialRealize m P y)) u) := by
  intro j
  induction j with
  | zero => simp [cliffordCoordMul_cliffordC_one_left]
  | succ j ih =>
    have hm0 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hR := (realizeGrowth_vecPolyAct hP (p := gegenbauerVector ((m : ℝ) + 2 * k) β (j + 2))
      (natDegree_gegenbauerVector_le _ β (j + 2))).smul ((-1 : ℝ) ^ (j + 2))
    rw [show j + 1 + 2 = (j + 2) + 1 by ring, Function.iterate_succ_apply', iterate_smoothDirac_gegenbauerWeight_smul hP hPm,
      cliffordHat_diracC_gegenbauerWeight hm (γ := β - ↑(j + 2)) (by push_cast; linarith) hR
        (by push_cast; linarith),
      ← iterate_smoothDirac_gegenbauerWeight_smul hP hPm, ih, cliffordCoordMul_smul_right, smul_smul,
      ← cliffordCoordMul_assoc, cliffordVecCL_apply, euclideanVec, cliffordCoordMul_cliffordC,
      ← pow_succ' (ιₘ (WithLp.ofLp u)) j, pow_succ' Complex.I j]

/-- **[BDeSS04b, (7)] for `n ≥ 2` and `2(α + n) + k + m < 2`**: the Fourier transform of the generalized
Clifford–Gegenbauer wavelets `ψ̂_{n,m,k,α}(u) = (−i)^{n+k} (2π)^{m/2} 2^{α+n+1}/Γ(−α − n) |u|^{−m/2−α−n−k}
K_{m/2+α+n+k}(|u|) uⁿ P_k(u)`, `u ≠ 0`, `m ≥ 2`. -/
theorem cliffordHat_cliffordGegenbauerWavelet_of_two_le (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hnα : 2 * (α + n) + k + m < 2) {u : E} (hu : u ≠ 0) :
    cliffordHat (cliffordCFun (cliffordGegenbauerWavelet m P k n α)) u =
      ((-Complex.I) ^ (n + k) * (((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (α + n + 1) / Gamma (-α - n) *
        ‖u‖ ^ (-(m : ℝ) / 2 - α - n - k) * macdonaldK (m / 2 + α + n + k) ‖u‖ : ℝ) : ℂ)) •
        cliffordC m (ιₘ (WithLp.ofLp u) ^ n * cliffordPolynomialRealize m P (WithLp.ofLp u)) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  set γ := α + (j + 2 : ℕ) with hγdef
  have hψ : cliffordCFun (cliffordGegenbauerWavelet m P k (j + 2) α) =
      (-1 : ℝ) ^ (j + 2) • cliffordCFun (smoothDirac^[j + 2]
        fun y => gegenbauerWeight γ y • cliffordPolynomialRealize m P y) := by
    funext x
    simp only [cliffordCFun_apply, Pi.smul_apply, cliffordGegenbauerWavelet_eq hP hPm, map_smul, hγdef]
  have hsmul : ∀ (c : ℝ) (f : E → V), cliffordHat (c • f) u = (c : ℂ) • cliffordHat f u := fun c f => by
    rw [cliffordHat, cliffordHat, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply]
    rw [smul_comm, ← Complex.coe_smul]
  have hγ : 2 * γ + k + m < 2 := hnα
  rw [hψ, hsmul, cliffordHat_iterate_smoothDirac_gegenbauerWeight_two hm hP hPm hγ u j,
    cliffordHat_iterate_two_smoothDirac_gegenbauerWeight hm hP hPm hγ hu, cliffordCoordMul_smul_right,
    cliffordCoordMul_cliffordC]
  have hι : ιₘ (WithLp.ofLp u) ^ (j + 2) * cliffordPolynomialRealize m P (WithLp.ofLp u) =
      (-‖u‖ ^ 2) • (ιₘ (WithLp.ofLp u) ^ j * cliffordPolynomialRealize m P (WithLp.ofLp u)) := by
    rw [pow_add (ιₘ (WithLp.ofLp u)) j 2, pow_two, mul_assoc, mul_assoc, ← mul_assoc (ιₘ _) (ιₘ _), ι_mul_ι_self,
      euclideanNormSq_ofLp, smul_mul_assoc, one_mul, mul_smul_comm]
  rw [hι, map_smul, ← Complex.coe_smul (-‖u‖ ^ 2), smul_smul, smul_smul,
    smul_smul]
  congr 1
  have hρ : 0 < ‖u‖ := norm_pos_iff.2 hu
  have e1 : (2 : ℝ) - ((m : ℝ) / 2 + k + γ) = (-(m : ℝ) / 2 - α - ((j + 2 : ℕ) : ℝ) - k) + 2 := by
    rw [hγdef]; push_cast; ring
  have e2 : (m : ℝ) / 2 + k + γ = m / 2 + α + ((j + 2 : ℕ) : ℝ) + k := by rw [hγdef]; push_cast; ring
  have e3 : -γ = -α - ((j + 2 : ℕ) : ℝ) := by rw [hγdef]; ring
  have e4 : γ + 1 = α + ((j + 2 : ℕ) : ℝ) + 1 := by rw [hγdef]
  rw [e1, e2, e3, e4, Real.rpow_add hρ, Real.rpow_two]
  push_cast
  rw [neg_pow Complex.I, neg_pow Complex.I (j + 2 + k), pow_add Complex.I (j + 2) k, pow_add Complex.I j 2,
    Complex.I_sq]
  ring


/-! ## The Fourier transform of the Clifford–Jacobi wavelets -/

theorem cliffordHat_sub_smul (c : ℂ) {f g : E → V} (hf : Integrable f) (hg : Integrable g) (u : E) :
    cliffordHat (f - c • g) u = cliffordHat f u - c • cliffordHat g u := by
  have hi : ∀ {h : E → V}, Integrable h → Integrable fun x => Complex.exp (-(Complex.I * ⟪x, u⟫)) • h x :=
    fun {h} hh => Integrable.mono' hh.norm (((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))).neg).aestronglyMeasurable).smul
        hh.aestronglyMeasurable) (Eventually.of_forall fun x => by rw [norm_smul, norm_cexp_neg_I_mul, one_mul])
  have i2 : Integrable fun x => c • (Complex.exp (-(Complex.I * ⟪x, u⟫)) • g x) := (hi hg).smul c
  rw [cliffordHat, cliffordHat, cliffordHat, ← integral_smul, ← integral_sub (hi hf) i2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply, Pi.smul_apply, smul_sub, smul_comm (Complex.exp _) c]

/-- **The Fourier transform of the Clifford–Jacobi wavelets** [BDeSS06d, (4.1)], and Lemma 6.1 of the preprint: for
`0 < t < (−2β − m − k)/2`, `m ≥ 2`, `u ≠ 0` and `ν = m/2 + β + t + k`,
`ψ̂_{t,β,k}(u) = (−i)^{t+k} (2π)^{m/2} 2^{β+t+1}/Γ(−β − t) |u|^{−ν} (K_ν(|u|) uᵗ P_k(u) − i K_{ν+1}(|u|)/|u| uᵗ u P_k(u))`. -/
theorem cliffordHat_cliffordJacobiWavelet (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {t : ℕ} (ht : 0 < t) {β : ℝ}
    (htβ : 2 * (t : ℝ) < -2 * β - m - k) {u : E} (hu : u ≠ 0) :
    cliffordHat (cliffordCFun (cliffordJacobiWavelet m P k t β)) u =
      ((-Complex.I) ^ (t + k) * (((2 * π) ^ ((m : ℝ) / 2) * 2 ^ (β + t + 1) / Gamma (-β - t) *
        ‖u‖ ^ (-(m : ℝ) / 2 - β - t - k) : ℝ) : ℂ)) •
        ((macdonaldK (m / 2 + β + t + k) ‖u‖ : ℂ) •
            cliffordC m (ιₘ (WithLp.ofLp u) ^ t * cliffordPolynomialRealize m P (WithLp.ofLp u)) -
          (Complex.I * (macdonaldK (m / 2 + β + t + k + 1) ‖u‖ / ‖u‖ : ℝ)) •
            cliffordC m (ιₘ (WithLp.ofLp u) ^ t * ιₘ (WithLp.ofLp u) * cliffordPolynomialRealize m P (WithLp.ofLp u))) := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have h1t : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hβ1 := add_add_one_neg hm htβ
  have hρ : 0 < ‖u‖ := norm_pos_iff.2 hu
  have e : cliffordCFun (cliffordJacobiWavelet m P k t β) = cliffordCFun (cliffordGegenbauerWavelet m P k t β) -
      ((1 / (2 * (β + t + 1)) : ℝ) : ℂ) • cliffordCFun (cliffordGegenbauerWavelet m P k (t + 1) β) := by
    rw [← cliffordCFun_sub_smul]; exact congrArg cliffordCFun (funext (cliffordJacobiWavelet_eq_gegenbauer P k t hβ1.ne))
  rw [e, cliffordHat_sub_smul _ (integrable_cliffordGegenbauerWaveletC hP (t := t) (α := β) (by linarith)).1
    (integrable_cliffordGegenbauerWaveletC hP (t := t + 1) (α := β) (by push_cast; linarith)).1,
    cliffordHat_cliffordGegenbauerWavelet hm hP hPm ht (by linarith) hu,
    cliffordHat_cliffordGegenbauerWavelet_of_two_le hm hP hPm (by omega) (by push_cast; linarith) hu,
    pow_succ (ιₘ (WithLp.ofLp u)) t, smul_sub, smul_smul, smul_smul, smul_smul]
  have hG : Gamma (-β - t) = (-β - t - 1) * Gamma (-β - t - 1) := by
    have h := Real.Gamma_add_one (s := -β - t - 1) (by linarith)
    rwa [show -β - (t : ℝ) - 1 + 1 = -β - t by ring] at h
  have hG0 : 0 < Gamma (-β - t - 1) := Real.Gamma_pos_of_pos (by linarith)
  have hr : ‖u‖ ^ (-(m : ℝ) / 2 - β - ((t + 1 : ℕ) : ℝ) - k) = ‖u‖ ^ (-(m : ℝ) / 2 - β - t - k) / ‖u‖ := by
    rw [← Real.rpow_sub_one hρ.ne']; push_cast; ring_nf
  congr 1
  · congr 1
    push_cast
    ring
  · congr 1
    rw [hr, show -β - ((t + 1 : ℕ) : ℝ) = -β - t - 1 by push_cast; ring, hG,
      show β + ((t + 1 : ℕ) : ℝ) + 1 = (β + t + 1) + 1 by push_cast; ring,
      show (m : ℝ) / 2 + β + ((t + 1 : ℕ) : ℝ) + k = m / 2 + β + t + k + 1 by push_cast; ring,
      Real.rpow_add_one two_ne_zero]
    have hb : β + (t : ℝ) + 1 ≠ 0 := hβ1.ne
    have hbc : (β : ℂ) + t + 1 ≠ 0 := by exact_mod_cast hb
    have hbc' : -(β : ℂ) - t - 1 ≠ 0 := by
      intro h; apply hbc; linear_combination -h
    have hGc : (Gamma (-β - t - 1) : ℂ) ≠ 0 := by exact_mod_cast hG0.ne'
    have hρc : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    push_cast
    rw [pow_add (-Complex.I) (t + 1) k, pow_add (-Complex.I) t 1, pow_add (-Complex.I) t k, pow_one]
    field_simp
    ring_nf

end CliffordAnalysis

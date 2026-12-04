/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.DiracEigenBergmanBall
public import CliffordAnalysis.Spherical.CliffordHermiteTransform
public import ClassicalAnalysis.SpecialFunctions.BesselGaussianSquare

/-!
# The Bergman kernel of `WL₂(ℝ^m, e^{−r²/2})`

[BSVA, Theorem 2.2, pp. 9–12], for real `λ` (written `μ`): the explicit reproducing kernel of the
Hilbert module `WL₂(ℝ^m, e^{−r²/2})` of eigenfunctions `∂ₓ f = λ f` in `ℝ^m` with
`∫ e^{−|x|²/2} |f|² < ∞` (`IsDiracEigenGaussL2`, `FunctionTheory/DiracEigenBergman.lean`),
`m = n + 1 ≥ 2`.

## Main results

* `exists_diracEigenMode_expansion_univ` — **the expansion in all of `ℝ^m`**: an eigenfunction in
  `ℝ^m` is `∑_k [α_k − x β_k] P_k`, the series converging at every point, and its degree-`k`
  pieces on every sphere `|x| = R` are `u_k(R) P_k|_S`, `v_k(R) (x P_k)|_S`; from the expansion in
  the unit ball (`exists_diracEigenMode_expansion`) of `f(T ·)`, an eigenfunction for `Tλ`, the
  modes rescaling as `[α_k − x β_k] P (Tx) = T^k [α_k^{(Tλ)} − x β_k^{(Tλ)}] P(x)`
  (`diracEigenMode_apply_smul`), and the uniqueness of the expansion.
* `diracEigenGaussDenom` — `G_k = ∫₀^∞ R^{m−1} e^{−R²/2} (u_k(R)² + v_k(R)²) dR`, by Weber's second
  exponential integral (`ClassicalAnalysis.integral_pow_mul_exp_mul_normalizedBessel_sq`)
  `G_k = (2^ν/Γ(ν + 1)) ₁F₁(ν + 1/2; 2ν + 1; −2λ²) + (λ²/4) (2^{ν+1}/Γ(ν + 2))
  ₁F₁(ν + 3/2; 2ν + 3; −2λ²)`, `ν = k + m/2 − 1` (`diracEigenGaussDenom_eq`), and
  `G_k ≥ 2^ν e^{−2λ²}/Γ(ν + 1)` (`le_diracEigenGaussDenom`).
* `diracEigenGaussKernel` — **the kernel** `K_λ(ρω′, x) = ∑_k [α_k − x β_k] Q_k(x)`,
  `Q_k = G_k⁻¹ M_k (u_k(ρ) − v_k(ρ) ω′)`, with `|[α_k − x β_k] Q_k(x)| ≤ D (1 + |x|) (cρ|x|)^k/k!`
  (`exists_bound_diracEigenGaussMode`), so the series converges at every `x`, locally uniformly,
  and `|K_λ(ρω′, x)| ≤ D (1 + |x|) e^{cρ|x|}`.
* `isDiracEigenGaussL2_diracEigenGaussKernel` — **`K_λ(ρω′, ·) ∈ WL₂(ℝ^m, e^{−r²/2})`**.
* `IsDiracEigenGaussL2.eq_diracEigenGaussInner_diracEigenGaussKernel` — **the reproducing
  property** `f(ρω′) = ∫ e^{−|x|²/2} \overline{K_λ(ρω′, x)} f(x) dV(x)`, by polar coordinates and
  dominated convergence over the modes.
* `hasSum_diracEigenGaussBesselTerm` — **the paper's form**, `λ > 0`, `m ≥ 3`.

## Departures

`λ` is real, as in `Hardy/DiracEigenBessel.lean`.  The paper assumes `|λ| < √2/2`, the radius of
convergence of the series `₃F₃(…; −2λ²)` it writes the integral with; the integral equals the
Kummer form for every `λ` (`ClassicalAnalysis/SpecialFunctions/BesselGaussianSquare.lean`), and the
kernel is proved for every real `λ` (the Bessel form for `λ > 0`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "ι₁" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-! ## Rescaling the modes -/

theorem eigenRadialA_mul (T μ : ℝ) (k : ℕ) (s : ℝ) :
    eigenRadialA n (T * μ) k s = eigenRadialA n μ k (T ^ 2 * s) := by
  rw [eigenRadialA, eigenRadialA]; congr 1; ring

theorem eigenRadialB_mul (T μ : ℝ) (k : ℕ) (s : ℝ) :
    eigenRadialB n (T * μ) k s = T * eigenRadialB n μ k (T ^ 2 * s) := by
  rw [eigenRadialB, eigenRadialB, show (T * μ) ^ 2 * s = μ ^ 2 * (T ^ 2 * s) by ring]; ring

/-- `u_k^{(Tλ)}(t) T^k = u_k^{(λ)}(Tt)`. -/
theorem modeRadialU_mul (T μ : ℝ) (k : ℕ) (t : ℝ) :
    modeRadialU n (T * μ) k t * T ^ k = modeRadialU n μ k (T * t) := by
  rw [modeRadialU, modeRadialU, eigenRadialA_mul, mul_pow, mul_pow]; ring

/-- `v_k^{(Tλ)}(t) T^k = v_k^{(λ)}(Tt)`. -/
theorem modeRadialV_mul (T μ : ℝ) (k : ℕ) (t : ℝ) :
    modeRadialV n (T * μ) k t * T ^ k = modeRadialV n μ k (T * t) := by
  rw [modeRadialV, modeRadialV, eigenRadialB_mul, mul_pow, mul_pow]; ring

/-- **The modes under dilations**: `[α_k − x β_k] P (Tx) = T^k [α_k^{(Tλ)} − x β_k^{(Tλ)}] P(x)`
for `P` homogeneous of degree `k`. -/
theorem diracEigenMode_apply_smul (μ T : ℝ) {k : ℕ} {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ homogeneousCliffordSubmodule (n + 1) k) (x : EuclideanPoint (n + 1)) :
    diracEigenMode μ k P (T • x) = T ^ k • diracEigenMode (T * μ) k P x := by
  have hxP : polynomialPosition P ∈ homogeneousCliffordSubmodule (n + 1) (k + 1) :=
    polynomialPositionPower_mem_homogeneous 1 hP
  rw [diracEigenMode, diracEigenMode, euclideanNormSq_smul,
    cliffordPolynomialRealize_smul_of_mem_homogeneous hP,
    cliffordPolynomialRealize_smul_of_mem_homogeneous hxP, eigenRadialA_mul, eigenRadialB_mul,
    smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, pow_succ]
  congr 1 <;> congr 1 <;> ring

/-- The traces of `f(T ·)`: `(f(T ·))_t = f_{Tt}`. -/
theorem hardySlice_comp_smul (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (T t : ℝ) : hardySlice (fun x => f (T • x)) t = hardySlice f (T * t) := by
  have e : ∀ u : unitSphere (n + 1), cliffordCoordinates (fun x => f (T • x)) (t • 𝔢 u) =
      cliffordCoordinates f ((T * t) • 𝔢 u) := fun u => by
    simp only [cliffordCoordinates_apply, smul_smul]
  by_cases hc : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f ((T * t) • 𝔢 u)
  · have hc' : Continuous fun u : unitSphere (n + 1) =>
        cliffordCoordinates (fun x => f (T • x)) (t • 𝔢 u) := hc.congr fun u => (e u).symm
    rw [hardySlice_of_continuous hc, hardySlice_of_continuous hc', sphereDataL2, sphereDataL2]
    congr 1
    exact ContinuousMap.ext e
  · have hc' : ¬ Continuous fun u : unitSphere (n + 1) =>
        cliffordCoordinates (fun x => f (T • x)) (t • 𝔢 u) := fun h' => hc (h'.congr e)
    simp only [hardySlice, hc, hc', dite_false]

/-- **The expansion of an eigenfunction in all of `ℝ^m`** [BSVA, §2, p. 10]: for `f` of class
`C¹` in `ℝ^m`, `m = n + 1 ≥ 2`, with `∂ₓ f = λ f`, the polynomials `P_k` of its expansion in the
unit ball (`exists_diracEigenMode_expansion`) give `f(x) = ∑_k [α_k − x β_k] P_k(x)` at every `x`,
and the degree-`k` pieces of `f` on every sphere `|x| = R` are `u_k(R) P_k|_S` and
`v_k(R) (x P_k)|_S`.  For `T ≥ 1`, `f(T ·)` is an eigenfunction for `Tλ` with polynomials
`T^k P_k` (`diracEigenMode_apply_smul`, `diracEigenMode_expansion_unique`). -/
theorem exists_diracEigenMode_expansion_univ (hn : 1 ≤ n) {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : ContDiff ℝ 1 fun x => 𝔈 (f x)) (hD : ∀ x, smoothDirac f x = μ • f x) :
    ∃ P : ℕ → CliffordPolynomial (n + 1), (∀ k, P k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      (∀ k, ∀ R : ℝ, 0 < R →
        sphericalMonogenicProjection (n + 1) k (hardySlice f R) =
            modeRadialU n μ k R • sphereRestrictL2 (n + 1) (P k) ∧
          sphericalMonogenicPositionProjection (n + 1) k (hardySlice f R) =
            modeRadialV n μ k R • sphereRestrictL2 (n + 1) (polynomialPosition (P k))) ∧
      ∀ x, HasSum (fun k => 𝔈 (diracEigenMode μ k (P k) x)) (𝔈 (f x)) := by
  set B : Set (EuclideanPoint (n + 1)) := {x | euclideanNormSq x < 1}
  obtain ⟨P, hP, -, hN, hsum⟩ := exists_diracEigenMode_expansion (μ := μ) hn hf.contDiffOn
    fun x _ => hD x
  have hPh : ∀ k, P k ∈ homogeneousCliffordSubmodule (n + 1) k := fun k =>
    ((mem_homogeneousMonogenicSubmodule _).1 (hP k)).1
  -- the dilations `f(T ·)`
  have hscale : ∀ T : ℝ, 1 ≤ T → ∃ PT : ℕ → CliffordPolynomial (n + 1),
      (∀ k, PT k = T ^ k • P k) ∧
      (∀ k, ∀ t ∈ Ioo (0 : ℝ) 1,
        sphericalMonogenicProjection (n + 1) k (hardySlice (fun x => f (T • x)) t) =
            modeRadialU n (T * μ) k t • sphereRestrictL2 (n + 1) (PT k) ∧
          sphericalMonogenicPositionProjection (n + 1) k (hardySlice (fun x => f (T • x)) t) =
            modeRadialV n (T * μ) k t • sphereRestrictL2 (n + 1) (polynomialPosition (PT k))) ∧
      ∀ y, euclideanNormSq y < 1 →
        HasSum (fun k => 𝔈 (diracEigenMode (T * μ) k (PT k) y)) (𝔈 (f (T • y))) := by
    intro T hT
    have hT0 : 0 < T := by linarith
    have hfT : ContDiff ℝ 1 fun x => 𝔈 (f (T • x)) :=
      hf.comp (contDiff_id.const_smul T)
    have hDT : ∀ x, smoothDirac (fun y => f (T • y)) x = (T * μ) • f (T • x) := fun x => by
      rw [smoothDirac_comp_smul, hD, smul_smul]
    obtain ⟨PT, hPT, hprojT, hNT, hsumT⟩ := exists_diracEigenMode_expansion (μ := T * μ) hn
      hfT.contDiffOn fun x _ => hDT x
    refine ⟨PT, fun k => ?_, hprojT, hsumT⟩
    -- `Q_k = T^{−k} PT_k` is the expansion of `f` in the unit ball
    set Q : ℕ → CliffordPolynomial (n + 1) := fun k => (T ^ k)⁻¹ • PT k
    have hQ : ∀ k, Q k ∈ homogeneousMonogenicSubmodule (n + 1) k := fun k =>
      Submodule.smul_mem _ _ (hPT k)
    have hQmode : ∀ k y, diracEigenMode μ k (Q k) y =
        diracEigenMode (T * μ) k (PT k) (T⁻¹ • y) := fun k y => by
      have h := diracEigenMode_apply_smul μ T ((mem_homogeneousMonogenicSubmodule _).1
        (hPT k)).1 (T⁻¹ • y)
      rw [smul_inv_smul₀ hT0.ne'] at h
      rw [diracEigenMode_smul, h, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hT0.ne'), one_smul]
    have hnorm : ∀ y : EuclideanPoint (n + 1), euclideanNorm (T⁻¹ • y) ≤ euclideanNorm y :=
      fun y => by
        rw [euclideanNorm, euclideanNorm, euclideanNormSq_smul]
        refine Real.sqrt_le_sqrt ?_
        have : (T⁻¹) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hT)
        nlinarith [euclideanNormSq_nonneg y]
    have hNQ : NormalOnUnitBall fun k => diracEigenMode μ k (Q k) := fun r hr => by
      obtain ⟨M, hM, hMb⟩ := hNT r hr
      exact ⟨M, hM, fun k y hy => by
        show ‖𝔈 (diracEigenMode μ k (Q k) y)‖ ≤ M k
        rw [hQmode]; exact hMb k _ ((hnorm y).trans hy)⟩
    have hBT : ∀ y, euclideanNormSq y < 1 → euclideanNormSq (T⁻¹ • y) < 1 := fun y hy =>
      euclideanNormSq_lt_one_of_le (r := euclideanNorm y)
        ((Real.sqrt_lt' one_pos).2 (by rw [one_pow]; exact hy)) (hnorm y)
    have huniq := diracEigenMode_expansion_unique hP hQ hN hNQ fun y hy => by
      rw [(hsum y hy).tsum_eq]
      simp only [hQmode]
      rw [(hsumT _ (hBT y hy)).tsum_eq, smul_inv_smul₀ hT0.ne']
    have h := congrFun huniq k
    simp only [Q] at h
    rw [h, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hT0.ne'), one_smul]
  refine ⟨P, hP, fun k R hR => ?_, fun x => ?_⟩
  · obtain ⟨PT, hPT, hprojT, -⟩ := hscale (R + 1) (by linarith)
    have ht : R / (R + 1) ∈ Ioo (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one (by linarith)).2 (by linarith)⟩
    obtain ⟨h1, h2⟩ := hprojT k _ ht
    rw [hardySlice_comp_smul, mul_div_cancel₀ _ (by linarith : (R + 1) ≠ 0), hPT] at h1 h2
    rw [map_smul] at h1
    rw [polynomialPosition_smul, map_smul] at h2
    rw [h1, h2, smul_smul, smul_smul, modeRadialU_mul, modeRadialV_mul,
      mul_div_cancel₀ _ (by linarith : (R + 1) ≠ 0)]
    exact ⟨rfl, rfl⟩
  · set T := euclideanNorm x + 1
    have hT1 : 1 ≤ T := by linarith [euclideanNorm_nonneg x]
    have hT0 : 0 < T := by linarith
    obtain ⟨PT, hPT, -, hsumT⟩ := hscale T hT1
    have hy : euclideanNormSq (T⁻¹ • x) < 1 := by
      refine euclideanNormSq_lt_one_of_le (r := euclideanNorm x / T)
        ((div_lt_one hT0).2 (by linarith)) ?_
      rw [euclideanNorm_smul, abs_of_pos (inv_pos.2 hT0), inv_mul_eq_div]
    have h := hsumT _ hy
    rw [smul_inv_smul₀ hT0.ne'] at h
    refine h.congr_fun fun k => ?_
    rw [hPT, diracEigenMode_smul, ← diracEigenMode_apply_smul μ T (hPh k), smul_inv_smul₀ hT0.ne']

/-! ## Global bounds for the radial factors -/

theorem neg_half_le_besselOrder (hn : 1 ≤ n) (k : ℕ) : -1 / 2 ≤ besselOrder n k := by
  unfold besselOrder
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

/-- `Γ(ν_k + 1) |u_k(R)| ≤ R^k` for `R ≥ 0` (`abs_normalizedBessel_le_inv_gamma`). -/
theorem gamma_mul_abs_modeRadialU_le (hn : 1 ≤ n) (μ : ℝ) (k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Real.Gamma (besselOrder n k + 1) * |modeRadialU n μ k R| ≤ R ^ k := by
  have hG : 0 < Real.Gamma (besselOrder n k + 1) :=
    Real.Gamma_pos_of_pos (by linarith [neg_one_lt_besselOrder n k])
  have hb := abs_normalizedBessel_le_inv_gamma (neg_half_le_besselOrder hn k)
    (u := μ ^ 2 * R ^ 2) (by positivity)
  rw [modeRadialU, eigenRadialA, abs_mul, abs_pow, abs_of_nonneg hR]
  calc Real.Gamma (besselOrder n k + 1) *
        (R ^ k * |normalizedBessel (besselOrder n k) (μ ^ 2 * R ^ 2)|)
      ≤ Real.Gamma (besselOrder n k + 1) * (R ^ k * (Real.Gamma (besselOrder n k + 1))⁻¹) := by
        gcongr
    _ = R ^ k := by field_simp

/-- `Γ(ν_k + 1) |v_k(R)| ≤ (|λ|/2) R^{k+1}` for `R ≥ 0`. -/
theorem gamma_mul_abs_modeRadialV_le (hn : 1 ≤ n) (μ : ℝ) (k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Real.Gamma (besselOrder n k + 1) * |modeRadialV n μ k R| ≤ |μ| / 2 * R ^ (k + 1) := by
  have hν := neg_half_le_besselOrder hn k
  have hG : 0 < Real.Gamma (besselOrder n k + 1) :=
    Real.Gamma_pos_of_pos (by linarith)
  have hG2 : Real.Gamma (besselOrder n k + 1 + 1) =
      (besselOrder n k + 1) * Real.Gamma (besselOrder n k + 1) := Real.Gamma_add_one (by linarith)
  have hb := abs_normalizedBessel_le_inv_gamma (ν := besselOrder n k + 1) (by linarith)
    (u := μ ^ 2 * R ^ 2) (by positivity)
  rw [hG2, mul_inv] at hb
  have hν0 : 0 ≤ besselOrder n k := by
    unfold besselOrder
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have := Nat.cast_nonneg (α := ℝ) k
    linarith
  have hb' : |normalizedBessel (besselOrder n k + 1) (μ ^ 2 * R ^ 2)| ≤
      (Real.Gamma (besselOrder n k + 1))⁻¹ := by
    refine hb.trans ?_
    have hi : (besselOrder n k + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact mul_le_of_le_one_left (inv_pos.2 hG).le hi
  rw [modeRadialV, eigenRadialB, abs_neg, abs_mul, abs_mul, abs_pow, abs_of_nonneg hR, abs_div,
    abs_two]
  calc Real.Gamma (besselOrder n k + 1) * (R ^ (k + 1) * (|μ| / 2 *
        |normalizedBessel (besselOrder n k + 1) (μ ^ 2 * R ^ 2)|))
      ≤ Real.Gamma (besselOrder n k + 1) * (R ^ (k + 1) * (|μ| / 2 *
        (Real.Gamma (besselOrder n k + 1))⁻¹)) := by gcongr
    _ = |μ| / 2 * R ^ (k + 1) := by field_simp

/-! ## The radial normalization `G_k` -/

/-- **`G_k = ∫₀^∞ R^{m−1} e^{−R²/2} (u_k(R)² + v_k(R)²) dR`**, `m = n + 1`. -/
def diracEigenGaussDenom (n : ℕ) (μ : ℝ) (k : ℕ) : ℝ :=
  ∫ R in Ioi (0 : ℝ), R ^ n * Real.exp (-R ^ 2 / 2) *
    (modeRadialU n μ k R ^ 2 + modeRadialV n μ k R ^ 2)

theorem besselOrder_eq_natCast (n k : ℕ) :
    besselOrder n k = (((n + 2 * k : ℕ) : ℝ) - 1) / 2 := by
  unfold besselOrder; push_cast; ring

theorem besselOrder_add_one_eq_natCast (n k : ℕ) :
    besselOrder n k + 1 = (((n + 2 * k + 2 : ℕ) : ℝ) - 1) / 2 := by
  unfold besselOrder; push_cast; ring

/-- `G_k` splits into the integrals of `R^{m−1} u_k²` and `R^{m−1} v_k²`, each of Weber's form. -/
theorem diracEigenGaussDenom_eq_add (hn : 1 ≤ n) (μ : ℝ) (k : ℕ) :
    diracEigenGaussDenom n μ k =
      (∫ R in Ioi (0 : ℝ), R ^ (n + 2 * k) * Real.exp (-R ^ 2 / 2) *
        normalizedBessel ((((n + 2 * k : ℕ) : ℝ) - 1) / 2) (μ ^ 2 * R ^ 2) ^ 2) +
      μ ^ 2 / 4 * ∫ R in Ioi (0 : ℝ), R ^ (n + 2 * k + 2) * Real.exp (-R ^ 2 / 2) *
        normalizedBessel ((((n + 2 * k + 2 : ℕ) : ℝ) - 1) / 2) (μ ^ 2 * R ^ 2) ^ 2 := by
  have h1 := integrableOn_pow_mul_exp_mul_normalizedBessel_sq (N := n + 2 * k) (by omega)
    (sq_nonneg μ)
  have h2 := integrableOn_pow_mul_exp_mul_normalizedBessel_sq (N := n + 2 * k + 2) (by omega)
    (sq_nonneg μ)
  rw [← integral_const_mul, ← integral_add h1 (h2.const_mul _), diracEigenGaussDenom]
  refine setIntegral_congr_fun measurableSet_Ioi fun R _ => ?_
  simp only [modeRadialU, modeRadialV, eigenRadialA, eigenRadialB, ← besselOrder_eq_natCast,
    ← besselOrder_add_one_eq_natCast]
  ring

/-- **`G_k` by Weber's second exponential integral** [BSVA, proof of Theorem 2.2, p. 11]:
`G_k = (2^ν/Γ(ν + 1)) ₁F₁(ν + 1/2; 2ν + 1; −2λ²) + (λ²/4)(2^{ν+1}/Γ(ν + 2)) ₁F₁(ν + 3/2; 2ν + 3;
−2λ²)`, `ν = ν_k`, written with `N = m − 1 + 2k = 2ν + 1`. -/
theorem diracEigenGaussDenom_eq (hn : 1 ≤ n) (μ : ℝ) (k : ℕ) :
    diracEigenGaussDenom n μ k =
      2 ^ ((((n + 2 * k : ℕ) : ℝ) - 1) / 2) / Real.Gamma ((((n + 2 * k : ℕ) : ℝ) + 1) / 2) *
          kummerM (((n + 2 * k : ℕ) : ℝ) / 2) (n + 2 * k : ℕ) (-(2 * μ ^ 2)) +
        μ ^ 2 / 4 * (2 ^ ((((n + 2 * k + 2 : ℕ) : ℝ) - 1) / 2) /
          Real.Gamma ((((n + 2 * k + 2 : ℕ) : ℝ) + 1) / 2) *
          kummerM (((n + 2 * k + 2 : ℕ) : ℝ) / 2) (n + 2 * k + 2 : ℕ) (-(2 * μ ^ 2))) := by
  rw [diracEigenGaussDenom_eq_add hn, integral_pow_mul_exp_mul_normalizedBessel_sq (by omega),
    integral_pow_mul_exp_mul_normalizedBessel_sq (by omega)]

/-- **A lower bound for `G_k`**: `G_k ≥ (2^{ν_k}/Γ(ν_k + 1)) e^{−2λ²}`
(`le_integral_pow_mul_exp_mul_normalizedBessel_sq`). -/
theorem le_diracEigenGaussDenom (hn : 1 ≤ n) (μ : ℝ) (k : ℕ) :
    2 ^ besselOrder n k / Real.Gamma (besselOrder n k + 1) * Real.exp (-(2 * μ ^ 2)) ≤
      diracEigenGaussDenom n μ k := by
  rw [diracEigenGaussDenom_eq_add hn, ← besselOrder_eq_natCast]
  have h1 := le_integral_pow_mul_exp_mul_normalizedBessel_sq (N := n + 2 * k) (by omega)
    (sq_nonneg μ)
  have h2 : 0 ≤ ∫ R in Ioi (0 : ℝ), R ^ (n + 2 * k + 2) * Real.exp (-R ^ 2 / 2) *
      normalizedBessel ((((n + 2 * k + 2 : ℕ) : ℝ) - 1) / 2) (μ ^ 2 * R ^ 2) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun R hR => by
      have : (0 : ℝ) < R := hR
      positivity
  have e1 : (((n + 2 * k : ℕ) : ℝ) + 1) / 2 = besselOrder n k + 1 := by
    rw [besselOrder_eq_natCast]; ring
  rw [e1, ← besselOrder_eq_natCast] at h1
  have := mul_nonneg (by positivity : (0 : ℝ) ≤ μ ^ 2 / 4) h2
  linarith

theorem diracEigenGaussDenom_pos (hn : 1 ≤ n) (μ : ℝ) (k : ℕ) : 0 < diracEigenGaussDenom n μ k :=
  lt_of_lt_of_le (by
    have := Real.Gamma_pos_of_pos (show 0 < besselOrder n k + 1 by
      linarith [neg_one_lt_besselOrder n k])
    positivity) (le_diracEigenGaussDenom hn μ k)

/-! ## The kernel -/

/-- `Q_k = G_k⁻¹ M_k (u_k(ρ) − v_k(ρ) ω′)`, `M_k|_S = K_k(·, ω′)`. -/
def diracEigenGaussPoly (μ : ℝ) (k : ℕ) (ρ : ℝ) (w : unitSphere (n + 1)) :
    CliffordPolynomial (n + 1) :=
  (diracEigenSzegoDenom n μ k / diracEigenGaussDenom n μ k) • diracEigenSzegoPoly μ k ρ w

theorem diracEigenGaussPoly_mem (μ : ℝ) (k : ℕ) (ρ : ℝ) (w : unitSphere (n + 1)) :
    diracEigenGaussPoly μ k ρ w ∈ homogeneousMonogenicSubmodule (n + 1) k :=
  Submodule.smul_mem _ _ (diracEigenSzegoPoly_mem μ k ρ w)

theorem sphereRestrict_diracEigenGaussPoly (μ : ℝ) (k : ℕ) (ρ : ℝ) (w η : unitSphere (n + 1)) :
    sphereRestrict (n + 1) (diracEigenGaussPoly μ k ρ w) η =
      (diracEigenGaussDenom n μ k)⁻¹ • (monogenicBasisKernel (n + 1) k η w *
        (modeRadialU n μ k ρ • (1 : EuclideanCliffordAlgebra (n + 1)) -
          modeRadialV n μ k ρ • ι₁ (𝔢 w))) := by
  rw [diracEigenGaussPoly, map_smul, Pi.smul_apply, sphereRestrict_diracEigenSzegoPoly,
    smul_smul]
  congr 1
  have := (diracEigenSzegoDenom_pos (n := n) μ k).ne'
  rw [div_eq_mul_inv, mul_comm (diracEigenSzegoDenom n μ k), mul_assoc, mul_inv_cancel₀ this,
    mul_one]

/-- **The Bergman kernel** `K_λ(ρω′, x) = ∑_k [α_k(|x|²) − x β_k(|x|²)] Q_k(x)` of
`WL₂(ℝ^m, e^{−r²/2})` [BSVA, Theorem 2.2]. -/
def diracEigenGaussKernel (μ ρ : ℝ) (w : unitSphere (n + 1)) :
    EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
  diracEigenModeSum μ fun k => diracEigenGaussPoly μ k ρ w

theorem diracEigenMode_diracEigenGaussPoly (μ : ℝ) (k : ℕ) (ρ R : ℝ)
    (w η : unitSphere (n + 1)) :
    diracEigenMode μ k (diracEigenGaussPoly μ k ρ w) (R • 𝔢 η) =
      (modeRadialU n μ k R • (1 : EuclideanCliffordAlgebra (n + 1)) +
          modeRadialV n μ k R • ι₁ (𝔢 η)) *
        sphereRestrict (n + 1) (diracEigenGaussPoly μ k ρ w) η := by
  rw [diracEigenMode_smul_apply μ ((mem_homogeneousMonogenicSubmodule _).1
    (diracEigenGaussPoly_mem μ k ρ w)).1, sphereRestrict_apply, sphereRestrict_apply,
    cliffordPolynomialRealize_polynomialPosition, add_mul, smul_mul_assoc, one_mul,
    smul_mul_assoc]
  rfl

theorem cliffordConj_diracEigenMode_diracEigenGaussPoly (μ : ℝ) (k : ℕ) (ρ R : ℝ)
    (w η : unitSphere (n + 1)) :
    cliffordConj (diracEigenMode μ k (diracEigenGaussPoly μ k ρ w) (R • 𝔢 η)) =
      (diracEigenGaussDenom n μ k)⁻¹ • ((modeRadialU n μ k ρ •
          (1 : EuclideanCliffordAlgebra (n + 1)) + modeRadialV n μ k ρ • ι₁ (𝔢 w)) *
        monogenicBasisKernel (n + 1) k w η * (modeRadialU n μ k R •
          (1 : EuclideanCliffordAlgebra (n + 1)) - modeRadialV n μ k R • ι₁ (𝔢 η))) := by
  rw [diracEigenMode_diracEigenGaussPoly, sphereRestrict_diracEigenGaussPoly, cliffordConj_mul,
    map_smul, cliffordConj_mul, cliffordConj_monogenicBasisKernel]
  simp only [map_add, map_sub, map_smul, cliffordConj_one, cliffordConj_ι]
  simp only [smul_neg, sub_neg_eq_add, ← sub_eq_add_neg, smul_mul_assoc, mul_assoc]

/-- **The bound of the modes of the kernel**, `m ≥ 2`, `ρ ≥ 0`:
`|[α_k − x β_k] Q_k(x)| ≤ D (1 + |x|) (c|x|)^k/k!` with `c = eρ/2`: `G_k⁻¹ ≤ Γ(ν_k + 1) e^{2λ²}/2^k`
(`le_diracEigenGaussDenom`), `Γ(ν_k + 1)|u_k(s)|, Γ(ν_k + 1)|v_k(s)| = O(s^k (1 + s))`,
`Γ(ν_k + 1) ≥ Γ(ν_0 + 1) k!` and `(k + 1)^p ≤ p! e^{k+1}`. -/
theorem exists_bound_diracEigenGaussMode (hn : 1 ≤ n) (μ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (w : unitSphere (n + 1)) : ∃ D : ℝ, 0 ≤ D ∧ ∀ k x,
      ‖𝔈 (diracEigenMode μ k (diracEigenGaussPoly μ k ρ w) x)‖ ≤
        D * (1 + euclideanNorm x) * ((Real.exp 1 * ρ / 2 * euclideanNorm x) ^ k / k.factorial) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_coord_ι_mul_le (n := n)
  obtain ⟨A, hA0, hA⟩ := exists_norm_monogenicBasisKernel_le_pow hn
  set CM := ‖cliffordMulCoord (n + 1)‖
  set E1 := ‖𝔈 (1 : EuclideanCliffordAlgebra (n + 1))‖
  have hCM : 0 ≤ CM := norm_nonneg (cliffordMulCoord (n + 1))
  have hE1 : 0 ≤ E1 := norm_nonneg _
  set C2 := 1 + C * |μ| / 2
  have hC2 : 1 ≤ C2 := by simp only [C2]; have := abs_nonneg μ; nlinarith
  set e2 := Real.exp (2 * μ ^ 2)
  set G0 := Real.Gamma (besselOrder n 0 + 1)
  have hG0 : 0 < G0 := Real.Gamma_pos_of_pos (by linarith [neg_one_lt_besselOrder n 0])
  set p := 2 * n + 2
  set D := C2 ^ 2 * (1 + ρ) * e2 * (CM * A * E1) * ((p.factorial : ℝ) * Real.exp 1) / G0
  refine ⟨D, by positivity, fun k x => ?_⟩
  obtain ⟨u, hu⟩ := exists_polar_unitSphere x
  set s := euclideanNorm x
  have hs : 0 ≤ s := euclideanNorm_nonneg x
  rw [hu]
  set G := Real.Gamma (besselOrder n k + 1)
  have hG : 0 < G := Real.Gamma_pos_of_pos (by linarith [neg_one_lt_besselOrder n k])
  set E := diracEigenGaussDenom n μ k
  have hE := diracEigenGaussDenom_pos hn μ k
  set Y := |modeRadialU n μ k s| + C * |modeRadialV n μ k s|
  set X := |modeRadialU n μ k ρ| + C * |modeRadialV n μ k ρ|
  have hY0 : 0 ≤ Y := by positivity
  have hX0 : 0 ≤ X := by positivity
  set K := CM * (A * ((k : ℝ) + 1) ^ p) * E1
  have hK0 : 0 ≤ K := by positivity
  -- the bound of the coefficient polynomial on the sphere
  have hQ : ‖𝔈 (sphereRestrict (n + 1) (diracEigenGaussPoly μ k ρ w) u)‖ ≤ E⁻¹ * (K * X) := by
    have hc := norm_coord_smul_one_add_le hC (modeRadialU n μ k ρ) (-modeRadialV n μ k ρ) w
    rw [abs_neg, neg_smul, ← sub_eq_add_neg] at hc
    rw [sphereRestrict_diracEigenGaussPoly, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 hE.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hE.le)
    refine (norm_euclideanCliffordCoordinateEquiv_mul_le _ _).trans ?_
    calc CM * ‖𝔈 (monogenicBasisKernel (n + 1) k u w)‖ * ‖𝔈 (modeRadialU n μ k ρ •
          (1 : EuclideanCliffordAlgebra (n + 1)) - modeRadialV n μ k ρ • ι₁ (𝔢 w))‖
        ≤ CM * (A * ((k : ℝ) + 1) ^ p) * (X * E1) := by
          gcongr
          exact hA k u w
      _ = K * X := by simp only [K]; ring
  have hm := (norm_coord_diracEigenMode_le_sup hC μ ((mem_homogeneousMonogenicSubmodule _).1
    (diracEigenGaussPoly_mem μ k ρ w)).1 s u).trans (mul_le_mul_of_nonneg_left hQ hY0)
  refine hm.trans ?_
  -- the radial bounds
  have hGY : G * Y ≤ s ^ k * C2 * (1 + s) := by
    have h1 := gamma_mul_abs_modeRadialU_le hn μ k hs
    have h2 := gamma_mul_abs_modeRadialV_le hn μ k hs
    have h3 := mul_le_mul_of_nonneg_left h2 hC0
    have hsk := pow_nonneg hs k
    simp only [Y, C2]
    rw [pow_succ] at h3
    have : 0 ≤ C * |μ| / 2 := by positivity
    nlinarith
  have hGX : G * X ≤ ρ ^ k * C2 * (1 + ρ) := by
    have h1 := gamma_mul_abs_modeRadialU_le hn μ k hρ
    have h2 := gamma_mul_abs_modeRadialV_le hn μ k hρ
    have h3 := mul_le_mul_of_nonneg_left h2 hC0
    have hρk := pow_nonneg hρ k
    simp only [X, C2]
    rw [pow_succ] at h3
    have : 0 ≤ C * |μ| / 2 := by positivity
    nlinarith
  have hEinv : E⁻¹ ≤ G * e2 / 2 ^ k := by
    have h := le_diracEigenGaussDenom hn μ k
    have h2k : (2 : ℝ) ^ k ≤ 2 ^ besselOrder n k := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      unfold besselOrder
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hlow : 2 ^ k / G * Real.exp (-(2 * μ ^ 2)) ≤ E := by
      refine le_trans ?_ h
      gcongr
    rw [inv_le_comm₀ hE (by positivity)]
    refine le_trans (le_of_eq ?_) hlow
    simp only [e2]
    rw [Real.exp_neg]
    field_simp
  have hpoly : ((k : ℝ) + 1) ^ p ≤ (p.factorial : ℝ) * Real.exp 1 ^ (k + 1) := by
    have h := Real.pow_div_factorial_le_exp (x := (k : ℝ) + 1) (by positivity) p
    rw [Real.exp_one_pow]
    push_cast
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have hfac : G0 * (k.factorial : ℝ) ≤ G := gamma_mul_factorial_le_gamma_besselOrder hn k
  have hkf : (0 : ℝ) < k.factorial := by positivity
  calc Y * (E⁻¹ * (K * X)) = (G * Y) * (G * X) * (E⁻¹ * K) / G ^ 2 := by field_simp
    _ ≤ (s ^ k * C2 * (1 + s)) * (ρ ^ k * C2 * (1 + ρ)) * ((G * e2 / 2 ^ k) * K) / G ^ 2 := by
        gcongr
    _ = (s ^ k * C2 * (1 + s)) * (ρ ^ k * C2 * (1 + ρ)) * e2 * K / (2 ^ k * G) := by
        field_simp
    _ ≤ (s ^ k * C2 * (1 + s)) * (ρ ^ k * C2 * (1 + ρ)) * e2 *
          (CM * (A * ((p.factorial : ℝ) * Real.exp 1 ^ (k + 1))) * E1) /
            (2 ^ k * (G0 * (k.factorial : ℝ))) := by
        have hK' : K ≤ CM * (A * ((p.factorial : ℝ) * Real.exp 1 ^ (k + 1))) * E1 := by
          simp only [K]; gcongr
        gcongr
    _ = D * (1 + s) * ((Real.exp 1 * ρ / 2 * s) ^ k / k.factorial) := by
        simp only [D, div_pow, mul_pow]
        field_simp
        ring

/-- The series of the kernel converges at every point of `ℝ^m`. -/
theorem hasSum_diracEigenGaussKernel (hn : 1 ≤ n) (μ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (w : unitSphere (n + 1)) (x : EuclideanPoint (n + 1)) :
    HasSum (fun k => 𝔈 (diracEigenMode μ k (diracEigenGaussPoly μ k ρ w) x))
      (𝔈 (diracEigenGaussKernel μ ρ w x)) := by
  obtain ⟨D, -, hb⟩ := exists_bound_diracEigenGaussMode hn μ hρ w
  rw [diracEigenGaussKernel, diracEigenModeSum, LinearEquiv.apply_symm_apply]
  exact (Summable.of_norm_bounded (hasSum_mul_pow_div_factorial D _ _).summable
    fun k => hb k x).hasSum

/-- **The growth of the kernel**: `|K_λ(ρω′, x)| ≤ D (1 + |x|) e^{c|x|}`, `c = eρ/2`. -/
theorem exists_norm_diracEigenGaussKernel_le (hn : 1 ≤ n) (μ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (w : unitSphere (n + 1)) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x,
      ‖𝔈 (diracEigenGaussKernel μ ρ w x)‖ ≤
        D * (1 + euclideanNorm x) * Real.exp (Real.exp 1 * ρ / 2 * euclideanNorm x) := by
  obtain ⟨D, hD, hb⟩ := exists_bound_diracEigenGaussMode hn μ hρ w
  exact ⟨D, hD, fun x => (hasSum_diracEigenGaussKernel hn μ hρ w x).norm_le_of_bounded
    (hasSum_mul_pow_div_factorial D _ _) fun k => hb k x⟩

/-- `diracEigen_of_normalOnUnitBall` for `diracEigenModeSum`. -/
theorem diracEigen_diracEigenModeSum {μ : ℝ} {P : ℕ → CliffordPolynomial (n + 1)}
    (hP : ∀ k, P k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hN : NormalOnUnitBall fun k => diracEigenMode μ k (P k)) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => 𝔈 (diracEigenModeSum μ P x))
        {x | euclideanNormSq x < 1} ∧
      EqOn (smoothDirac (diracEigenModeSum μ P)) (fun x => μ • diracEigenModeSum μ P x)
        {x | euclideanNormSq x < 1} :=
  diracEigen_of_normalOnUnitBall hP hN

/-- **The kernel is an eigenfunction in `ℝ^m`**: for `T > 0`, `K_λ(ρω′, T ·)` is a normally
convergent series of modes for `Tλ` in the unit ball (`diracEigen_of_normalOnUnitBall`). -/
theorem diracEigen_diracEigenGaussKernel (hn : 1 ≤ n) (μ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (w : unitSphere (n + 1)) :
    ContDiff ℝ 1 (fun x => 𝔈 (diracEigenGaussKernel μ ρ w x)) ∧
      ∀ x, smoothDirac (diracEigenGaussKernel μ ρ w) x = μ • diracEigenGaussKernel μ ρ w x := by
  obtain ⟨D, hD, hb⟩ := exists_bound_diracEigenGaussMode hn μ hρ w
  set c := Real.exp 1 * ρ / 2
  have hc : 0 ≤ c := by positivity
  set Q : ℕ → CliffordPolynomial (n + 1) := fun k => diracEigenGaussPoly μ k ρ w
  have hQh : ∀ k, Q k ∈ homogeneousCliffordSubmodule (n + 1) k := fun k =>
    ((mem_homogeneousMonogenicSubmodule _).1 (diracEigenGaussPoly_mem μ k ρ w)).1
  set K := diracEigenGaussKernel μ ρ w
  have key : ∀ T : ℝ, 0 < T →
      (∀ y, K (T • y) = diracEigenModeSum (T * μ) (fun k => T ^ k • Q k) y) ∧
        NormalOnUnitBall (fun k => diracEigenMode (T * μ) k (T ^ k • Q k)) := by
    intro T hT
    have hm : ∀ k y, diracEigenMode (T * μ) k (T ^ k • Q k) y =
        diracEigenMode μ k (Q k) (T • y) := fun k y => by
      rw [diracEigenMode_smul, diracEigenMode_apply_smul μ T (hQh k)]
    refine ⟨fun y => ?_, fun r hr => ?_⟩
    · simp only [K, diracEigenGaussKernel, diracEigenModeSum, hm]
      rfl
    · refine ⟨fun k => D * (1 + T) * ((c * T) ^ k / k.factorial),
        (hasSum_mul_pow_div_factorial D T c).summable, fun k y hy => ?_⟩
      show ‖𝔈 (diracEigenMode (T * μ) k (T ^ k • Q k) y)‖ ≤ _
      rw [hm]
      refine (hb k _).trans ?_
      have hTy : euclideanNorm (T • y) ≤ T := by
        rw [euclideanNorm_smul, abs_of_pos hT]
        have := euclideanNorm_nonneg y
        nlinarith
      have h0 := euclideanNorm_nonneg (T • y)
      show _ ≤ D * (1 + T) * ((c * T) ^ k / k.factorial)
      gcongr
  have hloc : ∀ x, ContDiffAt ℝ 1 (fun z => 𝔈 (K z)) x ∧ smoothDirac K x = μ • K x := by
    intro x
    set T := euclideanNorm x + 1
    have hT0 : 0 < T := by linarith [euclideanNorm_nonneg x]
    obtain ⟨hK, hN⟩ := key T hT0
    obtain ⟨hcd', hDT⟩ := diracEigen_diracEigenModeSum
      (fun k => Submodule.smul_mem _ _ (diracEigenGaussPoly_mem (n := n) μ k ρ w)) hN
    set KT := diracEigenModeSum (T * μ) (fun k => T ^ k • Q k)
    have hfun : K = fun z => KT (T⁻¹ • z) := funext fun z => by
      rw [← hK, smul_inv_smul₀ hT0.ne']
    have hy : euclideanNormSq (T⁻¹ • x) < 1 := by
      refine euclideanNormSq_lt_one_of_le (r := euclideanNorm x / T)
        ((div_lt_one hT0).2 (by linarith)) ?_
      rw [euclideanNorm_smul, abs_of_pos (inv_pos.2 hT0), inv_mul_eq_div]
    have hB : IsOpen {y : EuclideanPoint (n + 1) | euclideanNormSq y < 1} :=
      isOpen_lt (contDiff_euclideanNormSq (k := 0)).continuous continuous_const
    have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => 𝔈 (KT y)) (T⁻¹ • x) :=
      hcd'.contDiffAt (hB.mem_nhds hy)
    have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : EuclideanPoint (n + 1) => T⁻¹ • z) x :=
      contDiffAt_id.const_smul T⁻¹
    have hDT' : smoothDirac KT (T⁻¹ • x) = (T * μ) • KT (T⁻¹ • x) := hDT hy
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact (h1.comp x h2).of_le (by simp)
    · rw [hfun, smoothDirac_comp_smul, hDT', smul_smul, ← mul_assoc, inv_mul_cancel₀ hT0.ne',
        one_mul]
  exact ⟨contDiff_iff_contDiffAt.2 fun x => (hloc x).1, fun x => (hloc x).2⟩

/-- `e^{−|x|²/2} (1 + |x|)² e^{a|x|}` is integrable on `ℝ^m`. -/
theorem integrable_exp_neg_sq_mul_one_add_sq_mul_exp (a : ℝ) :
    Integrable (fun x : EuclideanPoint (n + 1) => Real.exp (-(euclideanNormSq x / 2)) *
      ((1 + euclideanNorm x) ^ 2 * Real.exp (a * euclideanNorm x))) := by
  set g : ℝ → ℝ := fun r => Real.exp (-(r ^ 2 / 2)) * ((1 + r) ^ 2 * Real.exp (a * r))
  have e : (fun x : EuclideanPoint (n + 1) => Real.exp (-(euclideanNormSq x / 2)) *
      ((1 + euclideanNorm x) ^ 2 * Real.exp (a * euclideanNorm x))) =
      fun x => g (euclideanNorm x) := funext fun x => by
    simp only [g, sq_euclideanNorm]
  rw [e, integrable_radial_iff (by omega), Nat.add_sub_cancel]
  have hs1 := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 4) (by norm_num) (s := (n : ℝ))
    (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
  have hs2 := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 4) (by norm_num)
    (s := ((n + 2 : ℕ) : ℝ))
    (by have := (Nat.cast_nonneg (n + 2) : (0 : ℝ) ≤ (n + 2 : ℕ)); linarith)
  refine ((hs1.add hs2).const_mul (2 * Real.exp (a ^ 2))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)).restrict
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_))
  have hr0 : (0 : ℝ) < r := hr
  simp only [Real.rpow_natCast, smul_eq_mul, g, Pi.add_apply]
  have h1 : Real.exp (-(r ^ 2 / 2)) * Real.exp (a * r) ≤
      Real.exp (a ^ 2) * Real.exp (-(1 / 4) * r ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (r / 2 - a)])
  have h2 : (1 + r) ^ 2 ≤ 2 * (1 + r ^ 2) := by nlinarith [sq_nonneg (r - 1)]
  rw [Real.norm_of_nonneg (by positivity)]
  have hrn := pow_nonneg hr0.le n
  calc r ^ n * (Real.exp (-(r ^ 2 / 2)) * ((1 + r) ^ 2 * Real.exp (a * r)))
      = r ^ n * (1 + r) ^ 2 * (Real.exp (-(r ^ 2 / 2)) * Real.exp (a * r)) := by ring
    _ ≤ r ^ n * (2 * (1 + r ^ 2)) * (Real.exp (a ^ 2) * Real.exp (-(1 / 4) * r ^ 2)) := by
        gcongr
    _ = 2 * Real.exp (a ^ 2) * (r ^ n * Real.exp (-(1 / 4) * r ^ 2) +
          r ^ (n + 2) * Real.exp (-(1 / 4) * r ^ 2)) := by ring

/-- **`K_λ(ρω′, ·) ∈ WL₂(ℝ^m, e^{−r²/2})`** [BSVA, Theorem 2.2], `m ≥ 2`, `ρ ≥ 0`. -/
theorem isDiracEigenGaussL2_diracEigenGaussKernel (hn : 1 ≤ n) (μ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (w : unitSphere (n + 1)) : IsDiracEigenGaussL2 μ (diracEigenGaussKernel μ ρ w) := by
  obtain ⟨hcd, hD⟩ := diracEigen_diracEigenGaussKernel hn μ hρ w
  obtain ⟨D, hD0, hb⟩ := exists_norm_diracEigenGaussKernel_le hn μ hρ w
  refine ⟨hcd, hD, ?_⟩
  set c := Real.exp 1 * ρ / 2
  set c0 := ‖(cliffordSelfCoordEquiv (n + 1) : EuclideanCliffordCoordinates (n + 1) →L[ℝ]
    CliffordSelf (n + 1))‖
  have hmeas : Continuous fun x => Real.exp (-(euclideanNormSq x / 2)) *
      ‖CliffordSelf.ofCl (diracEigenGaussKernel μ ρ w x)‖ ^ 2 := by
    have h1 : Continuous fun x => cliffordSelfCoordEquiv (n + 1)
        (𝔈 (diracEigenGaussKernel μ ρ w x)) :=
      (cliffordSelfCoordEquiv (n + 1)).continuous.comp hcd.continuous
    have h2 := ((contDiff_euclideanNormSq (k := 0)).continuous.div_const 2).neg.rexp.mul
      (h1.norm.pow 2)
    refine h2.congr fun x => ?_
    simp only [ofCl_eq_cliffordSelfCoordEquiv, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply]
  refine ((integrable_exp_neg_sq_mul_one_add_sq_mul_exp (n := n) (2 * c)).const_mul
    ((c0 * D) ^ 2)).mono' hmeas.aestronglyMeasurable (.of_forall fun x => ?_)
  have hofCl : ‖CliffordSelf.ofCl (diracEigenGaussKernel μ ρ w x)‖ ≤
      c0 * (D * (1 + euclideanNorm x) * Real.exp (c * euclideanNorm x)) := by
    rw [ofCl_eq_cliffordSelfCoordEquiv]
    exact ((cliffordSelfCoordEquiv (n + 1) : EuclideanCliffordCoordinates (n + 1) →L[ℝ]
      CliffordSelf (n + 1)).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _))
  have hs := euclideanNorm_nonneg x
  rw [Real.norm_of_nonneg (by positivity)]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hofCl 2
  calc Real.exp (-(euclideanNormSq x / 2)) * ‖CliffordSelf.ofCl (diracEigenGaussKernel μ ρ w x)‖ ^ 2
      ≤ Real.exp (-(euclideanNormSq x / 2)) *
          (c0 * (D * (1 + euclideanNorm x) * Real.exp (c * euclideanNorm x))) ^ 2 := by gcongr
    _ = (c0 * D) ^ 2 * (Real.exp (-(euclideanNormSq x / 2)) *
          ((1 + euclideanNorm x) ^ 2 * Real.exp (2 * c * euclideanNorm x))) := by
        rw [show 2 * c * euclideanNorm x = c * euclideanNorm x + c * euclideanNorm x by ring,
          Real.exp_add]
        ring

/-! ## The reproducing property -/

/-- **The coordinates of `(g, f) = ∫ e^{−r²/2} \overline{g} f`**. -/
theorem coord_diracEigenGaussInner {m : ℕ} (g f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    euclideanCliffordCoordinateEquiv m (diracEigenGaussInner g f) =
      ∫ x, Real.exp (-(euclideanNormSq x / 2)) •
        euclideanCliffordCoordinateEquiv m (cliffordConj (g x) * f x) := by
  have h := (cliffordSelfCoordEquiv m).symm.integral_comp_comm (μ := volume)
    (fun x => Real.exp (-(euclideanNormSq x / 2)) •
      cliffordSelfConjMul (cliffordSelfConj m (CliffordSelf.ofCl (g x)))
      (cliffordSelfConj m (CliffordSelf.ofCl (f x))))
  refine h.symm.trans (integral_congr_ae (.of_forall fun x => ?_))
  beta_reduce
  rw [map_smul]
  show Real.exp (-(euclideanNormSq x / 2)) • euclideanCliffordCoordinateEquiv m
    (cliffordConj (g x) * cliffordConj (cliffordConj (f x))) = _
  rw [cliffordConj_cliffordConj]

theorem norm_coord_cliffordConj_mul_le {m : ℕ} (a b : EuclideanCliffordAlgebra m) :
    ‖euclideanCliffordCoordinateEquiv m (cliffordConj a * b)‖ ≤
      ‖cliffordMulCoord m‖ * ‖cliffordConjCoord m‖ * ‖euclideanCliffordCoordinateEquiv m a‖ *
        ‖euclideanCliffordCoordinateEquiv m b‖ := by
  refine (norm_euclideanCliffordCoordinateEquiv_mul_le _ _).trans ?_
  rw [← cliffordConjCoord_apply]
  have h1 := (cliffordConjCoord m).le_opNorm (euclideanCliffordCoordinateEquiv m a)
  calc ‖cliffordMulCoord m‖ * ‖cliffordConjCoord m (euclideanCliffordCoordinateEquiv m a)‖ *
        ‖euclideanCliffordCoordinateEquiv m b‖
      ≤ ‖cliffordMulCoord m‖ * (‖cliffordConjCoord m‖ * ‖euclideanCliffordCoordinateEquiv m a‖) *
        ‖euclideanCliffordCoordinateEquiv m b‖ := by gcongr
    _ = _ := by ring

/-- `e^{−|x|²/2} D (1 + |x|) e^{a|x|} |f(x)|` is integrable for `f ∈ WL₂(ℝ^m, e^{−r²/2})`, by
`2uv ≤ u² + v²` (`integrable_exp_neg_sq_mul_one_add_sq_mul_exp`). -/
theorem IsDiracEigenGaussL2.integrable_mul_norm_coord {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : IsDiracEigenGaussL2 μ f)
    (D a : ℝ) :
    Integrable fun x => Real.exp (-(euclideanNormSq x / 2)) *
      (D * (1 + euclideanNorm x) * Real.exp (a * euclideanNorm x) * ‖𝔈 (f x)‖) := by
  set c0 := ‖(cliffordSelfCoordEquiv (n + 1)).symm.toContinuousLinearMap‖
  have hcont : Continuous fun x => Real.exp (-(euclideanNormSq x / 2)) *
      (D * (1 + euclideanNorm x) * Real.exp (a * euclideanNorm x) * ‖𝔈 (f x)‖) := by
    have h1 : Continuous fun x : EuclideanPoint (n + 1) => euclideanNormSq x :=
      (contDiff_euclideanNormSq (k := 0)).continuous
    have h2 : Continuous fun x : EuclideanPoint (n + 1) => euclideanNorm x :=
      h1.sqrt
    have h3 : Continuous fun x => 𝔈 (f x) := hf.1.continuous
    fun_prop
  refine (((integrable_exp_neg_sq_mul_one_add_sq_mul_exp (n := n) (2 * a)).const_mul
    (D ^ 2)).add (hf.2.2.const_mul (c0 ^ 2))).div_const 2 |>.mono' hcont.aestronglyMeasurable
    (.of_forall fun x => ?_)
  have hN : ‖𝔈 (f x)‖ ≤ c0 * ‖CliffordSelf.ofCl (f x)‖ := by
    have h1 : 𝔈 (f x) = (cliffordSelfCoordEquiv (n + 1)).symm (CliffordSelf.ofCl (f x)) := by
      rw [ofCl_eq_cliffordSelfCoordEquiv, ContinuousLinearEquiv.symm_apply_apply]
    rw [h1]
    exact (cliffordSelfCoordEquiv (n + 1)).symm.toContinuousLinearMap.le_opNorm _
  set s := euclideanNorm x
  set e := Real.exp (-(euclideanNormSq x / 2))
  have he : 0 ≤ e := (Real.exp_pos _).le
  set B := D * (1 + s) * Real.exp (a * s)
  have hB2 : B ^ 2 = D ^ 2 * ((1 + s) ^ 2 * Real.exp (2 * a * s)) := by
    simp only [B]
    rw [show 2 * a * s = a * s + a * s by ring, Real.exp_add]
    ring
  rw [Real.norm_eq_abs]
  have hNn := norm_nonneg (𝔈 (f x))
  have hc0 : 0 ≤ c0 := by positivity
  have hN2 : ‖𝔈 (f x)‖ ^ 2 ≤ c0 ^ 2 * ‖CliffordSelf.ofCl (f x)‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hNn hN 2
  calc |e * (B * ‖𝔈 (f x)‖)| ≤ e * ((B ^ 2 + ‖𝔈 (f x)‖ ^ 2) / 2) := by
        rw [abs_mul, abs_of_nonneg he]
        refine mul_le_mul_of_nonneg_left ?_ he
        rw [abs_mul, abs_of_nonneg hNn]
        nlinarith [sq_nonneg (|B| - ‖𝔈 (f x)‖), sq_abs B]
    _ ≤ (D ^ 2 * (e * ((1 + s) ^ 2 * Real.exp (2 * a * s))) +
          c0 ^ 2 * (e * ‖CliffordSelf.ofCl (f x)‖ ^ 2)) / 2 := by
        rw [hB2]
        nlinarith [mul_le_mul_of_nonneg_left hN2 he]

/-- **Each mode is the integral of its term** [BSVA, proof of Theorem 2.2, pp. 10–12]:
`∫ e^{−|x|²/2} \overline{[α_k − x β_k] Q_k(x)} f(x) dV(x) = [α_k − x β_k] P_k (ρω′)`, in polar
coordinates with `∫₀^∞ R^{m−1} e^{−R²/2} (u_k² + v_k²) = G_k`. -/
theorem integral_diracEigenGaussMode (hn : 1 ≤ n) {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : IsDiracEigenGaussL2 μ f)
    {k : ℕ} {Pk : CliffordPolynomial (n + 1)} (hPk : Pk ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hproj : ∀ R : ℝ, 0 < R →
      sphericalMonogenicProjection (n + 1) k (hardySlice f R) =
          modeRadialU n μ k R • sphereRestrictL2 (n + 1) Pk ∧
        sphericalMonogenicPositionProjection (n + 1) k (hardySlice f R) =
          modeRadialV n μ k R • sphereRestrictL2 (n + 1) (polynomialPosition Pk))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (w : unitSphere (n + 1)) :
    ∫ x, Real.exp (-(euclideanNormSq x / 2)) •
        𝔈 (cliffordConj (diracEigenMode μ k (diracEigenGaussPoly μ k ρ w) x) * f x) =
      𝔈 (diracEigenMode μ k Pk (ρ • 𝔢 w)) := by
  set E := diracEigenGaussDenom n μ k
  have hE : 0 < E := diracEigenGaussDenom_pos hn μ k
  set X : EuclideanCliffordAlgebra (n + 1) := modeRadialU n μ k ρ •
    (1 : EuclideanCliffordAlgebra (n + 1)) + modeRadialV n μ k ρ • ι₁ (𝔢 w)
  set g := diracEigenMode μ k (diracEigenGaussPoly μ k ρ w)
  set h : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1) := fun x =>
    Real.exp (-(euclideanNormSq x / 2)) • 𝔈 (cliffordConj (g x) * f x)
  obtain ⟨D, hD, hb⟩ := exists_bound_diracEigenGaussMode hn μ hρ w
  set c := Real.exp 1 * ρ / 2
  have hgc : Continuous fun x => 𝔈 (g x) := (contDiff_diracEigenMode μ k _).continuous
  have hhint : Integrable h := by
    refine ((hf.integrable_mul_norm_coord (‖cliffordMulCoord (n + 1)‖ *
      ‖cliffordConjCoord (n + 1)‖ * D) c)).mono' ?_ (.of_forall fun x => ?_)
    · have h1 : Continuous fun x : EuclideanPoint (n + 1) => euclideanNormSq x :=
        (contDiff_euclideanNormSq (k := 0)).continuous
      have h3 : Continuous fun x => 𝔈 (f x) := hf.1.continuous
      have h4 : Continuous fun x => 𝔈 (cliffordConj (g x) * f x) := by
        have := continuousOn_coord_mul (n := n) (s := univ)
          (continuousOn_coord_conj (n := n) hgc.continuousOn) h3.continuousOn
        exact continuousOn_univ.1 this
      exact ((h1.div_const 2).neg.rexp.smul h4).aestronglyMeasurable
    · have hm : ‖𝔈 (g x)‖ ≤ D * (1 + euclideanNorm x) * Real.exp (c * euclideanNorm x) :=
        (hb k x).trans (by
          have := (hasSum_mul_pow_div_factorial D (euclideanNorm x) c)
          refine this.summable.le_tsum k (fun j _ => ?_) |>.trans (le_of_eq this.tsum_eq)
          have := euclideanNorm_nonneg x
          positivity)
      simp only [h, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul_of_nonneg_left ((norm_coord_cliffordConj_mul_le _ _).trans ?_)
        (Real.exp_pos _).le
      have := norm_nonneg (𝔈 (f x))
      calc ‖cliffordMulCoord (n + 1)‖ * ‖cliffordConjCoord (n + 1)‖ * ‖𝔈 (g x)‖ * ‖𝔈 (f x)‖
          ≤ ‖cliffordMulCoord (n + 1)‖ * ‖cliffordConjCoord (n + 1)‖ *
            (D * (1 + euclideanNorm x) * Real.exp (c * euclideanNorm x)) * ‖𝔈 (f x)‖ := by
            gcongr
        _ = _ := by ring
  rw [integral_eq_integral_Ioi_integral_unitSphere (by omega) hhint]
  set V : EuclideanCliffordCoordinates (n + 1) := 𝔈 (E⁻¹ • (X * sphereRestrict (n + 1) Pk w))
  have hinner : EqOn (fun R => R ^ (n + 1 - 1) • ∫ η, h (R • 𝔢 η) ∂sphereMeasure (n + 1))
      (fun R => (R ^ n * Real.exp (-R ^ 2 / 2) *
        (modeRadialU n μ k R ^ 2 + modeRadialV n μ k R ^ 2)) • V) (Ioi 0) := by
    intro R hR
    have hR0 : 0 < R := hR
    simp only [Nat.add_sub_cancel]
    have hslice : sphereL2Clifford (hardySlice f R) =ᵐ[sphereMeasure (n + 1)]
        fun η => f (R • 𝔢 η) := by
      have hc : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (R • 𝔢 u) :=
        hf.1.continuous.comp (((𝔢).continuous.comp continuous_subtype_val).const_smul R)
      rw [hardySlice_of_continuous hc]
      exact sphereL2Clifford_sphereDataL2_ae_eq _
    obtain ⟨hp1, hp2⟩ := hproj R hR0
    have hP := smul_sphereRestrict_eq_sphereIntegral_of_projection hp1 hp2 w
    set Z : unitSphere (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun η =>
      modeRadialU n μ k R • (1 : EuclideanCliffordAlgebra (n + 1)) -
        modeRadialV n μ k R • ι₁ (𝔢 η)
    have hZc : Continuous fun η => 𝔈 (Z η) := by
      have hL : Continuous fun η : unitSphere (n + 1) => 𝔈 (ι₁ (𝔢 η)) :=
        (LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ ι₁ ∘ₗ
          (𝔢).toLinearMap)).continuous.comp continuous_subtype_val
      simp only [Z, map_sub, map_smul]
      fun_prop
    have hint1 : Integrable (sphereCoordinates fun η => Z η *
        sphereL2Clifford (hardySlice f R) η) (sphereMeasure (n + 1)) :=
      integrable_sphereCoordinates_mul_of_continuous hZc
        (integrable_sphereCoordinates_sphereL2Clifford _)
    have hint2 : Integrable (sphereCoordinates fun η => monogenicBasisKernel (n + 1) k w η *
        (Z η * sphereL2Clifford (hardySlice f R) η)) (sphereMeasure (n + 1)) :=
      integrable_sphereCoordinates_mul_of_continuous
        (continuous_monogenicBasisKernel (N := n + 1) k w) hint1
    have hnorm : ∀ η : unitSphere (n + 1), euclideanNormSq (R • 𝔢 η) = R ^ 2 := fun η =>
      euclideanNormSq_smul_euclideanSpaceEquiv R η
    have hS : (∫ η, h (R • 𝔢 η) ∂sphereMeasure (n + 1)) =
        Real.exp (-(R ^ 2 / 2)) • 𝔈 (sphereIntegral fun η => (E⁻¹ • X) *
          (monogenicBasisKernel (n + 1) k w η * (Z η * sphereL2Clifford (hardySlice f R) η))) := by
      rw [euclideanCliffordCoordinateEquiv_sphereIntegral, ← integral_smul]
      refine integral_congr_ae ?_
      filter_upwards [hslice] with η hη
      simp only [h, g, hnorm, sphereCoordinates_apply, hη,
        cliffordConj_diracEigenMode_diracEigenGaussPoly, Z, X, smul_mul_assoc, mul_assoc]
      rfl
    rw [hS, sphereIntegral_mul_left _ hint2, ← hP, mul_smul_comm, smul_mul_assoc, map_smul,
      smul_smul, smul_smul]
    congr 1
    rw [neg_div]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_smul_const]
  change E • V = _
  rw [← map_smul, smul_smul, mul_inv_cancel₀ hE.ne', one_smul,
    diracEigenMode_smul_apply μ ((mem_homogeneousMonogenicSubmodule _).1 hPk).1,
    sphereRestrict_apply, sphereRestrict_apply, cliffordPolynomialRealize_polynomialPosition,
    add_mul, smul_mul_assoc, one_mul, smul_mul_assoc]
  rfl

/-- **The reproducing property** [BSVA, Theorem 2.2, pp. 9–12], `m ≥ 2`, `ρ ≥ 0`: for
`f ∈ WL₂(ℝ^m, e^{−r²/2})`, `f(ρω′) = (K_λ(ρω′, ·), f) =
∫ e^{−|x|²/2} \overline{K_λ(ρω′, x)} f(x) dV(x)`.  Each mode of the expansion of `f` in `ℝ^m`
(`exists_diracEigenMode_expansion_univ`) is the integral of its term
(`integral_diracEigenGaussMode`), and dominated convergence over the modes applies with the bound
`e^{−|x|²/2} D (1 + |x|) (c|x|)^k/k! |f(x)|` (`exists_bound_diracEigenGaussMode`). -/
theorem IsDiracEigenGaussL2.eq_diracEigenGaussInner_diracEigenGaussKernel (hn : 1 ≤ n) {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : IsDiracEigenGaussL2 μ f)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (w : unitSphere (n + 1)) :
    f (ρ • 𝔢 w) = diracEigenGaussInner (diracEigenGaussKernel μ ρ w) f := by
  obtain ⟨P, hP, hproj, hsum⟩ := exists_diracEigenMode_expansion_univ hn hf.1 hf.2.1
  have h1 := hsum (ρ • 𝔢 w)
  simp only [← fun k => integral_diracEigenGaussMode hn hf (hP k) (hproj k) hρ w] at h1
  obtain ⟨D, hD, hb⟩ := exists_bound_diracEigenGaussMode hn μ hρ w
  set c := Real.exp 1 * ρ / 2
  set cc := ‖cliffordMulCoord (n + 1)‖ * ‖cliffordConjCoord (n + 1)‖
  set g : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun k =>
    diracEigenMode μ k (diracEigenGaussPoly μ k ρ w)
  have hgc : ∀ k, Continuous fun x => 𝔈 (g k x) := fun k =>
    (contDiff_diracEigenMode μ k _).continuous
  have h3 : Continuous fun x => 𝔈 (f x) := hf.1.continuous
  have hE : Continuous fun x : EuclideanPoint (n + 1) => Real.exp (-(euclideanNormSq x / 2)) :=
    ((contDiff_euclideanNormSq (k := 0)).continuous.div_const 2).neg.rexp
  set bound : ℕ → EuclideanPoint (n + 1) → ℝ := fun k x =>
    Real.exp (-(euclideanNormSq x / 2)) * (cc * D * (1 + euclideanNorm x) *
      ((c * euclideanNorm x) ^ k / k.factorial) * ‖𝔈 (f x)‖)
  have hbsum : ∀ x, HasSum (fun k => bound k x) (Real.exp (-(euclideanNormSq x / 2)) *
      (cc * D * (1 + euclideanNorm x) * Real.exp (c * euclideanNorm x) * ‖𝔈 (f x)‖)) := fun x =>
    (((hasSum_mul_pow_div_factorial (cc * D) (euclideanNorm x) c).mul_right
      ‖𝔈 (f x)‖).mul_left _)
  have h2 := hasSum_integral_of_dominated_convergence (μ := volume)
    (F := fun k x => Real.exp (-(euclideanNormSq x / 2)) • 𝔈 (cliffordConj (g k x) * f x))
    (f := fun x => Real.exp (-(euclideanNormSq x / 2)) •
      𝔈 (cliffordConj (diracEigenGaussKernel μ ρ w x) * f x)) bound
    (fun k => by
      have h4 : Continuous fun x => 𝔈 (cliffordConj (g k x) * f x) := continuousOn_univ.1
        (continuousOn_coord_mul (n := n) (s := univ)
          (continuousOn_coord_conj (n := n) (hgc k).continuousOn) h3.continuousOn)
      exact (hE.smul h4).aestronglyMeasurable)
    (fun k => .of_forall fun x => by
      simp only [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, bound]
      refine mul_le_mul_of_nonneg_left ((norm_coord_cliffordConj_mul_le _ _).trans ?_)
        (Real.exp_pos _).le
      have := norm_nonneg (𝔈 (f x))
      calc cc * ‖𝔈 (g k x)‖ * ‖𝔈 (f x)‖
          ≤ cc * (D * (1 + euclideanNorm x) * ((c * euclideanNorm x) ^ k / k.factorial)) *
            ‖𝔈 (f x)‖ := by gcongr; exact hb k x
        _ = _ := by ring)
    (.of_forall fun x => (hbsum x).summable)
    (by
      simp only [fun x => (hbsum x).tsum_eq]
      exact hf.integrable_mul_norm_coord (cc * D) c)
    (.of_forall fun x => by
      have hs := hasSum_diracEigenGaussKernel hn μ hρ w x
      set L : EuclideanCliffordCoordinates (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1) :=
        (cliffordMulCoord (n + 1)).flip (𝔈 (f x)) ∘L cliffordConjCoord (n + 1)
      have hL : ∀ a, L (𝔈 a) = 𝔈 (cliffordConj a * f x) := fun a => by
        simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
          cliffordConjCoord_apply, cliffordMulCoord_apply]
      have := (hs.mapL L).const_smul (Real.exp (-(euclideanNormSq x / 2)))
      simp only [hL] at this
      exact this)
  rw [← coord_diracEigenGaussInner] at h2
  exact (𝔈).injective (h1.unique h2)

/-! ## The paper's Bessel–Kummer form -/

/-- **The paper's denominator** [BSVA, Theorem 2.2, p. 9]:
`λ^{2k+m−2}/(2^{k+m/2−1} Γ(k + m/2)) Φ(k + (m−1)/2; 2k + m − 1; −2λ²) +
λ^{2k+m}/(2^{k+m/2} Γ(k + m/2 + 1)) Φ(k + (m+1)/2; 2k + m + 1; −2λ²)`, `m = n + 1`. -/
def diracEigenGaussBesselDenom (n : ℕ) (μ : ℝ) (k : ℕ) : ℝ :=
  μ ^ (2 * k + (n + 1) - 2) / (2 ^ ((k : ℝ) + ((n + 1 : ℕ) : ℝ) / 2 - 1) *
      Real.Gamma ((k : ℝ) + ((n + 1 : ℕ) : ℝ) / 2)) *
    kummerM ((k : ℝ) + (((n + 1 : ℕ) : ℝ) - 1) / 2) (2 * k + ((n + 1 : ℕ) : ℝ) - 1)
      (-2 * μ ^ 2) +
  μ ^ (2 * k + (n + 1)) / (2 ^ ((k : ℝ) + ((n + 1 : ℕ) : ℝ) / 2) *
      Real.Gamma ((k : ℝ) + ((n + 1 : ℕ) : ℝ) / 2 + 1)) *
    kummerM ((k : ℝ) + (((n + 1 : ℕ) : ℝ) + 1) / 2) (2 * k + ((n + 1 : ℕ) : ℝ) + 1)
      (-2 * μ ^ 2)

/-- **The paper's term** [BSVA, Theorem 2.2, p. 9]:
`(rρ)^{1−m/2} [J_ν(λr) − ω J_{ν+1}(λr)] (C_k^{m/2}(t) + ω ω′ C_{k−1}^{m/2}(t))
[J_ν(λρ) + ω′ J_{ν+1}(λρ)]` divided by `A_{m−1}` times the paper's denominator. -/
def diracEigenGaussBesselTerm (μ ρ r : ℝ) (k : ℕ) (w ω : unitSphere (n + 1)) :
    EuclideanCliffordAlgebra (n + 1) :=
  ((r * ρ) ^ ((1 - (n : ℝ)) / 2) / ((sphereMeasure (n + 1)).real univ *
      diracEigenGaussBesselDenom n μ k)) •
    ((besselJ (besselOrder n k) (μ * r) • (1 : EuclideanCliffordAlgebra (n + 1)) -
        besselJ (besselOrder n k + 1) (μ * r) • ι₁ (𝔢 ω)) * gegenbauerHalfFactor n k ω w *
      (besselJ (besselOrder n k) (μ * ρ) • (1 : EuclideanCliffordAlgebra (n + 1)) +
        besselJ (besselOrder n k + 1) (μ * ρ) • ι₁ (𝔢 w)))

/-- **The paper's denominator is `(λ/2)^{2k+m−2} G_k`** (`diracEigenGaussDenom_eq`). -/
theorem diracEigenGaussBesselDenom_eq (hn : 1 ≤ n) (μ : ℝ) (k : ℕ) :
    diracEigenGaussBesselDenom n μ k = (μ / 2) ^ (n + 2 * k - 1) * diracEigenGaussDenom n μ k := by
  rw [diracEigenGaussDenom_eq hn, diracEigenGaussBesselDenom]
  set N := n + 2 * k
  have hN : 1 ≤ N := by omega
  set q := (2 : ℝ) ^ (((N : ℝ) - 1) / 2) with hq
  have hq0 : 0 < q := by positivity
  have hq2 : q ^ 2 = 2 ^ (N - 1) := by
    rw [hq, ← Real.rpow_natCast (2 : ℝ) (N - 1), ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast [Nat.cast_sub hN]
    ring
  have e1 : (2 : ℝ) ^ ((k : ℝ) + ((n + 1 : ℕ) : ℝ) / 2 - 1) = q := by
    rw [hq]; congr 1; simp only [N]; push_cast; ring
  have e2 : (2 : ℝ) ^ ((k : ℝ) + ((n + 1 : ℕ) : ℝ) / 2) = 2 * q := by
    rw [hq, ← Real.rpow_one_add' (by norm_num) (by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith)]
    congr 1; simp only [N]; push_cast; ring
  have e3 : (2 : ℝ) ^ ((((N + 2 : ℕ) : ℝ) - 1) / 2) = 2 * q := by
    rw [hq, ← Real.rpow_one_add' (by norm_num) (by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith)]
    congr 1; push_cast; ring
  have g1 : (k : ℝ) + ((n + 1 : ℕ) : ℝ) / 2 = ((N : ℝ) + 1) / 2 := by simp only [N]; push_cast; ring
  have g2 : (k : ℝ) + ((n + 1 : ℕ) : ℝ) / 2 + 1 = (((N + 2 : ℕ) : ℝ) + 1) / 2 := by
    simp only [N]; push_cast; ring
  have k1 : (k : ℝ) + (((n + 1 : ℕ) : ℝ) - 1) / 2 = (N : ℝ) / 2 := by simp only [N]; push_cast; ring
  have k2 : 2 * (k : ℝ) + ((n + 1 : ℕ) : ℝ) - 1 = (N : ℝ) := by simp only [N]; push_cast; ring
  have k3 : (k : ℝ) + (((n + 1 : ℕ) : ℝ) + 1) / 2 = ((N + 2 : ℕ) : ℝ) / 2 := by
    simp only [N]; push_cast; ring
  have k4 : 2 * (k : ℝ) + ((n + 1 : ℕ) : ℝ) + 1 = ((N + 2 : ℕ) : ℝ) := by
    simp only [N]; push_cast; ring
  have p1 : 2 * k + (n + 1) - 2 = N - 1 := by omega
  have p2 : 2 * k + (n + 1) = N - 1 + 2 := by omega
  rw [e1, e2, e3, g2, g1, k1, k2, k3, k4, p1, p2, show -2 * μ ^ 2 = -(2 * μ ^ 2) by ring]
  set Γ1 := Real.Gamma (((N : ℝ) + 1) / 2)
  set Γ2 := Real.Gamma ((((N + 2 : ℕ) : ℝ) + 1) / 2)
  have hΓ1 : 0 < Γ1 := Real.Gamma_pos_of_pos (by positivity)
  have hΓ2 : 0 < Γ2 := Real.Gamma_pos_of_pos (by positivity)
  set M1 := kummerM ((N : ℝ) / 2) (N : ℝ) (-(2 * μ ^ 2))
  set M2 := kummerM (((N + 2 : ℕ) : ℝ) / 2) ((N + 2 : ℕ) : ℝ) (-(2 * μ ^ 2))
  rw [div_pow, pow_add]
  have h2 : (0 : ℝ) < 2 ^ (N - 1) := by positivity
  field_simp
  linear_combination (-(μ ^ (N - 1) * (M1 * Γ2 * 8 + μ ^ 2 * M2 * Γ1 * 4))) * hq2

/-- `(λ/2)^k 2^{1−m/2} λ^{m/2−1}` squared is `(λ/2)^{2k+m−2}`, `λ > 0`. -/
theorem diracEigenSzegoScale_div_rpow_sq (hn : 1 ≤ n) {μ : ℝ} (hμ : 0 < μ) (k : ℕ) :
    ((2 : ℝ) ^ ((1 - (n : ℝ)) / 2) * (μ / 2) ^ k / μ ^ ((1 - (n : ℝ)) / 2)) ^ 2 =
      (μ / 2) ^ (n + 2 * k - 1) := by
  have e : (1 - (n : ℝ)) / 2 * ((2 : ℕ) : ℝ) = -((n - 1 : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub hn]; ring
  have h1 : (2 : ℝ) ^ ((1 - (n : ℝ)) / 2) * (μ / 2) ^ k / μ ^ ((1 - (n : ℝ)) / 2) =
      (μ / 2) ^ k * (2 / μ) ^ ((1 - (n : ℝ)) / 2) := by
    rw [Real.div_rpow (by norm_num) hμ.le]; ring
  have h2 : ((2 / μ : ℝ) ^ ((1 - (n : ℝ)) / 2)) ^ 2 = (μ / 2) ^ (n - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), e, Real.rpow_neg (by positivity),
      Real.rpow_natCast, ← inv_pow, inv_div]
  rw [h1, mul_pow, h2, show n + 2 * k - 1 = (n - 1) + 2 * k by omega, pow_add, ← pow_mul,
    mul_comm k 2]
  ring

/-- **The kernel in the paper's form** [BSVA, Theorem 2.2], `λ > 0`, `ρ, r > 0`, `m ≥ 3`:
`K_λ(ρω′, rω)` is the sum of the paper's terms (`diracEigenGaussBesselTerm`), with
`A_{m−1} = σ(S^{m−1})` (`diracEigenGaussBesselDenom_eq`, `rpow_mul_besselJ_eq_modeRadial`). -/
theorem hasSum_diracEigenGaussBesselTerm (hn : 2 ≤ n) {μ ρ r : ℝ} (hμ : 0 < μ) (hρ0 : 0 < ρ)
    (hr0 : 0 < r) (w ω : unitSphere (n + 1)) :
    HasSum (fun k => 𝔈 (diracEigenGaussBesselTerm μ ρ r k w ω))
      (𝔈 (diracEigenGaussKernel μ ρ w (r • 𝔢 ω))) := by
  refine (hasSum_diracEigenGaussKernel (by omega) μ hρ0.le w _).congr_fun fun k => ?_
  congr 1
  set a := (1 - (n : ℝ)) / 2
  set s := (2 : ℝ) ^ a * (μ / 2) ^ k
  have hs : 0 < s := by positivity
  set p := μ ^ a
  have hp : 0 < p := Real.rpow_pos_of_pos hμ a
  set qr := r ^ a
  have hqr : 0 < qr := Real.rpow_pos_of_pos hr0 a
  set qρ := ρ ^ a
  have hqρ : 0 < qρ := Real.rpow_pos_of_pos hρ0 a
  have hσ : 0 < (sphereMeasure (n + 1)).real univ := sphereMeasure_real_univ_pos (by omega)
  obtain ⟨h3, h4⟩ := rpow_mul_besselJ_eq_modeRadial (n := n) hμ hr0 k
  obtain ⟨h5, h6⟩ := rpow_mul_besselJ_eq_modeRadial (n := n) hμ hρ0 k
  have hpr : (μ * r) ^ a = p * qr := Real.mul_rpow hμ.le hr0.le
  have hpρ : (μ * ρ) ^ a = p * qρ := Real.mul_rpow hμ.le hρ0.le
  rw [hpr] at h3 h4
  rw [hpρ] at h5 h6
  have e3 : besselJ (besselOrder n k) (μ * r) = s / (p * qr) * modeRadialU n μ k r := by
    field_simp; linarith [h3]
  have e4 : besselJ (besselOrder n k + 1) (μ * r) = -(s / (p * qr) * modeRadialV n μ k r) := by
    field_simp; linarith [h4]
  have e5 : besselJ (besselOrder n k) (μ * ρ) = s / (p * qρ) * modeRadialU n μ k ρ := by
    field_simp; linarith [h5]
  have e6 : besselJ (besselOrder n k + 1) (μ * ρ) = -(s / (p * qρ) * modeRadialV n μ k ρ) := by
    field_simp; linarith [h6]
  have hrρ : (r * ρ) ^ a = qr * qρ := Real.mul_rpow hr0.le hρ0.le
  have hE0 := diracEigenGaussDenom_pos (n := n) (by omega) μ k
  have hden : diracEigenGaussBesselDenom n μ k = (s / p) ^ 2 * diracEigenGaussDenom n μ k := by
    rw [diracEigenGaussBesselDenom_eq (by omega), diracEigenSzegoScale_div_rpow_sq (by omega) hμ]
  rw [diracEigenGaussBesselTerm, hden, hrρ, e3, e4, e5, e6,
    diracEigenMode_diracEigenGaussPoly, sphereRestrict_diracEigenGaussPoly,
    monogenicBasisKernel_eq_gegenbauerHalfFactor hn]
  set A := modeRadialU n μ k r • (1 : EuclideanCliffordAlgebra (n + 1)) +
    modeRadialV n μ k r • ι₁ (𝔢 ω)
  set Bρ := modeRadialU n μ k ρ • (1 : EuclideanCliffordAlgebra (n + 1)) -
    modeRadialV n μ k ρ • ι₁ (𝔢 w)
  have hA : (s / (p * qr) * modeRadialU n μ k r) • (1 : EuclideanCliffordAlgebra (n + 1)) -
      -(s / (p * qr) * modeRadialV n μ k r) • ι₁ (𝔢 ω) = (s / (p * qr)) • A := by
    simp only [A]; module
  have hB : (s / (p * qρ) * modeRadialU n μ k ρ) • (1 : EuclideanCliffordAlgebra (n + 1)) +
      -(s / (p * qρ) * modeRadialV n μ k ρ) • ι₁ (𝔢 w) = (s / (p * qρ)) • Bρ := by
    simp only [Bρ]; module
  rw [hA, hB]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  congr 1
  field_simp

/-- **The reproducing kernel of `WL₂(ℝ^m, e^{−r²/2})` in the paper's form** [BSVA, Theorem 2.2],
`λ > 0`, `m ≥ 3`. -/
theorem exists_diracEigenGaussKernel_besselJ (hn : 2 ≤ n) {μ : ℝ} (hμ : 0 < μ) :
    ∃ K : ℝ → unitSphere (n + 1) → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ ρ : ℝ, 0 < ρ → ∀ r : ℝ, 0 < r → ∀ w ω : unitSphere (n + 1),
        HasSum (fun k => 𝔈 (diracEigenGaussBesselTerm μ ρ r k w ω)) (𝔈 (K ρ w (r • 𝔢 ω)))) ∧
      (∀ ρ : ℝ, 0 < ρ → ∀ w : unitSphere (n + 1), IsDiracEigenGaussL2 μ (K ρ w)) ∧
      ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), IsDiracEigenGaussL2 μ f →
        ∀ ρ : ℝ, 0 < ρ → ∀ w : unitSphere (n + 1),
          f (ρ • 𝔢 w) = diracEigenGaussInner (K ρ w) f :=
  ⟨diracEigenGaussKernel μ, fun _ hρ _ hr w ω => hasSum_diracEigenGaussBesselTerm hn hμ hρ hr w ω,
    fun _ hρ w => isDiracEigenGaussL2_diracEigenGaussKernel (by omega) μ hρ.le w,
    fun _ hf _ hρ w => hf.eq_diracEigenGaussInner_diracEigenGaussKernel (by omega) hρ.le w⟩

end CliffordAnalysis

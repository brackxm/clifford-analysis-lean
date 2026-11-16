/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HelmholtzBessel
public import CliffordAnalysis.Spherical.LieSphereMonogenic

/-!
# `∂ₓ − λ` and `Δ + λ²` are of Frobenius type

[BDSVA, Definition 4.1 and §4, p. 4; §5 (ii), p. 9], for real `λ` (written `μ`) and `m = n + 1 ≥ 2`,
in the setting of `Spherical/LieSphereMonogenic.lean`: a set of functions on the open unit ball is
of Frobenius type when each has an expansion `f(x) = ∑_k [α_k(|x|²) P_k(x) + x β_k(|x|²) P̃_k(x)]`,
`P_k, P̃_k ∈ M_k`, `α_k, β_k` real power series of radius at least `1`, normally convergent in the
open ball (`FrobeniusData.IsExpansionOf`).

## Main results

* `besselCoeffA`, `besselCoeffB`, `hasSum_besselCoeffA`, `radiusGeOne_besselCoeffA` — the entire
  coefficient families of `α_k(u) = Λ_{ν_k}(λ² u)` and `β_k(u) = (λ/2) Λ_{ν_k+1}(λ² u)`.
* `isFrobeniusSolutionSet_diracEigenSolutions` — **`∂ₓ − λ` is of Frobenius type**: the `C¹`
  solutions of `∂ₓ f = λ f` in the open ball (`diracEigenSolutions`) have the expansions of
  `exists_diracEigenMode_expansion`, with `P̃_k = P_k` and `−β_k`.
* `isFrobeniusSolutionSet_helmholtzSolutions` — **`Δ + λ²` is of Frobenius type**, `λ ≠ 0`: for a
  `C²` solution `g`, `f_± = ∂ₓ g ± λ g` are eigenfunctions with eigenvalues `±λ`, and
  `g = (f₊ − f₋)/(2λ)`.
* `exists_norm_powerSeriesFun_besselCoeff_le` — **condition (i) of Theorem 4.1 for `∂ₓ − λ`** (the
  remark of [BDSVA, p. 7]): `|α_k(u)|, |β_k(u)| ≤ c` on the open unit disc, uniformly in `k`.

## Readings

The solution sets are the `C¹` (resp. `C²`) solutions in the open ball, as functions on
`EuclideanSpace ℝ (Fin m)`: `IsFrobeniusType` asks for every null solution of the operator, and on
non-differentiable functions `smoothDirac` and `smoothLaplacian` return junk values.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-! ## The Bessel coefficient families -/

/-- The coefficients `a_{k,s}` of `α_k(u) = Λ_{ν_k}(λ² u) = ∑ₛ a_{k,s} uˢ`. -/
def besselCoeffA (n : ℕ) (μ : ℝ) (k s : ℕ) : ℝ :=
  normalizedBesselCoeff (besselOrder n k) s * (μ ^ 2) ^ s

/-- The coefficients `b_{k,s}` of `β_k(u) = (λ/2) Λ_{ν_k+1}(λ² u) = ∑ₛ b_{k,s} uˢ`. -/
def besselCoeffB (n : ℕ) (μ : ℝ) (k s : ℕ) : ℝ :=
  μ / 2 * (normalizedBesselCoeff (besselOrder n k + 1) s * (μ ^ 2) ^ s)

theorem hasSum_besselCoeffA (μ : ℝ) (k : ℕ) (t : ℝ) :
    HasSum (fun s => besselCoeffA n μ k s * t ^ s) (eigenRadialA n μ k t) := by
  refine (hasSum_normalizedBessel (neg_one_lt_besselOrder n k) (μ ^ 2 * t)).congr_fun fun s => ?_
  simp only [besselCoeffA, mul_pow]; ring

theorem hasSum_besselCoeffB (μ : ℝ) (k : ℕ) (t : ℝ) :
    HasSum (fun s => besselCoeffB n μ k s * t ^ s) (eigenRadialB n μ k t) := by
  have h := ((hasSum_normalizedBessel (neg_one_lt_besselOrder_add_one n k) (μ ^ 2 * t)).mul_left
    (μ / 2))
  refine h.congr_fun fun s => ?_
  simp only [besselCoeffB, mul_pow]; ring

/-- The families are entire: in particular of radius at least `1`. -/
theorem radiusGeOne_besselCoeffA (μ : ℝ) (k : ℕ) : RadiusGeOne (besselCoeffA n μ k) :=
  fun ρ h0 _ => (summable_abs_normalizedBesselCoeff (neg_one_lt_besselOrder n k)
    (μ ^ 2 * ρ)).congr fun s => by
      simp only [besselCoeffA, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg μ), mul_pow]
      rw [abs_of_nonneg h0]
      ring

theorem radiusGeOne_besselCoeffB (μ : ℝ) (k : ℕ) : RadiusGeOne (besselCoeffB n μ k) :=
  fun ρ h0 _ => ((summable_abs_normalizedBesselCoeff (neg_one_lt_besselOrder_add_one n k)
    (μ ^ 2 * ρ)).mul_left |μ / 2|).congr fun s => by
      simp only [besselCoeffB, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg μ), mul_pow]
      rw [abs_of_nonneg h0]
      ring

theorem radiusGeOne_neg {a : ℕ → ℝ} (ha : RadiusGeOne a) : RadiusGeOne fun s => -a s :=
  fun ρ h0 h1 => (ha ρ h0 h1).congr fun s => by rw [abs_neg]

theorem tsum_besselCoeffA (μ : ℝ) (k : ℕ) (t : ℝ) :
    ∑' s, besselCoeffA n μ k s * t ^ s = eigenRadialA n μ k t :=
  (hasSum_besselCoeffA μ k t).tsum_eq

theorem tsum_besselCoeffB (μ : ℝ) (k : ℕ) (t : ℝ) :
    ∑' s, besselCoeffB n μ k s * t ^ s = eigenRadialB n μ k t :=
  (hasSum_besselCoeffB μ k t).tsum_eq

theorem tsum_neg_besselCoeffB (μ : ℝ) (k : ℕ) (t : ℝ) :
    ∑' s, -besselCoeffB n μ k s * t ^ s = -eigenRadialB n μ k t := by
  rw [← tsum_besselCoeffB, ← tsum_neg]
  simp only [neg_mul]

theorem norm_sq_eq_euclideanNormSq (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖x‖ ^ 2 = euclideanNormSq (𝔢 x) := by
  rw [← sq_euclideanNorm, euclideanNorm_euclideanSpaceEquiv]

/-! ## Expansions from normally convergent series on `EuclideanPoint` -/

/-- **An expansion of Frobenius type from a normally convergent series of terms**: if the terms
of `D` are, through `x ↦ 𝔢 x`, terms `T_k` converging normally to `G` in the open ball, `D` is an
expansion of `x ↦ G(𝔢 x)`. -/
theorem FrobeniusData.isExpansionOf_of_normalOnUnitBall (D : FrobeniusData (n + 1))
    {T : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hT : ∀ k x, D.realTerm k x = T k (𝔢 x)) (hN : NormalOnUnitBall T)
    (hG : ∀ y, euclideanNormSq y < 1 → HasSum (fun k => 𝔈 (T k y)) (𝔈 (G y))) :
    D.IsExpansionOf fun x => G (𝔢 x) := by
  refine ⟨fun r hr => ?_, fun x hx S => ?_⟩
  · obtain ⟨M, hMs, hM⟩ := hN r hr
    refine ⟨M, hMs, fun k x hx S => ?_⟩
    rw [hT]
    refine (norm_le_pi_norm (𝔈 (T k (𝔢 x))) S).trans (hM k _ ?_)
    rwa [euclideanNorm_euclideanSpaceEquiv]
  · have hy : euclideanNormSq (𝔢 x) < 1 := by
      rw [← norm_sq_eq_euclideanNormSq]; nlinarith [norm_nonneg x]
    simp only [hT]
    exact ((Pi.hasSum.1 (hG _ hy)) S).tsum_eq.symm

/-! ## `∂ₓ − λ` -/

/-- The `C¹` null solutions of `∂ₓ − λ` in the open unit ball of `ℝ^m`, as functions on
`EuclideanSpace ℝ (Fin m)` (the setting of `IsFrobeniusSolutionSet`). -/
def diracEigenSolutions (n : ℕ) (μ : ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)) :=
  {f | CliffordContDiffOn 1 (fun y => f ((euclideanSpaceEquiv (n + 1)).symm y))
      {y | euclideanNormSq y < 1} ∧
    EqOn (smoothDirac fun y => f ((euclideanSpaceEquiv (n + 1)).symm y))
      (fun y => μ • f ((euclideanSpaceEquiv (n + 1)).symm y)) {y | euclideanNormSq y < 1}}

/-- The Frobenius data of the Bessel expansion of an eigenfunction: `a = α`-coefficients,
`b = −β`-coefficients, `P̃_k = P_k`. -/
def diracEigenFrobeniusData (μ : ℝ) (P : ℕ → CliffordPolynomial (n + 1))
    (hP : ∀ k, P k ∈ homogeneousMonogenicSubmodule (n + 1) k) : FrobeniusData (n + 1) where
  a := besselCoeffA n μ
  b := fun k s => -besselCoeffB n μ k s
  P := P
  Q := P
  P_mem := hP
  Q_mem := hP
  a_radius := radiusGeOne_besselCoeffA μ
  b_radius := fun k => radiusGeOne_neg (radiusGeOne_besselCoeffB μ k)

theorem realTerm_diracEigenFrobeniusData (μ : ℝ) {P : ℕ → CliffordPolynomial (n + 1)}
    (hP : ∀ k, P k ∈ homogeneousMonogenicSubmodule (n + 1) k) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (diracEigenFrobeniusData μ P hP).realTerm k x = diracEigenMode μ k (P k) (𝔢 x) := by
  simp only [FrobeniusData.realTerm, diracEigenFrobeniusData, tsum_besselCoeffA,
    tsum_neg_besselCoeffB, norm_sq_eq_euclideanNormSq, diracEigenMode, neg_smul,
    sub_eq_add_neg]

/-- **`∂ₓ − λ` is of Frobenius type** [BDSVA, §4, p. 4], real `λ`, `m ≥ 2`: every `C¹` null
solution of `∂ₓ − λ` in the open unit ball has the expansion
`f(x) = ∑_k [α_k(|x|²) P_k(x) + x (−β_k)(|x|²) P_k(x)]` of Definition 4.1, normally convergent, with
`α_k`, `β_k` the entire Bessel series (`exists_diracEigenMode_expansion`).  The solution set is
taken to be the `C¹` solutions (`diracEigenSolutions`): on functions that are not differentiable
`smoothDirac` returns junk values. -/
theorem isFrobeniusSolutionSet_diracEigenSolutions (hn : 1 ≤ n) (μ : ℝ) :
    IsFrobeniusSolutionSet (diracEigenSolutions n μ) := by
  rintro f ⟨hf1, hf2⟩
  obtain ⟨P, hP, -, hN, hsum⟩ := exists_diracEigenMode_expansion hn hf1 hf2
  refine ⟨diracEigenFrobeniusData μ P hP, ?_⟩
  have h := (diracEigenFrobeniusData μ P hP).isExpansionOf_of_normalOnUnitBall
    (realTerm_diracEigenFrobeniusData μ hP) hN hsum
  simpa using h

/-! ## `Δ + λ²` -/

/-- The `C²` null solutions of `Δ + λ²` in the open unit ball of `ℝ^m`. -/
def helmholtzSolutions (n : ℕ) (μ : ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)) :=
  {f | CliffordContDiffOn 2 (fun y => f ((euclideanSpaceEquiv (n + 1)).symm y))
      {y | euclideanNormSq y < 1} ∧
    EqOn (fun y => smoothLaplacian (fun z => f ((euclideanSpaceEquiv (n + 1)).symm z)) y +
        μ ^ 2 • f ((euclideanSpaceEquiv (n + 1)).symm y)) 0 {y | euclideanNormSq y < 1}}

/-- The Frobenius data of a Helmholtz solution `g = (f₊ − f₋)/(2λ)`, `f₊ = ∑ [α_k − x β_k] P_k`
(eigenvalue `λ`), `f₋ = ∑ [α_k + x β_k] Q_k` (eigenvalue `−λ`):
`P̂_k = (P_k − Q_k)/(2λ)`, `P̃_k = −(P_k + Q_k)/(2λ)`. -/
def helmholtzFrobeniusData (μ : ℝ) (P Q : ℕ → CliffordPolynomial (n + 1))
    (hP : ∀ k, P k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hQ : ∀ k, Q k ∈ homogeneousMonogenicSubmodule (n + 1) k) : FrobeniusData (n + 1) where
  a := besselCoeffA n μ
  b := besselCoeffB n μ
  P := fun k => (2 * μ)⁻¹ • (P k - Q k)
  Q := fun k => (-(2 * μ)⁻¹) • (P k + Q k)
  P_mem := fun k => Submodule.smul_mem _ _ (sub_mem (hP k) (hQ k))
  Q_mem := fun k => Submodule.smul_mem _ _ (add_mem (hP k) (hQ k))
  a_radius := radiusGeOne_besselCoeffA μ
  b_radius := radiusGeOne_besselCoeffB μ

theorem realTerm_helmholtzFrobeniusData (μ : ℝ) {P Q : ℕ → CliffordPolynomial (n + 1)}
    (hP : ∀ k, P k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hQ : ∀ k, Q k ∈ homogeneousMonogenicSubmodule (n + 1) k) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (helmholtzFrobeniusData μ P Q hP hQ).realTerm k x = (2 * μ)⁻¹ •
      (diracEigenMode μ k (P k) (𝔢 x) - diracEigenMode (-μ) k (Q k) (𝔢 x)) := by
  simp only [FrobeniusData.realTerm, helmholtzFrobeniusData, tsum_besselCoeffA,
    tsum_besselCoeffB, norm_sq_eq_euclideanNormSq, diracEigenMode, eigenRadialA_neg,
    eigenRadialB_neg, polynomialPosition, map_smul, map_sub, map_add, Pi.smul_apply,
    Pi.sub_apply, Pi.add_apply]
  module

/-- **`Δ + λ²` is of Frobenius type** [BDSVA, §5 (ii), p. 9], real `λ ≠ 0`, `m ≥ 2`: every `C²`
null solution `g` of `Δ + λ²` in the open unit ball has an expansion of Definition 4.1 with the
Bessel series `α_k`, `β_k`.  `f_± = ∂ₓ g ± λ g` are eigenfunctions of `∂ₓ` with eigenvalues `±λ`
(`diracEigen_smoothDirac_add_smul`), and `g = (f₊ − f₋)/(2λ)` (the paper's form
`∑ α_k(|x|²) S_k(x)`, `S_k` harmonic, is `exists_helmholtzMode_expansion`). -/
theorem isFrobeniusSolutionSet_helmholtzSolutions (hn : 1 ≤ n) {μ : ℝ} (hμ : μ ≠ 0) :
    IsFrobeniusSolutionSet (helmholtzSolutions n μ) := by
  rintro f ⟨hg, hΔ⟩
  set g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun y => f ((𝔢).symm y)
  set B : Set (EuclideanPoint (n + 1)) := {x | euclideanNormSq x < 1}
  have hB : IsOpen B := isOpen_lt (contDiff_euclideanNormSq (k := 0)).continuous continuous_const
  obtain ⟨hf1, hD1⟩ := diracEigen_smoothDirac_add_smul hB (ν := μ) rfl hg hΔ
  obtain ⟨hf2, hD2⟩ := diracEigen_smoothDirac_add_smul hB (ν := -μ) (by ring) hg hΔ
  obtain ⟨P, hP, -, hNP, hsP⟩ := exists_diracEigenMode_expansion hn hf1 hD1
  obtain ⟨Q, hQ, -, hNQ, hsQ⟩ := exists_diracEigenMode_expansion hn hf2 hD2
  refine ⟨helmholtzFrobeniusData μ P Q hP hQ, ?_⟩
  have h := (helmholtzFrobeniusData μ P Q hP hQ).isExpansionOf_of_normalOnUnitBall
    (T := fun k y => (2 * μ)⁻¹ • (diracEigenMode μ k (P k) y - diracEigenMode (-μ) k (Q k) y))
    (G := g) (realTerm_helmholtzFrobeniusData μ hP hQ) ?_ ?_
  · simpa [g] using h
  · intro r hr
    obtain ⟨M₁, hM₁s, hM₁⟩ := hNP r hr
    obtain ⟨M₂, hM₂s, hM₂⟩ := hNQ r hr
    refine ⟨fun k => |(2 * μ)⁻¹| * (M₁ k + M₂ k), (hM₁s.add hM₂s).mul_left _, fun k x hx => ?_⟩
    rw [map_smul, norm_smul, Real.norm_eq_abs, map_sub]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (hM₁ k x hx) (hM₂ k x hx))) (abs_nonneg _)
  · intro y hy
    have h1 := (hsP y hy).sub (hsQ y hy)
    have h2 := h1.const_smul (2 * μ)⁻¹
    convert h2 using 1
    · funext k; rw [map_smul, map_sub]
    · rw [← map_sub, ← map_smul]
      congr 1
      rw [show (smoothDirac g y + μ • g y) - (smoothDirac g y + (-μ) • g y) = (2 * μ) • g y by
        module, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hμ), one_smul]

/-! ## Theorem 4.1 (i) for the Bessel families -/

/-- `Γ(ν_0 + 1) ≤ Γ(ν_k + 1)`, `m ≥ 2`. -/
theorem gamma_besselOrder_zero_le (hn : 1 ≤ n) (k : ℕ) :
    Real.Gamma (besselOrder n 0 + 1) ≤ Real.Gamma (besselOrder n k + 1) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ besselOrder n k + 1 := by
      unfold besselOrder
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    rw [besselOrder_succ, Real.Gamma_add_one (s := besselOrder n k + 1) (by linarith)]
    have hG := Real.Gamma_pos_of_pos (show 0 < besselOrder n k + 1 by linarith)
    nlinarith

/-- `‖∑ₛ c^ν_s λ^{2s} uˢ‖ ≤ (∑ₛ (λ²/4)ˢ/s!)/Γ(ν + 1)` for `|u| < 1`, `ν ≥ 0`. -/
theorem norm_tsum_normalizedBesselCoeff_le {ν : ℝ} (hν : 0 ≤ ν) (μ : ℝ) {u : ℂ} (hu : ‖u‖ < 1) :
    ‖∑' s, ((normalizedBesselCoeff ν s * (μ ^ 2) ^ s : ℝ) : ℂ) * u ^ s‖ ≤
      (∑' s : ℕ, (μ ^ 2 / 4) ^ s / s.factorial) / Real.Gamma (ν + 1) := by
  have hν1 : -1 < ν := by linarith
  have hG := Real.Gamma_pos_of_pos (show 0 < ν + 1 by linarith)
  have hE := Real.summable_pow_div_factorial (μ ^ 2 / 4)
  have hb : ∀ s : ℕ, ‖((normalizedBesselCoeff ν s * (μ ^ 2) ^ s : ℝ) : ℂ) * u ^ s‖ ≤
      (μ ^ 2 / 4) ^ s / s.factorial / Real.Gamma (ν + 1) := fun s => by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (pow_nonneg (sq_nonneg μ) s)]
    have h1 := abs_normalizedBesselCoeff_le hν1 s
    have h2 : ‖u‖ ^ s ≤ 1 := pow_le_one₀ (norm_nonneg u) hu.le
    have h3 : (1 / (4 * (ν + 1))) ^ s ≤ (1 / 4) ^ s :=
      pow_le_pow_left₀ (by positivity) (by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith) s
    calc |normalizedBesselCoeff ν s| * (μ ^ 2) ^ s * ‖u‖ ^ s
        ≤ (1 / (4 * (ν + 1))) ^ s / s.factorial / Real.Gamma (ν + 1) * (μ ^ 2) ^ s * 1 := by
          gcongr
      _ ≤ (1 / 4) ^ s / s.factorial / Real.Gamma (ν + 1) * (μ ^ 2) ^ s * 1 := by gcongr
      _ = (μ ^ 2 / 4) ^ s / s.factorial / Real.Gamma (ν + 1) := by rw [div_pow, div_pow]; ring
  have hs : Summable fun s : ℕ => ‖((normalizedBesselCoeff ν s * (μ ^ 2) ^ s : ℝ) : ℂ) * u ^ s‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (hE.div_const _)
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  rw [← tsum_div_const]
  exact hasSum_le hb hs.hasSum (hE.div_const _).hasSum

/-- **Condition (i) of [BDSVA, Theorem 4.1] for `∂ₓ − λ`** (the remark on p. 7): the Bessel
families are bounded on the open unit disc uniformly in `k`,
`|α_k(u)|, |β_k(u)| ≤ c` for `|u| < 1`, `m ≥ 2` (`norm_tsum_normalizedBesselCoeff_le` and
`Γ(ν_k + 1) ≥ Γ(m/2)`). -/
theorem exists_norm_powerSeriesFun_besselCoeff_le (hn : 1 ≤ n) (μ : ℝ) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ k (u : ℂ), ‖u‖ < 1 → ‖powerSeriesFun (besselCoeffA n μ k) u‖ ≤ c ∧
      ‖powerSeriesFun (fun s => -besselCoeffB n μ k s) u‖ ≤ c := by
  set E := ∑' s : ℕ, (μ ^ 2 / 4) ^ s / s.factorial
  have hE : 0 ≤ E := tsum_nonneg fun s => by positivity
  set G0 := Real.Gamma (besselOrder n 0 + 1)
  have hG0 : 0 < G0 := Real.Gamma_pos_of_pos (by linarith [neg_one_lt_besselOrder n 0])
  have hν : ∀ k, 0 ≤ besselOrder n k := fun k => by
    unfold besselOrder
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  refine ⟨(1 + |μ| / 2) * (E / G0), by positivity, fun k u hu => ⟨?_, ?_⟩⟩
  · have h := norm_tsum_normalizedBesselCoeff_le (hν k) μ hu
    refine (le_of_eq_of_le (by rfl) h).trans ?_
    calc E / Real.Gamma (besselOrder n k + 1) ≤ E / G0 :=
          div_le_div_of_nonneg_left hE hG0 (gamma_besselOrder_zero_le hn k)
      _ ≤ (1 + |μ| / 2) * (E / G0) :=
          le_mul_of_one_le_left (by positivity) (by linarith [abs_nonneg μ])
  · have h := norm_tsum_normalizedBesselCoeff_le (by linarith [hν k] : 0 ≤ besselOrder n k + 1)
      μ hu
    have e : powerSeriesFun (fun s => -besselCoeffB n μ k s) u = ((-(μ / 2) : ℝ) : ℂ) *
        ∑' s, ((normalizedBesselCoeff (besselOrder n k + 1) s * (μ ^ 2) ^ s : ℝ) : ℂ) * u ^ s := by
      rw [powerSeriesFun, ← tsum_mul_left]
      refine tsum_congr fun s => ?_
      simp only [besselCoeffB]; push_cast; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_div, abs_two]
    have hG1 : G0 ≤ Real.Gamma (besselOrder n k + 1 + 1) := by
      rw [← besselOrder_succ]; exact gamma_besselOrder_zero_le hn (k + 1)
    calc |μ| / 2 * ‖∑' s, ((normalizedBesselCoeff (besselOrder n k + 1) s * (μ ^ 2) ^ s : ℝ) : ℂ)
          * u ^ s‖ ≤ |μ| / 2 * (E / Real.Gamma (besselOrder n k + 1 + 1)) := by gcongr
      _ ≤ |μ| / 2 * (E / G0) := by gcongr
      _ ≤ (1 + |μ| / 2) * (E / G0) := by nlinarith [div_nonneg hE hG0.le]

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.DiracEigenSzego

/-!
# The Bergman kernel of `WL₂(B_m(1))`

[BSVA, Theorem 1.4, pp. 6–8], for real `λ` (written `μ`): the explicit reproducing kernel of the
right Hilbert module `WL₂(B_m(1))` of square-integrable eigenfunctions `∂ₓ f = λ f` in the open
unit ball (`IsDiracEigenL2`, `FunctionTheory/DiracEigenBergman.lean`), `m = n + 1 ≥ 2`.

With the expansion `f = ∑_k [α_k − x β_k] P_k` of `Hardy/DiracEigenBessel.lean`, whose degree-`k`
pieces on the sphere `|x| = R` are `u_k(R) P_k|_S` and `v_k(R) (x P_k)|_S`, the integral of the
monogenic kernel `K_k(ω, η)` of `M_k` against `(u_k(R) − v_k(R) η) f(Rη)` is
`(u_k(R)² + v_k(R)²) P_k(ω)` (`smul_sphereRestrict_eq_sphereIntegral_of_projection`), and
integrating over `R` with the weight `R^{m−1}` gives `E_k P_k(ω)`,
`E_k = ∫₀¹ R^{m−1} (u_k(R)² + v_k(R)²) dR` (`diracEigenBergmanDenom`, `> 0`).

## Main results

* `diracEigenBergmanKernel` — **the kernel** `B_λ(ρω′, x) = ∑_k [α_k − x β_k] Q_k(x)`, `Q_k` the
  polynomial `E_k⁻¹ M_k (u_k(ρ) − v_k(ρ) ω′)` with `M_k|_S = K_k(·, ω′)`
  (`diracEigenBergmanPoly`); the series converges normally on the closed unit ball
  (`exists_summable_bound_diracEigenBergmanMode`, the coefficients decaying like `ρ^k`).
* `isDiracEigenL2_diracEigenBergmanKernel` — **`B_λ(ρω′, ·) ∈ WL₂(B_m(1))`**.
* `IsDiracEigenL2.eq_diracEigenInner_diracEigenBergmanKernel` — **the reproducing property**
  `f(ρω′) = (B_λ(ρω′, ·), f) = ∫_{B_m(1)} \overline{B_λ(ρω′, x)} f(x) dV(x)`, through polar
  coordinates (`integral_diracEigenBergmanMode`) and the summability of
  `∑_k sup |[α_k − x β_k] Q_k| ∫ |f|`.
* `diracEigenBergmanDenom_eq` — `E_k = u_k(1)² + v_k(1)² + ((2k + m − 1)/λ) u_k(1) v_k(1)` for
  `λ ≠ 0`, the derivative of `R^m (u_k² + v_k²) + ((2k + m − 1)/λ) R^{m−1} u_k v_k` being
  `R^{m−1} (u_k² + v_k²)` by the radial system of the modes; in the paper's Bessel functions,
  `∫₀¹ r (J_ν(λr)² + J_{ν+1}(λr)²) dr = J_ν(λ)² + J_{ν+1}(λ)² − ((2k + m − 1)/λ) J_ν(λ) J_{ν+1}(λ)`,
  `ν = k + m/2 − 1`, the integral [BSVA] cites from Gradshteyn–Ryzhik.
* `hasSum_diracEigenBergmanBesselTerm` — **the paper's form**, `λ > 0`, `m ≥ 3`:
  `B_λ(ρω′, rω) = ((rρ)^{1−m/2}/A_{m−1}) ∑_k [J_ν(λr) − ω J_{ν+1}(λr)]
  [C_k^{m/2}(t) + ω ω′ C_{k−1}^{m/2}(t)] [J_ν(λρ) + ω′ J_{ν+1}(λρ)] /
  (J_ν(λ)² + J_{ν+1}(λ)² − ((2k + m − 1)/λ) J_ν(λ) J_{ν+1}(λ))`, `t = ⟨ω, ω′⟩`.

## Departures

`λ` is real (as in `Hardy/DiracEigenBessel.lean`); the reproducing property holds for every real
`λ` and `m ≥ 2`, the Bessel–Gegenbauer form needs `λ > 0` (for the Bessel functions of positive
arguments) and `m ≥ 3` (for the Gegenbauer form of `K_k`).  The paper's
`J_{k+m/2−1}(λρ)` under a bar are real for real `λ`.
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

/-! ## The inner product in coordinates -/

/-- **The coordinates of `(g, f) = ∫_Ω \overline{g} f`** are the integrals of the coordinates of
`\overline{g} f`. -/
theorem coord_diracEigenInner {m : ℕ} (Ω : Set (EuclideanPoint m))
    (g f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    euclideanCliffordCoordinateEquiv m (diracEigenInner Ω g f) =
      ∫ x in Ω, euclideanCliffordCoordinateEquiv m (cliffordConj (g x) * f x) := by
  have h := (cliffordSelfCoordEquiv m).symm.integral_comp_comm (μ := volume.restrict Ω)
    (fun x => cliffordSelfConjMul (cliffordSelfConj m (CliffordSelf.ofCl (g x)))
      (cliffordSelfConj m (CliffordSelf.ofCl (f x))))
  refine h.symm.trans (integral_congr_ae (.of_forall fun x => ?_))
  show euclideanCliffordCoordinateEquiv m (cliffordConj (g x) *
    cliffordConj (cliffordConj (f x))) = _
  rw [cliffordConj_cliffordConj]

/-! ## The radial normalization `E_k` -/

/-- `R^{m−1} (u_k(R)² + v_k(R)²)`, `m = n + 1`. -/
theorem continuous_modeRadialEnergy (μ : ℝ) (k : ℕ) :
    Continuous fun R : ℝ => R ^ n * (modeRadialU n μ k R ^ 2 + modeRadialV n μ k R ^ 2) :=
  (continuous_pow n).mul (((continuous_modeRadialU μ k).pow 2).add
    ((continuous_modeRadialV μ k).pow 2))

/-- **`E_k = ∫₀¹ R^{m−1} (u_k(R)² + v_k(R)²) dR`**, the normalizing constant of the degree-`k`
term of the Bergman kernel, `m = n + 1`. -/
def diracEigenBergmanDenom (n : ℕ) (μ : ℝ) (k : ℕ) : ℝ :=
  ∫ R in (0 : ℝ)..1, R ^ n * (modeRadialU n μ k R ^ 2 + modeRadialV n μ k R ^ 2)

theorem diracEigenBergmanDenom_pos (μ : ℝ) (k : ℕ) : 0 < diracEigenBergmanDenom n μ k := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_modeRadialEnergy μ k).intervalIntegrable _ _) (fun R hR => ?_) one_pos
  exact mul_pos (pow_pos hR.1 n) (lt_of_le_of_ne (by positivity)
    (modeRadial_sq_add_sq_ne_zero μ k hR.1.ne').symm)

/-- **The closed form of `E_k`**, `λ ≠ 0`, `m = n + 1 ≥ 2`:
`E_k = u_k(1)² + v_k(1)² + ((2k + m − 1)/λ) u_k(1) v_k(1)`, since
`R^m (u_k² + v_k²) + ((2k + m − 1)/λ) R^{m−1} u_k v_k` has derivative `R^{m−1} (u_k² + v_k²)` by
the radial system `u′ = (k/R) u + λ v`, `v′ = −((m − 1 + k)/R) v − λ u`
(`hasDerivAt_modeRadial`). -/
theorem diracEigenBergmanDenom_eq (hn : 1 ≤ n) {μ : ℝ} (hμ : μ ≠ 0) (k : ℕ) :
    diracEigenBergmanDenom n μ k = modeRadialU n μ k 1 ^ 2 + modeRadialV n μ k 1 ^ 2 +
      (2 * k + n) / μ * modeRadialU n μ k 1 * modeRadialV n μ k 1 := by
  set c := (2 * (k : ℝ) + n) / μ
  set G : ℝ → ℝ := fun R => R ^ (n + 1) * (modeRadialU n μ k R ^ 2 + modeRadialV n μ k R ^ 2) +
    c * R ^ n * modeRadialU n μ k R * modeRadialV n μ k R with hG
  have hGc : Continuous G := by
    have hu := continuous_modeRadialU (n := n) μ k
    have hv := continuous_modeRadialV (n := n) μ k
    simp only [hG]
    fun_prop
  have hderiv : ∀ R ∈ Ioo (0 : ℝ) 1, HasDerivAt G
      (R ^ n * (modeRadialU n μ k R ^ 2 + modeRadialV n μ k R ^ 2)) R := by
    intro R hR
    obtain ⟨hu, hv⟩ := hasDerivAt_modeRadial (n := n) μ k hR.1.ne'
    have h := ((hasDerivAt_pow (n + 1) R).mul ((hu.pow 2).add (hv.pow 2))).add
      ((((hasDerivAt_pow n R).const_mul c).mul hu).mul hv)
    refine h.congr_deriv ?_
    have hR0 : R ≠ 0 := hR.1.ne'
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, c]
    push_cast
    field_simp
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hGc.continuousOn hderiv ((continuous_modeRadialEnergy μ k).intervalIntegrable _ _)
  rw [diracEigenBergmanDenom, hint]
  have h0 : G 0 = 0 := by
    simp only [hG, zero_pow (show n + 1 ≠ 0 by omega), zero_pow (show n ≠ 0 by omega)]
    ring
  rw [h0, sub_zero]
  simp only [hG, one_pow, one_mul, mul_one]

/-- **A lower bound for `E_k`**: if `Γ(ν_k + 1) α_k ≥ 1/2` on `[0, 1]`, then
`E_k ≥ 1/(4 Γ(ν_k + 1)² (2k + m))`. -/
theorem le_diracEigenBergmanDenom_of_le {μ : ℝ} {k : ℕ}
    (hk : ∀ s ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ Real.Gamma (besselOrder n k + 1) * eigenRadialA n μ k s) :
    1 / (4 * Real.Gamma (besselOrder n k + 1) ^ 2 * (n + 2 * k + 1)) ≤
      diracEigenBergmanDenom n μ k := by
  set G := Real.Gamma (besselOrder n k + 1)
  have hG : 0 < G := Real.Gamma_pos_of_pos (by linarith [neg_one_lt_besselOrder n k])
  have hmono : ∫ R in (0 : ℝ)..1, R ^ (n + 2 * k) * (1 / (4 * G ^ 2)) ≤
      diracEigenBergmanDenom n μ k := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (((continuous_pow _).mul continuous_const).intervalIntegrable _ _)
      ((continuous_modeRadialEnergy μ k).intervalIntegrable _ _) fun R hR => ?_
    have h1 := hk (R ^ 2) ⟨by positivity, by nlinarith [hR.1, hR.2]⟩
    have hRk : 0 ≤ R ^ k := pow_nonneg hR.1 k
    have hu : R ^ k / (2 * G) ≤ modeRadialU n μ k R := by
      rw [modeRadialU, div_le_iff₀ (by positivity)]
      nlinarith
    have hu0 : 0 ≤ R ^ k / (2 * G) := by positivity
    have hsq : (R ^ k / (2 * G)) ^ 2 ≤ modeRadialU n μ k R ^ 2 := pow_le_pow_left₀ hu0 hu 2
    have e : R ^ (n + 2 * k) * (1 / (4 * G ^ 2)) = R ^ n * (R ^ k / (2 * G)) ^ 2 := by
      rw [pow_add, pow_mul']; field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (hsq.trans (le_add_of_nonneg_right (sq_nonneg _)))
      (pow_nonneg hR.1 n)
  refine le_trans (le_of_eq ?_) hmono
  rw [intervalIntegral.integral_mul_const, integral_pow]
  push_cast
  field_simp
  ring

/-- **A lower bound for `E_k`**: for `k` large, `E_k ≥ 1/(4 Γ(ν_k + 1)² (2k + m))`, from
`Γ(ν_k + 1) α_k ≥ 1/2` on `[0, 1]` (`exists_eigenRadial_bound`). -/
theorem exists_le_diracEigenBergmanDenom (n : ℕ) (μ : ℝ) : ∃ k₀ : ℕ, ∀ k ≥ k₀,
    1 / (4 * Real.Gamma (besselOrder n k + 1) ^ 2 * (n + 2 * k + 1)) ≤
      diracEigenBergmanDenom n μ k := by
  obtain ⟨k₀, hk₀⟩ := exists_eigenRadial_bound n μ
  exact ⟨k₀, fun k hk => le_diracEigenBergmanDenom_of_le fun s hs => (hk₀ k hk s hs).1⟩

/-! ## The coefficient polynomials of the kernel -/

/-- `Q_k = E_k⁻¹ M_k (u_k(ρ) − v_k(ρ) ω′)`, `M_k|_S = K_k(·, ω′)`: the degree-`k` polynomial of
`x ↦ B_λ(ρω′, x)`, a rescaling of the Szegő polynomial `diracEigenSzegoPoly`. -/
def diracEigenBergmanPoly (μ : ℝ) (k : ℕ) (ρ : ℝ) (w : unitSphere (n + 1)) :
    CliffordPolynomial (n + 1) :=
  (diracEigenSzegoDenom n μ k / diracEigenBergmanDenom n μ k) • diracEigenSzegoPoly μ k ρ w

theorem diracEigenBergmanPoly_mem (μ : ℝ) (k : ℕ) (ρ : ℝ) (w : unitSphere (n + 1)) :
    diracEigenBergmanPoly μ k ρ w ∈ homogeneousMonogenicSubmodule (n + 1) k :=
  Submodule.smul_mem _ _ (diracEigenSzegoPoly_mem μ k ρ w)

theorem sphereRestrict_diracEigenBergmanPoly (μ : ℝ) (k : ℕ) (ρ : ℝ) (w η : unitSphere (n + 1)) :
    sphereRestrict (n + 1) (diracEigenBergmanPoly μ k ρ w) η =
      (diracEigenBergmanDenom n μ k)⁻¹ • (monogenicBasisKernel (n + 1) k η w *
        (modeRadialU n μ k ρ • (1 : EuclideanCliffordAlgebra (n + 1)) -
          modeRadialV n μ k ρ • ι₁ (𝔢 w))) := by
  rw [diracEigenBergmanPoly, map_smul, Pi.smul_apply, sphereRestrict_diracEigenSzegoPoly,
    smul_smul]
  congr 1
  have := (diracEigenSzegoDenom_pos (n := n) μ k).ne'
  field_simp

/-- **The Bergman kernel** `B_λ(ρω′, x) = ∑_k [α_k(|x|²) − x β_k(|x|²)] Q_k(x)` of
`WL₂(B_m(1))` [BSVA, Theorem 1.4], as a function of `x ∈ ℝ^m`. -/
def diracEigenBergmanKernel (μ ρ : ℝ) (w : unitSphere (n + 1)) :
    EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
  diracEigenModeSum μ fun k => diracEigenBergmanPoly μ k ρ w

/-- The mode of `Q_k` at `Rη`: `(u_k(R) + v_k(R) η) Q_k(η)`. -/
theorem diracEigenMode_diracEigenBergmanPoly (μ : ℝ) (k : ℕ) (ρ R : ℝ)
    (w η : unitSphere (n + 1)) :
    diracEigenMode μ k (diracEigenBergmanPoly μ k ρ w) (R • 𝔢 η) =
      (modeRadialU n μ k R • (1 : EuclideanCliffordAlgebra (n + 1)) +
          modeRadialV n μ k R • ι₁ (𝔢 η)) *
        sphereRestrict (n + 1) (diracEigenBergmanPoly μ k ρ w) η := by
  rw [diracEigenMode_smul_apply μ ((mem_homogeneousMonogenicSubmodule _).1
    (diracEigenBergmanPoly_mem μ k ρ w)).1, sphereRestrict_apply, sphereRestrict_apply,
    cliffordPolynomialRealize_polynomialPosition, add_mul, smul_mul_assoc, one_mul,
    smul_mul_assoc]
  rfl

/-- **The conjugate mode at `Rη`**:
`\overline{[α_k − x β_k] Q_k}(Rη) = E_k⁻¹ (u_k(ρ) + v_k(ρ) ω′) K_k(ω′, η) (u_k(R) − v_k(R) η)`. -/
theorem cliffordConj_diracEigenMode_diracEigenBergmanPoly (μ : ℝ) (k : ℕ) (ρ R : ℝ)
    (w η : unitSphere (n + 1)) :
    cliffordConj (diracEigenMode μ k (diracEigenBergmanPoly μ k ρ w) (R • 𝔢 η)) =
      (diracEigenBergmanDenom n μ k)⁻¹ • ((modeRadialU n μ k ρ •
          (1 : EuclideanCliffordAlgebra (n + 1)) + modeRadialV n μ k ρ • ι₁ (𝔢 w)) *
        monogenicBasisKernel (n + 1) k w η * (modeRadialU n μ k R •
          (1 : EuclideanCliffordAlgebra (n + 1)) - modeRadialV n μ k R • ι₁ (𝔢 η))) := by
  rw [diracEigenMode_diracEigenBergmanPoly, sphereRestrict_diracEigenBergmanPoly, cliffordConj_mul,
    map_smul, cliffordConj_mul, cliffordConj_monogenicBasisKernel]
  simp only [map_add, map_sub, map_smul, cliffordConj_one, cliffordConj_ι]
  simp only [smul_neg, sub_neg_eq_add, ← sub_eq_add_neg, smul_mul_assoc, mul_assoc]

/-! ## Normal convergence on the closed unit ball -/

/-- **A summable bound for the modes of the kernel on the closed unit ball**, `0 ≤ ρ < 1`,
`m ≥ 2`: `|[α_k − x β_k] Q_k(x)| ≤ b_k` for `|x| ≤ 1`, `b_k = O((k + 1)^{2m+1} ρ^k)`: for `k`
large `E_k⁻¹ ≤ 4 Γ² (2k + m)` (`exists_le_diracEigenBergmanDenom`), `|u_k(s)|, |v_k(s)| = O(1/Γ)`
on `[0, 1]` and `|u_k(ρ)|, |v_k(ρ)| = O(ρ^k/Γ)` (`exists_eigenRadial_bound`), `Γ = Γ(ν_k + 1)`,
and `|K_k| ≤ A (k + 1)^{2m}` (`exists_norm_monogenicBasisKernel_le_pow`). -/
theorem exists_summable_bound_diracEigenBergmanMode (hn : 1 ≤ n) (μ : ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (w : unitSphere (n + 1)) :
    ∃ b : ℕ → ℝ, Summable b ∧ (∀ k, 0 ≤ b k) ∧ ∀ k x, euclideanNorm x ≤ 1 →
      ‖𝔈 (diracEigenMode μ k (diracEigenBergmanPoly μ k ρ w) x)‖ ≤ b k := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_coord_ι_mul_le (n := n)
  set C₁ := max C 1
  have hC₁ : ∀ (u : unitSphere (n + 1)) (a : EuclideanCliffordAlgebra (n + 1)),
      ‖𝔈 (ι₁ (𝔢 u) * a)‖ ≤ C₁ * ‖𝔈 a‖ := fun u a =>
    (hC u a).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hC₁1 : 1 ≤ C₁ := le_max_right _ _
  have hC₁0 : 0 ≤ C₁ := by linarith
  obtain ⟨A, hA0, hA⟩ := exists_norm_monogenicBasisKernel_le_pow hn
  obtain ⟨k₀, hk₀⟩ := exists_eigenRadial_bound n μ
  obtain ⟨k₁, hk₁⟩ := exists_le_diracEigenBergmanDenom n μ
  set CM := ‖cliffordMulCoord (n + 1)‖
  have hCM : 0 ≤ CM := norm_nonneg (cliffordMulCoord (n + 1))
  set E1 := ‖𝔈 (1 : EuclideanCliffordAlgebra (n + 1))‖
  set Q : ℕ → CliffordPolynomial (n + 1) := fun k => diracEigenBergmanPoly μ k ρ w
  have hQ : ∀ k, Q k ∈ homogeneousMonogenicSubmodule (n + 1) k := fun k =>
    diracEigenBergmanPoly_mem μ k ρ w
  -- the radial bounds on `[0, 1]`
  have hWc : ∀ k, ∃ B : ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
      |modeRadialU n μ k s| + C₁ * |modeRadialV n μ k s| ≤ B := fun k => by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun s =>
      |modeRadialU n μ k s| + C₁ * |modeRadialV n μ k s|)
      (((continuous_modeRadialU μ k).abs.add (continuous_const.mul
        (continuous_modeRadialV μ k).abs)).continuousOn)
    exact ⟨B, fun s hs => (le_abs_self _).trans (hB s hs)⟩
  choose Wc hWc using hWc
  set G : ℕ → ℝ := fun k => Real.Gamma (besselOrder n k + 1)
  have hG : ∀ k, 0 < G k := fun k =>
    Real.Gamma_pos_of_pos (by linarith [neg_one_lt_besselOrder n k])
  set W : ℕ → ℝ := fun k => if k < k₀ then Wc k else (3 / 2 + C₁ * |μ|) / G k
  have hW : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1,
      |modeRadialU n μ k s| + C₁ * |modeRadialV n μ k s| ≤ W k := by
    intro k s hs
    by_cases hk : k < k₀
    · simp only [W, hk, ite_true]; exact hWc k s hs
    · simp only [W, hk, ite_false]
      push Not at hk
      obtain ⟨-, ha, hb⟩ := hk₀ k hk (s ^ 2) ⟨by nlinarith [hs.1], by nlinarith [hs.1, hs.2]⟩
      have hs1 : s ^ k ≤ 1 := pow_le_one₀ hs.1 hs.2
      have hs2 : s ^ (k + 1) ≤ 1 := pow_le_one₀ hs.1 hs.2
      rw [le_div_iff₀ (hG k)]
      have e1 : |modeRadialU n μ k s| * G k ≤ 3 / 2 := by
        rw [modeRadialU, abs_mul, abs_pow, abs_of_nonneg hs.1, mul_assoc, mul_comm _ (G k)]
        nlinarith [pow_nonneg hs.1 k]
      have e2 : |modeRadialV n μ k s| * G k ≤ |μ| := by
        rw [modeRadialV, abs_neg, abs_mul, abs_pow, abs_of_nonneg hs.1, mul_assoc,
          mul_comm _ (G k)]
        nlinarith [pow_nonneg hs.1 (k + 1), abs_nonneg μ]
      nlinarith
  -- the coefficient polynomials on the sphere
  set q : ℕ → ℝ := fun k => (diracEigenBergmanDenom n μ k)⁻¹ *
    (CM * (A * ((k : ℝ) + 1) ^ (2 * n + 2)) *
    ((|modeRadialU n μ k ρ| + C₁ * |modeRadialV n μ k ρ|) * E1))
  have hq0 : ∀ k, 0 ≤ q k := fun k =>
    mul_nonneg (inv_nonneg.2 (diracEigenBergmanDenom_pos μ k).le) (by positivity)
  have hQq : ∀ k η, ‖𝔈 (sphereRestrict (n + 1) (Q k) η)‖ ≤ q k := fun k η => by
    have hc := norm_coord_smul_one_add_le hC₁ (modeRadialU n μ k ρ) (-modeRadialV n μ k ρ) w
    rw [abs_neg, neg_smul, ← sub_eq_add_neg] at hc
    rw [sphereRestrict_diracEigenBergmanPoly, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 (diracEigenBergmanDenom_pos μ k).le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (diracEigenBergmanDenom_pos μ k).le)
    refine (norm_euclideanCliffordCoordinateEquiv_mul_le _ _).trans ?_
    gcongr
    exact hA k η w
  have hW0 : ∀ k, 0 ≤ W k := fun k => (by positivity : (0 : ℝ) ≤ _).trans (hW k 0 ⟨le_rfl,
    zero_le_one⟩)
  set b : ℕ → ℝ := fun k => W k * q k
  have hb0 : ∀ k, 0 ≤ b k := fun k => mul_nonneg (hW0 k) (hq0 k)
  -- summability
  have hbs : Summable b := by
    set c := 4 * ((3 / 2 + C₁ * |μ|) * (CM * A * ((3 / 2 + C₁ * |μ|) * E1))) * (n + 2)
    refine Summable.of_norm_bounded_eventually
      ((summable_succ_pow_mul_pow (2 * n + 3) hρ0 hρ1).mul_left c) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop (max k₀ k₁)] with k hk
    have hk0 : k₀ ≤ k := le_of_max_le_left hk
    have hk' : ¬ k < k₀ := by omega
    obtain ⟨-, hra, hrb⟩ := hk₀ k hk0 (ρ ^ 2) ⟨by positivity, by nlinarith⟩
    have hGk := hG k
    have hNk : (0 : ℝ) < n + 2 * k + 1 := by positivity
    have hG2 : 0 < 4 * G k ^ 2 * (n + 2 * k + 1) := by positivity
    have hDinv : (diracEigenBergmanDenom n μ k)⁻¹ ≤ 4 * G k ^ 2 * (n + 2 * k + 1) := by
      rw [inv_le_comm₀ (diracEigenBergmanDenom_pos μ k) hG2]
      simpa [one_div] using hk₁ k (le_of_max_le_right hk)
    have hX : G k * (|modeRadialU n μ k ρ| + C₁ * |modeRadialV n μ k ρ|) ≤
        (3 / 2 + C₁ * |μ|) * ρ ^ k := by
      have hρk : ρ ^ (k + 1) ≤ ρ ^ k := pow_le_pow_of_le_one hρ0 hρ1.le (by omega)
      have e1 : G k * |modeRadialU n μ k ρ| ≤ 3 / 2 * ρ ^ k := by
        rw [modeRadialU, abs_mul, abs_pow, abs_of_nonneg hρ0, mul_left_comm]
        nlinarith [pow_nonneg hρ0 k]
      have e2 : G k * |modeRadialV n μ k ρ| ≤ |μ| * ρ ^ k := by
        rw [modeRadialV, abs_neg, abs_mul, abs_pow, abs_of_nonneg hρ0, mul_left_comm]
        nlinarith [pow_nonneg hρ0 (k + 1), abs_nonneg μ]
      have := mul_le_mul_of_nonneg_left e2 hC₁0
      nlinarith
    have hWk : W k = (3 / 2 + C₁ * |μ|) / G k := by simp only [W, hk', ite_false]
    set X := |modeRadialU n μ k ρ| + C₁ * |modeRadialV n μ k ρ|
    have hX0 : 0 ≤ X := by positivity
    set K := CM * (A * ((k : ℝ) + 1) ^ (2 * n + 2)) * E1
    have hK0 : 0 ≤ K := by positivity
    have hbk : b k = (3 / 2 + C₁ * |μ|) / G k * ((diracEigenBergmanDenom n μ k)⁻¹ * (K * X)) := by
      simp only [b, hWk, q, K, X]; ring
    have hnk : (n : ℝ) + 2 * k + 1 ≤ (n + 2) * ((k : ℝ) + 1) := by
      have : (0 : ℝ) ≤ n * k := by positivity
      nlinarith
    rw [Real.norm_of_nonneg (hb0 k), hbk]
    calc (3 / 2 + C₁ * |μ|) / G k * ((diracEigenBergmanDenom n μ k)⁻¹ * (K * X))
        ≤ (3 / 2 + C₁ * |μ|) / G k * (4 * G k ^ 2 * (n + 2 * k + 1) * (K * X)) := by
          gcongr
      _ = 4 * (3 / 2 + C₁ * |μ|) * K * (n + 2 * k + 1) * (G k * X) := by field_simp
      _ ≤ 4 * (3 / 2 + C₁ * |μ|) * K * ((n + 2) * ((k : ℝ) + 1)) *
            ((3 / 2 + C₁ * |μ|) * ρ ^ k) := by gcongr
      _ = c * (((k : ℝ) + 1) ^ (2 * n + 3) * ρ ^ k) := by simp only [c, K]; ring
  -- the modes on the closed unit ball
  refine ⟨b, hbs, hb0, fun k x hx => ?_⟩
  obtain ⟨u, hu⟩ := exists_polar_unitSphere x
  rw [hu]
  refine (norm_coord_diracEigenMode_le_sup hC₁ μ ((mem_homogeneousMonogenicSubmodule _).1
    (hQ k)).1 _ u).trans ?_
  exact mul_le_mul (hW k _ ⟨euclideanNorm_nonneg x, hx⟩) (hQq k u) (norm_nonneg _) (hW0 k)

/-- The modes of the kernel converge normally in the open unit ball. -/
theorem normalOnUnitBall_diracEigenBergman (hn : 1 ≤ n) (μ : ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (w : unitSphere (n + 1)) :
    NormalOnUnitBall fun k => diracEigenMode μ k (diracEigenBergmanPoly μ k ρ w) := fun _ hr =>
  let ⟨b, hb, _, hbb⟩ := exists_summable_bound_diracEigenBergmanMode hn μ hρ0 hρ1 w
  ⟨b, hb, fun k x hx => hbb k x (hx.trans hr.le)⟩

/-- The series of the kernel converges on the closed unit ball. -/
theorem hasSum_diracEigenBergmanKernel (hn : 1 ≤ n) (μ : ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (w : unitSphere (n + 1)) {x : EuclideanPoint (n + 1)} (hx : euclideanNorm x ≤ 1) :
    HasSum (fun k => 𝔈 (diracEigenMode μ k (diracEigenBergmanPoly μ k ρ w) x))
      (𝔈 (diracEigenBergmanKernel μ ρ w x)) := by
  obtain ⟨b, hb, -, hbb⟩ := exists_summable_bound_diracEigenBergmanMode hn μ hρ0 hρ1 w
  rw [diracEigenBergmanKernel, diracEigenModeSum, LinearEquiv.apply_symm_apply]
  exact (Summable.of_norm_bounded hb fun k => hbb k x hx).hasSum

/-! ## The kernel belongs to `WL₂(B_m(1))` -/

theorem measurableSet_euclideanNormSq_lt_one {m : ℕ} :
    MeasurableSet {x : EuclideanPoint m | euclideanNormSq x < 1} :=
  (isOpen_lt (contDiff_euclideanNormSq (k := 0)).continuous continuous_const).measurableSet

instance isFiniteMeasure_restrict_euclideanNormSq_lt_one {m : ℕ} :
    IsFiniteMeasure (volume.restrict {x : EuclideanPoint m | euclideanNormSq x < 1}) := by
  refine isFiniteMeasure_restrict.2 (measure_lt_top_of_subset (s := Metric.closedBall 0 1)
    (fun x hx => ?_) measure_closedBall_lt_top.ne).ne
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_euclideanNorm x).trans (euclideanNorm_le_one_of_euclideanNormSq_lt_one hx)

/-- The coordinates of an element of `WL₂(Ω)` are integrable on a set of finite measure. -/
theorem IsDiracEigenL2.integrable_norm_coord {m : ℕ} {μ : ℝ} {Ω : Set (EuclideanPoint m)}
    [IsFiniteMeasure (volume.restrict Ω)] (hΩ : IsOpen Ω)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : IsDiracEigenL2 μ Ω f) :
    Integrable (fun x => ‖euclideanCliffordCoordinateEquiv m (f x)‖) (volume.restrict Ω) := by
  set c := ‖(cliffordSelfCoordEquiv m).symm.toContinuousLinearMap‖
  refine ((integrable_const c).add (hf.2.2.const_mul c)).mono'
    ((hf.1.continuousOn.norm).aestronglyMeasurable hΩ.measurableSet) (.of_forall fun x => ?_)
  rw [norm_norm]
  have h1 : euclideanCliffordCoordinateEquiv m (f x) =
      (cliffordSelfCoordEquiv m).symm (CliffordSelf.ofCl (f x)) := by
    rw [ofCl_eq_cliffordSelfCoordEquiv, ContinuousLinearEquiv.symm_apply_apply]
  have h2 : ‖euclideanCliffordCoordinateEquiv m (f x)‖ ≤ c * ‖CliffordSelf.ofCl (f x)‖ := by
    rw [h1]
    exact (cliffordSelfCoordEquiv m).symm.toContinuousLinearMap.le_opNorm _
  have hc : 0 ≤ c := by positivity
  have h3 : ‖CliffordSelf.ofCl (f x)‖ ≤ 1 + ‖CliffordSelf.ofCl (f x)‖ ^ 2 := by
    nlinarith [sq_nonneg (‖CliffordSelf.ofCl (f x)‖ - 1 / 2)]
  calc ‖euclideanCliffordCoordinateEquiv m (f x)‖ ≤ c * ‖CliffordSelf.ofCl (f x)‖ := h2
    _ ≤ c * (1 + ‖CliffordSelf.ofCl (f x)‖ ^ 2) := mul_le_mul_of_nonneg_left h3 hc
    _ = c + c * ‖CliffordSelf.ofCl (f x)‖ ^ 2 := by ring

/-- `\overline{g} f` is integrable on `Ω` for `g` continuous and bounded on `Ω` and
`f ∈ WL₂(Ω)`, `Ω` of finite measure, with `∫_Ω |\overline{g} f| ≤ c M ∫_Ω |f|`. -/
theorem IsDiracEigenL2.integrable_coord_cliffordConj_mul {m : ℕ} {μ : ℝ}
    {Ω : Set (EuclideanPoint m)} [IsFiniteMeasure (volume.restrict Ω)] (hΩ : IsOpen Ω)
    {f g : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : IsDiracEigenL2 μ Ω f)
    (hg : ContinuousOn (fun x => euclideanCliffordCoordinateEquiv m (g x)) Ω) {M : ℝ}
    (hgM : ∀ x ∈ Ω, ‖euclideanCliffordCoordinateEquiv m (g x)‖ ≤ M) :
    Integrable (fun x => euclideanCliffordCoordinateEquiv m (cliffordConj (g x) * f x))
        (volume.restrict Ω) ∧
      ∫ x in Ω, ‖euclideanCliffordCoordinateEquiv m (cliffordConj (g x) * f x)‖ ≤
        ‖cliffordMulCoord m‖ * ‖cliffordConjCoord m‖ * M *
          ∫ x in Ω, ‖euclideanCliffordCoordinateEquiv m (f x)‖ := by
  set c := ‖cliffordMulCoord m‖ * ‖cliffordConjCoord m‖
  have hc : 0 ≤ c := by positivity
  have heq : (fun x => euclideanCliffordCoordinateEquiv m (cliffordConj (g x) * f x)) =
      fun x => cliffordMulCoord m (cliffordConjCoord m (euclideanCliffordCoordinateEquiv m (g x)))
        (euclideanCliffordCoordinateEquiv m (f x)) := by
    funext x
    rw [cliffordConjCoord_apply, cliffordMulCoord_apply]
  have hpt : ∀ x ∈ Ω, ‖euclideanCliffordCoordinateEquiv m (cliffordConj (g x) * f x)‖ ≤
      c * M * ‖euclideanCliffordCoordinateEquiv m (f x)‖ := fun x hx => by
    refine (norm_euclideanCliffordCoordinateEquiv_mul_le _ _).trans ?_
    rw [← cliffordConjCoord_apply]
    have h1 := (cliffordConjCoord m).le_opNorm (euclideanCliffordCoordinateEquiv m (g x))
    have h2 := (mul_le_mul_of_nonneg_left (hgM x hx) (norm_nonneg (cliffordConjCoord m)))
    calc ‖cliffordMulCoord m‖ * ‖cliffordConjCoord m (euclideanCliffordCoordinateEquiv m (g x))‖ *
          ‖euclideanCliffordCoordinateEquiv m (f x)‖
        ≤ ‖cliffordMulCoord m‖ * (‖cliffordConjCoord m‖ * M) *
          ‖euclideanCliffordCoordinateEquiv m (f x)‖ := by gcongr; exact h1.trans h2
      _ = c * M * ‖euclideanCliffordCoordinateEquiv m (f x)‖ := by ring
  have hmeas : AEStronglyMeasurable (fun x => euclideanCliffordCoordinateEquiv m
      (cliffordConj (g x) * f x)) (volume.restrict Ω) := by
    rw [heq]
    have hc1 : ContinuousOn (fun x => cliffordConjCoord m (euclideanCliffordCoordinateEquiv m
        (g x))) Ω := (cliffordConjCoord m).continuous.comp_continuousOn hg
    have hf1 : ContinuousOn (fun x => euclideanCliffordCoordinateEquiv m (f x)) Ω :=
      hf.1.continuousOn
    exact (((cliffordMulCoord m).continuous.comp_continuousOn hc1).clm_apply
      hf1).aestronglyMeasurable hΩ.measurableSet
  have hfi := hf.integrable_norm_coord hΩ
  have hint : Integrable (fun x => euclideanCliffordCoordinateEquiv m (cliffordConj (g x) * f x))
      (volume.restrict Ω) :=
    (hfi.const_mul (c * M)).mono' hmeas ((ae_restrict_iff' hΩ.measurableSet).2
      (.of_forall fun x hx => hpt x hx))
  refine ⟨hint, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hint.norm (hfi.const_mul _) ((ae_restrict_iff' hΩ.measurableSet).2
    (.of_forall fun x hx => hpt x hx))

/-- **`B_λ(ρω′, ·) ∈ WL₂(B_m(1))`** [BSVA, Theorem 1.4], `m ≥ 2`, `0 ≤ ρ < 1`: a normally
convergent series of modes is an eigenfunction (`diracEigen_of_normalOnUnitBall`), and it is
bounded on the ball. -/
theorem isDiracEigenL2_diracEigenBergmanKernel (hn : 1 ≤ n) (μ : ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (w : unitSphere (n + 1)) :
    IsDiracEigenL2 μ {x | euclideanNormSq x < 1} (diracEigenBergmanKernel μ ρ w) := by
  obtain ⟨hcd, hD⟩ := diracEigen_of_normalOnUnitBall
    (fun k => diracEigenBergmanPoly_mem (n := n) μ k ρ w)
    (normalOnUnitBall_diracEigenBergman hn μ hρ0 hρ1 w)
  obtain ⟨b, hb, -, hbb⟩ := exists_summable_bound_diracEigenBergmanMode hn μ hρ0 hρ1 w
  have hBm := measurableSet_euclideanNormSq_lt_one (m := n + 1)
  have hK : diracEigenBergmanKernel μ ρ w = fun x => (𝔈).symm
      (∑' k, 𝔈 (diracEigenMode μ k (diracEigenBergmanPoly μ k ρ w) x)) := rfl
  have h1 : ContDiffOn ℝ 1 (fun x => 𝔈 (diracEigenBergmanKernel μ ρ w x))
      {x | euclideanNormSq x < 1} := by
    rw [hK]; exact hcd.of_le (by simp)
  refine ⟨h1, by rw [hK]; exact hD, ?_⟩
  set c := ‖(cliffordSelfCoordEquiv (n + 1) : EuclideanCliffordCoordinates (n + 1) →L[ℝ]
    CliffordSelf (n + 1))‖
  have hbound : ∀ x ∈ {x : EuclideanPoint (n + 1) | euclideanNormSq x < 1},
      ‖CliffordSelf.ofCl (diracEigenBergmanKernel μ ρ w x)‖ ≤ c * ∑' k, b k := fun x hx => by
    rw [ofCl_eq_cliffordSelfCoordEquiv]
    refine ((cliffordSelfCoordEquiv (n + 1) : EuclideanCliffordCoordinates (n + 1) →L[ℝ]
      CliffordSelf (n + 1)).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (hasSum_diracEigenBergmanKernel hn μ hρ0 hρ1 w
      (euclideanNorm_le_one_of_euclideanNormSq_lt_one hx)).norm_le_of_bounded hb.hasSum
      fun k => hbb k x (euclideanNorm_le_one_of_euclideanNormSq_lt_one hx)
  have hcont : ContinuousOn (fun x => ‖CliffordSelf.ofCl (diracEigenBergmanKernel μ ρ w x)‖ ^ 2)
      {x | euclideanNormSq x < 1} := by
    have h2 := ((cliffordSelfCoordEquiv (n + 1)).continuous.comp_continuousOn
      h1.continuousOn).norm.pow 2
    refine h2.congr fun x _ => ?_
    simp only [Function.comp_apply, ofCl_eq_cliffordSelfCoordEquiv, Pi.pow_apply]
  refine Integrable.of_bound (hcont.aestronglyMeasurable hBm) ((c * ∑' k, b k) ^ 2)
    ((ae_restrict_iff' hBm).2 (.of_forall fun x hx => ?_))
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hbound x hx) 2

/-! ## The reproducing property -/

/-- **`P(k)` of a trace by its integral**: if `P(k) F = a P|_S` and `Q(k) F = b (x P)|_S`, then
`(a² + b²) P(ω) = ∫ K_k(ω, η) (a − b η) F(η) dσ(η)`; for `a = u_k(1)`, `b = v_k(1)` this is
`smul_sphereRestrict_eq_sphereIntegral`. -/
theorem smul_sphereRestrict_eq_sphereIntegral_of_projection {F : CliffordSphereL2 (n + 1)}
    {k : ℕ} {Pk : CliffordPolynomial (n + 1)} {a b : ℝ}
    (h1 : sphericalMonogenicProjection (n + 1) k F = a • sphereRestrictL2 (n + 1) Pk)
    (h2 : sphericalMonogenicPositionProjection (n + 1) k F =
      b • sphereRestrictL2 (n + 1) (polynomialPosition Pk)) (ω : unitSphere (n + 1)) :
    (a ^ 2 + b ^ 2) • sphereRestrict (n + 1) Pk ω =
      sphereIntegral fun η => monogenicBasisKernel (n + 1) k ω η *
        ((a • (1 : EuclideanCliffordAlgebra (n + 1)) - b • ι₁ (𝔢 η)) * sphereL2Clifford F η) := by
  have hG : sphericalMonogenicProjection (n + 1) k (a • F - b • spherePositionL2 (n + 1) F) =
      (a ^ 2 + b ^ 2) • sphereRestrictL2 (n + 1) Pk := by
    rw [map_sub, map_smul, map_smul, sphericalMonogenicProjection_spherePositionL2, h1, h2,
      (spherePositionL2 (n + 1)).map_smul, ← spherePositionL2_sphereRestrictL2,
      spherePositionL2_spherePositionL2]
    module
  rw [sphericalMonogenicProjection_eq_sphereRestrictL2,
    ← (sphereRestrictL2 (n + 1)).map_smul] at hG
  have h3 := congrFun (sphereRestrict_eq_of_sphereRestrictL2_eq hG) ω
  rw [sphereRestrict_monogenicBasisKernelPolyL2, map_smul, Pi.smul_apply] at h3
  rw [← h3]
  refine sphereIntegral_congr_ae ?_
  filter_upwards [sphereL2Clifford_sub_spherePositionL2_ae_eq a b F] with η h
  rw [h]

/-- **Each mode is the integral of its term** [BSVA, proof of Theorem 1.4, pp. 7–8]: for
`f ∈ WL₂(B_m(1))` with degree-`k` polynomial `P_k`,
`∫_{B_m(1)} \overline{[α_k − x β_k] Q_k(x)} f(x) dV(x) = [α_k − x β_k] P_k (ρω′)`: in polar
coordinates the sphere integral at radius `R` is
`E_k⁻¹ (u_k(ρ) + v_k(ρ) ω′) (u_k(R)² + v_k(R)²) P_k(ω′)`
(`smul_sphereRestrict_eq_sphereIntegral_of_projection`), and `∫₀¹ R^{m−1} (u_k² + v_k²) = E_k`. -/
theorem integral_diracEigenBergmanMode (hn : 1 ≤ n) {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsDiracEigenL2 μ {x | euclideanNormSq x < 1} f) {k : ℕ}
    {Pk : CliffordPolynomial (n + 1)} (hPk : Pk ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hproj : ∀ R ∈ Ioo (0 : ℝ) 1,
      sphericalMonogenicProjection (n + 1) k (hardySlice f R) =
          modeRadialU n μ k R • sphereRestrictL2 (n + 1) Pk ∧
        sphericalMonogenicPositionProjection (n + 1) k (hardySlice f R) =
          modeRadialV n μ k R • sphereRestrictL2 (n + 1) (polynomialPosition Pk))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (w : unitSphere (n + 1)) :
    ∫ x in {x | euclideanNormSq x < 1},
        𝔈 (cliffordConj (diracEigenMode μ k (diracEigenBergmanPoly μ k ρ w) x) * f x) =
      𝔈 (diracEigenMode μ k Pk (ρ • 𝔢 w)) := by
  set B : Set (EuclideanPoint (n + 1)) := {x | euclideanNormSq x < 1} with hBdef
  have hBo : IsOpen B := isOpen_lt (contDiff_euclideanNormSq (k := 0)).continuous continuous_const
  have hBm : MeasurableSet B := hBo.measurableSet
  set E := diracEigenBergmanDenom n μ k
  have hE : 0 < E := diracEigenBergmanDenom_pos μ k
  set X : EuclideanCliffordAlgebra (n + 1) := modeRadialU n μ k ρ •
    (1 : EuclideanCliffordAlgebra (n + 1)) + modeRadialV n μ k ρ • ι₁ (𝔢 w)
  set g := diracEigenMode μ k (diracEigenBergmanPoly μ k ρ w)
  set h : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1) := fun x =>
    𝔈 (cliffordConj (g x) * f x)
  obtain ⟨b, -, -, hbb⟩ := exists_summable_bound_diracEigenBergmanMode hn μ hρ0 hρ1 w
  have hgc : Continuous fun x => 𝔈 (g x) := (contDiff_diracEigenMode μ k _).continuous
  have hhint : IntegrableOn h B :=
    (hf.integrable_coord_cliffordConj_mul hBo hgc.continuousOn (M := b k) fun x hx =>
      hbb k x (euclideanNorm_le_one_of_euclideanNormSq_lt_one hx)).1
  rw [← integral_indicator hBm, integral_eq_integral_Ioi_integral_unitSphere (by omega)
    ((integrable_indicator_iff hBm).2 hhint)]
  set V : EuclideanCliffordCoordinates (n + 1) := 𝔈 (E⁻¹ • (X * sphereRestrict (n + 1) Pk w))
  have hinner : EqOn (fun R => R ^ (n + 1 - 1) •
        ∫ η, B.indicator h (R • 𝔢 η) ∂sphereMeasure (n + 1))
      ((Iio (1 : ℝ)).indicator fun R =>
        (R ^ n * (modeRadialU n μ k R ^ 2 + modeRadialV n μ k R ^ 2)) • V) (Ioi 0) := by
    intro R hR
    have hR0 : 0 < R := hR
    simp only [Nat.add_sub_cancel]
    by_cases hR1 : R < 1
    · rw [indicator_of_mem (show R ∈ Iio (1 : ℝ) from hR1)]
      have hmem : ∀ η : unitSphere (n + 1), R • 𝔢 η ∈ B := fun η => by
        show euclideanNormSq (R • 𝔢 η) < 1
        rw [euclideanNormSq_smul_euclideanSpaceEquiv]; nlinarith
      simp only [indicator_of_mem (hmem _)]
      have hslice : sphereL2Clifford (hardySlice f R) =ᵐ[sphereMeasure (n + 1)]
          fun η => f (R • 𝔢 η) := by
        rw [hardySlice_of_continuous (continuous_trace_of_continuousOn (f := f)
          hf.1.continuousOn hR0.le hR1)]
        exact sphereL2Clifford_sphereDataL2_ae_eq _
      obtain ⟨hp1, hp2⟩ := hproj R ⟨hR0, hR1⟩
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
      have hS : (∫ η, h (R • 𝔢 η) ∂sphereMeasure (n + 1)) =
          𝔈 (sphereIntegral fun η => (E⁻¹ • X) * (monogenicBasisKernel (n + 1) k w η *
            (Z η * sphereL2Clifford (hardySlice f R) η))) := by
        rw [euclideanCliffordCoordinateEquiv_sphereIntegral]
        refine integral_congr_ae ?_
        filter_upwards [hslice] with η hη
        simp only [h, g, sphereCoordinates_apply, hη,
          cliffordConj_diracEigenMode_diracEigenBergmanPoly, Z, X, smul_mul_assoc, mul_assoc]
        rfl
      rw [hS, sphereIntegral_mul_left _ hint2, ← hP, mul_smul_comm, smul_mul_assoc, map_smul,
        smul_smul]
    · rw [indicator_of_notMem (show R ∉ Iio (1 : ℝ) from hR1)]
      have hnot : ∀ η : unitSphere (n + 1), R • 𝔢 η ∉ B := fun η => by
        show ¬ euclideanNormSq (R • 𝔢 η) < 1
        rw [euclideanNormSq_smul_euclideanSpaceEquiv]; push Not at hR1 ⊢; nlinarith
      simp only [indicator_of_notMem (hnot _), integral_zero, smul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi, integral_smul_const,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  change E • V = _
  rw [← map_smul, smul_smul, mul_inv_cancel₀ hE.ne', one_smul,
    diracEigenMode_smul_apply μ ((mem_homogeneousMonogenicSubmodule _).1 hPk).1,
    sphereRestrict_apply, sphereRestrict_apply, cliffordPolynomialRealize_polynomialPosition,
    add_mul, smul_mul_assoc, one_mul, smul_mul_assoc]
  rfl

/-- **The reproducing property** [BSVA, Theorem 1.4, pp. 6–8], `m ≥ 2`, `0 ≤ ρ < 1`: for
`f ∈ WL₂(B_m(1))`, `f(ρω′) = (B_λ(ρω′, ·), f) = ∫_{B_m(1)} \overline{B_λ(ρω′, x)} f(x) dV(x)`.
Each mode of the expansion of `f` (`exists_diracEigenMode_expansion`) is the integral of its term
(`integral_diracEigenBergmanMode`), and the terms are summable in `L¹(B_m(1))`
(`exists_summable_bound_diracEigenBergmanMode`, `IsDiracEigenL2.integrable_norm_coord`). -/
theorem IsDiracEigenL2.eq_diracEigenInner_diracEigenBergmanKernel (hn : 1 ≤ n) {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsDiracEigenL2 μ {x | euclideanNormSq x < 1} f) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (w : unitSphere (n + 1)) :
    f (ρ • 𝔢 w) =
      diracEigenInner {x | euclideanNormSq x < 1} (diracEigenBergmanKernel μ ρ w) f := by
  set B : Set (EuclideanPoint (n + 1)) := {x | euclideanNormSq x < 1} with hBdef
  have hBo : IsOpen B := isOpen_lt (contDiff_euclideanNormSq (k := 0)).continuous continuous_const
  have hBm : MeasurableSet B := hBo.measurableSet
  obtain ⟨P, hP, hproj, -, hsum⟩ := exists_diracEigenMode_expansion hn hf.1 hf.2.1
  have hx : euclideanNormSq (ρ • 𝔢 w) < 1 := by
    rw [euclideanNormSq_smul_euclideanSpaceEquiv]; nlinarith
  have h1 := hsum _ hx
  simp only [← fun k => integral_diracEigenBergmanMode hn hf (hP k) (hproj k) hρ0 hρ1 w] at h1
  obtain ⟨b, hbs, hb0, hbb⟩ := exists_summable_bound_diracEigenBergmanMode hn μ hρ0 hρ1 w
  set g : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun k =>
    diracEigenMode μ k (diracEigenBergmanPoly μ k ρ w)
  have hgc : ∀ k, Continuous fun x => 𝔈 (g k x) := fun k =>
    (contDiff_diracEigenMode μ k _).continuous
  have hI := fun k => hf.integrable_coord_cliffordConj_mul hBo (hgc k).continuousOn (M := b k)
    fun x hx => hbb k x (euclideanNorm_le_one_of_euclideanNormSq_lt_one hx)
  set c := ‖cliffordMulCoord (n + 1)‖ * ‖cliffordConjCoord (n + 1)‖
  have h2 := hasSum_integral_of_summable_integral_norm (μ := volume.restrict B)
    (F := fun k x => 𝔈 (cliffordConj (g k x) * f x)) (fun k => (hI k).1)
    (Summable.of_nonneg_of_le (fun k => integral_nonneg fun x => norm_nonneg _)
      (fun k => (hI k).2) ((hbs.mul_left c).mul_right _))
  have h3 : (∫ x in B, ∑' k, 𝔈 (cliffordConj (g k x) * f x)) =
      ∫ x in B, 𝔈 (cliffordConj (diracEigenBergmanKernel μ ρ w x) * f x) := by
    refine setIntegral_congr_fun hBm fun x hx => ?_
    have hs := hasSum_diracEigenBergmanKernel hn μ hρ0 hρ1 w
      (euclideanNorm_le_one_of_euclideanNormSq_lt_one hx)
    set L : EuclideanCliffordCoordinates (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1) :=
      (cliffordMulCoord (n + 1)).flip (𝔈 (f x)) ∘L cliffordConjCoord (n + 1)
    have hL : ∀ a, L (𝔈 a) = 𝔈 (cliffordConj a * f x) := fun a => by
      simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        cliffordConjCoord_apply, cliffordMulCoord_apply]
    have := (hs.mapL L).tsum_eq
    simp only [hL] at this
    exact this
  rw [h3, ← coord_diracEigenInner] at h2
  exact (𝔈).injective (h1.unique h2)

/-! ## The paper's Bessel–Gegenbauer form -/

/-- **The paper's term** [BSVA, Theorem 1.4]:
`(rρ)^{1−m/2} [J_ν(λr) − ω J_{ν+1}(λr)] (C_k^{m/2}(t) + ω ω′ C_{k−1}^{m/2}(t))
[J_ν(λρ) + ω′ J_{ν+1}(λρ)] /
(A_{m−1} (J_ν(λ)² + J_{ν+1}(λ)² − ((2k + m − 1)/λ) J_ν(λ) J_{ν+1}(λ)))`,
`ν = ν_k = k + m/2 − 1`, `t = ⟨ω, ω′⟩`, `m = n + 1`. -/
def diracEigenBergmanBesselTerm (μ ρ r : ℝ) (k : ℕ) (w ω : unitSphere (n + 1)) :
    EuclideanCliffordAlgebra (n + 1) :=
  ((r * ρ) ^ ((1 - (n : ℝ)) / 2) / ((sphereMeasure (n + 1)).real univ *
      (besselJ (besselOrder n k) μ ^ 2 + besselJ (besselOrder n k + 1) μ ^ 2 -
        (2 * k + n) / μ * besselJ (besselOrder n k) μ * besselJ (besselOrder n k + 1) μ))) •
    ((besselJ (besselOrder n k) (μ * r) • (1 : EuclideanCliffordAlgebra (n + 1)) -
        besselJ (besselOrder n k + 1) (μ * r) • ι₁ (𝔢 ω)) * gegenbauerHalfFactor n k ω w *
      (besselJ (besselOrder n k) (μ * ρ) • (1 : EuclideanCliffordAlgebra (n + 1)) +
        besselJ (besselOrder n k + 1) (μ * ρ) • ι₁ (𝔢 w)))

/-- **The kernel in the paper's form** [BSVA, Theorem 1.4], `λ > 0`, `0 < ρ, r < 1`, `m ≥ 3`:
`B_λ(ρω′, rω)` is the sum of the paper's terms (`diracEigenBergmanBesselTerm`), with
`A_{m−1} = σ(S^{m−1})`; the paper's denominator is `(2/λ)^{2k} 2^{m−2} E_k`
(`diracEigenBergmanDenom_eq`, `rpow_mul_besselJ_eq_modeRadial`). -/
theorem hasSum_diracEigenBergmanBesselTerm (hn : 2 ≤ n) {μ ρ r : ℝ} (hμ : 0 < μ) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hr0 : 0 < r) (hr1 : r < 1) (w ω : unitSphere (n + 1)) :
    HasSum (fun k => 𝔈 (diracEigenBergmanBesselTerm μ ρ r k w ω))
      (𝔈 (diracEigenBergmanKernel μ ρ w (r • 𝔢 ω))) := by
  have hx : euclideanNorm (r • 𝔢 ω) ≤ 1 := by
    rw [euclideanNorm_smul_euclideanSpaceEquiv hr0.le]; exact hr1.le
  refine (hasSum_diracEigenBergmanKernel (by omega) μ hρ0.le hρ1 w hx).congr_fun fun k => ?_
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
  set σ := (sphereMeasure (n + 1)).real univ
  obtain ⟨h1, h2⟩ := rpow_mul_besselJ_eq_modeRadial (n := n) hμ one_pos k
  obtain ⟨h3, h4⟩ := rpow_mul_besselJ_eq_modeRadial (n := n) hμ hr0 k
  obtain ⟨h5, h6⟩ := rpow_mul_besselJ_eq_modeRadial (n := n) hμ hρ0 k
  rw [mul_one] at h1 h2
  have hpr : (μ * r) ^ a = p * qr := Real.mul_rpow hμ.le hr0.le
  have hpρ : (μ * ρ) ^ a = p * qρ := Real.mul_rpow hμ.le hρ0.le
  rw [hpr] at h3 h4
  rw [hpρ] at h5 h6
  have e1 : besselJ (besselOrder n k) μ = s / p * modeRadialU n μ k 1 := by
    field_simp; linarith [h1]
  have e2 : besselJ (besselOrder n k + 1) μ = -(s / p * modeRadialV n μ k 1) := by
    field_simp; linarith [h2]
  have e3 : besselJ (besselOrder n k) (μ * r) = s / (p * qr) * modeRadialU n μ k r := by
    field_simp; linarith [h3]
  have e4 : besselJ (besselOrder n k + 1) (μ * r) = -(s / (p * qr) * modeRadialV n μ k r) := by
    field_simp; linarith [h4]
  have e5 : besselJ (besselOrder n k) (μ * ρ) = s / (p * qρ) * modeRadialU n μ k ρ := by
    field_simp; linarith [h5]
  have e6 : besselJ (besselOrder n k + 1) (μ * ρ) = -(s / (p * qρ) * modeRadialV n μ k ρ) := by
    field_simp; linarith [h6]
  have hrρ : (r * ρ) ^ a = qr * qρ := Real.mul_rpow hr0.le hρ0.le
  have hE := diracEigenBergmanDenom_eq (n := n) (by omega) hμ.ne' k
  have hE0 := diracEigenBergmanDenom_pos (n := n) μ k
  have hden : besselJ (besselOrder n k) μ ^ 2 + besselJ (besselOrder n k + 1) μ ^ 2 -
      (2 * k + n) / μ * besselJ (besselOrder n k) μ * besselJ (besselOrder n k + 1) μ =
      (s / p) ^ 2 * diracEigenBergmanDenom n μ k := by
    rw [e1, e2, hE]; ring
  rw [diracEigenBergmanBesselTerm, hden, hrρ, e3, e4, e5, e6,
    diracEigenMode_diracEigenBergmanPoly, sphereRestrict_diracEigenBergmanPoly,
    monogenicBasisKernel_eq_gegenbauerHalfFactor hn]
  set A := modeRadialU n μ k r • (1 : EuclideanCliffordAlgebra (n + 1)) +
    modeRadialV n μ k r • ι₁ (𝔢 ω)
  set Bρ := modeRadialU n μ k ρ • (1 : EuclideanCliffordAlgebra (n + 1)) -
    modeRadialV n μ k ρ • ι₁ (𝔢 w)
  set Gf := gegenbauerHalfFactor n k ω w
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

/-- **The reproducing kernel of `WL₂(B_m(1))` in the paper's form** [BSVA, Theorem 1.4], `λ > 0`,
`m ≥ 3`: a kernel `B` whose values at `rω`, `0 < r < 1`, are the sums of the paper's series
(`diracEigenBergmanBesselTerm`), with `B(ρ, ω′, ·) ∈ WL₂(B_m(1))` reproducing `WL₂(B_m(1))`. -/
theorem exists_diracEigenBergmanKernel_besselJ (hn : 2 ≤ n) {μ : ℝ} (hμ : 0 < μ) :
    ∃ B : ℝ → unitSphere (n + 1) → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) 1, ∀ w ω : unitSphere (n + 1),
        HasSum (fun k => 𝔈 (diracEigenBergmanBesselTerm μ ρ r k w ω)) (𝔈 (B ρ w (r • 𝔢 ω)))) ∧
      (∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ w : unitSphere (n + 1),
        IsDiracEigenL2 μ {x | euclideanNormSq x < 1} (B ρ w)) ∧
      ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        IsDiracEigenL2 μ {x | euclideanNormSq x < 1} f → ∀ ρ ∈ Ioo (0 : ℝ) 1,
          ∀ w : unitSphere (n + 1),
            f (ρ • 𝔢 w) = diracEigenInner {x | euclideanNormSq x < 1} (B ρ w) f :=
  ⟨diracEigenBergmanKernel μ, fun _ hρ _ hr w ω =>
    hasSum_diracEigenBergmanBesselTerm hn hμ hρ.1 hρ.2 hr.1 hr.2 w ω,
    fun _ hρ w => isDiracEigenL2_diracEigenBergmanKernel (by omega) μ hρ.1.le hρ.2 w,
    fun _ hf _ hρ w => hf.eq_diracEigenInner_diracEigenBergmanKernel (by omega) hρ.1.le hρ.2 w⟩

/-! ## The limit `λ → 0` -/

theorem continuous_modeRadialU_uncurry (n k : ℕ) :
    Continuous fun p : ℝ × ℝ => modeRadialU n p.1 k p.2 := by
  have h := (contDiff_normalizedBessel (neg_one_lt_besselOrder n k)).continuous
  simp only [modeRadialU, eigenRadialA]
  fun_prop

theorem continuous_modeRadialV_uncurry (n k : ℕ) :
    Continuous fun p : ℝ × ℝ => modeRadialV n p.1 k p.2 := by
  have h := (contDiff_normalizedBessel (neg_one_lt_besselOrder_add_one n k)).continuous
  simp only [modeRadialV, eigenRadialB]
  fun_prop

/-- `E_k` is continuous in `λ`. -/
theorem continuous_diracEigenBergmanDenom_param (n k : ℕ) :
    Continuous fun μ => diracEigenBergmanDenom n μ k := by
  have hU := continuous_modeRadialU_uncurry n k
  have hV := continuous_modeRadialV_uncurry n k
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun μ R => R ^ n * (modeRadialU n μ k R ^ 2 + modeRadialV n μ k R ^ 2))
    (by simp only [Function.uncurry_def]; fun_prop) 0 1

/-- At `λ = 0`: `u_k(R) = R^k/Γ(ν_k + 1)`, `v_k = 0` and `E_k = 1/(Γ(ν_k + 1)² (2k + m))`, so the
mode of `Q_k` at `rω` is `(2k + m) (rρ)^k K_k(ω, ω′)`. -/
theorem diracEigenMode_diracEigenBergmanPoly_zero (k : ℕ) (ρ r : ℝ) (w ω : unitSphere (n + 1)) :
    diracEigenMode 0 k (diracEigenBergmanPoly 0 k ρ w) (r • 𝔢 ω) =
      (((n : ℝ) + 2 * k + 1) * (r * ρ) ^ k) • monogenicBasisKernel (n + 1) k ω w := by
  set G := Real.Gamma (besselOrder n k + 1)
  have hG : 0 < G := Real.Gamma_pos_of_pos (by linarith [neg_one_lt_besselOrder n k])
  have hU : ∀ R, modeRadialU n 0 k R = R ^ k * G⁻¹ := fun R => by
    simp [modeRadialU, eigenRadialA, normalizedBessel_zero (neg_one_lt_besselOrder n k), G]
  have hV : ∀ R, modeRadialV n 0 k R = 0 := fun R => by simp [modeRadialV, eigenRadialB]
  have hE : diracEigenBergmanDenom n 0 k = G⁻¹ ^ 2 / (n + 2 * k + 1) := by
    have e : (fun R : ℝ => R ^ n * (modeRadialU n 0 k R ^ 2 + modeRadialV n 0 k R ^ 2)) =
        fun R => R ^ (n + 2 * k) * G⁻¹ ^ 2 := funext fun R => by
      rw [hU, hV, pow_add, pow_mul']; ring
    rw [diracEigenBergmanDenom, e, intervalIntegral.integral_mul_const, integral_pow]
    push_cast
    ring
  rw [diracEigenMode_diracEigenBergmanPoly, sphereRestrict_diracEigenBergmanPoly, hE, hU, hU, hV,
    hV]
  simp only [zero_smul, add_zero, sub_zero, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
    smul_smul]
  congr 1
  have : (0 : ℝ) < n + 2 * k + 1 := by positivity
  field_simp
  ring

/-- **A bound uniform in `|λ| ≤ 1`**: `|[α_k − x β_k] Q_k(x)| ≤ c (k + 1)^{2m+1} ρ^k` for
`|x| ≤ 1`, `0 ≤ ρ ≤ 1`, every `k`, `m ≥ 2` (`eigenRadial_bound_of_abs_le_one`). -/
theorem exists_bound_diracEigenBergmanMode_of_abs_le_one (hn : 1 ≤ n) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ μ : ℝ, |μ| ≤ 1 → ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ k (w : unitSphere (n + 1)) x,
      euclideanNorm x ≤ 1 →
        ‖𝔈 (diracEigenMode μ k (diracEigenBergmanPoly μ k ρ w) x)‖ ≤
          c * (((k : ℝ) + 1) ^ (2 * n + 3) * ρ ^ k) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_coord_ι_mul_le (n := n)
  obtain ⟨A, hA0, hA⟩ := exists_norm_monogenicBasisKernel_le_pow hn
  set CM := ‖cliffordMulCoord (n + 1)‖
  set E1 := ‖𝔈 (1 : EuclideanCliffordAlgebra (n + 1))‖
  have hCM : 0 ≤ CM := norm_nonneg (cliffordMulCoord (n + 1))
  have hE1 : 0 ≤ E1 := norm_nonneg _
  set c := 4 * (3 / 2 + C) * (CM * A * ((3 / 2 + C) * E1)) * (n + 2)
  refine ⟨c, by positivity, fun μ hμ ρ hρ k w x hx => ?_⟩
  obtain ⟨u, hu⟩ := exists_polar_unitSphere x
  rw [hu]
  set s := euclideanNorm x
  have hs0 : 0 ≤ s := euclideanNorm_nonneg x
  set G := Real.Gamma (besselOrder n k + 1)
  have hG : 0 < G := Real.Gamma_pos_of_pos (by linarith [neg_one_lt_besselOrder n k])
  obtain ⟨-, hsa, hsb⟩ := eigenRadial_bound_of_abs_le_one hn hμ k (s := s ^ 2)
    ⟨by positivity, by nlinarith⟩
  obtain ⟨-, hra, hrb⟩ := eigenRadial_bound_of_abs_le_one hn hμ k (s := ρ ^ 2)
    ⟨by positivity, by nlinarith [hρ.1, hρ.2]⟩
  have hW : G * (|modeRadialU n μ k s| + C * |modeRadialV n μ k s|) ≤ 3 / 2 + C := by
    have hs1 : s ^ k ≤ 1 := pow_le_one₀ hs0 hx
    have hs2 : s ^ (k + 1) ≤ 1 := pow_le_one₀ hs0 hx
    have e1 : G * |modeRadialU n μ k s| ≤ 3 / 2 := by
      rw [modeRadialU, abs_mul, abs_pow, abs_of_nonneg hs0, mul_left_comm]
      nlinarith [pow_nonneg hs0 k]
    have e2 : G * |modeRadialV n μ k s| ≤ 1 := by
      rw [modeRadialV, abs_neg, abs_mul, abs_pow, abs_of_nonneg hs0, mul_left_comm]
      nlinarith [pow_nonneg hs0 (k + 1), abs_nonneg μ]
    nlinarith [mul_le_mul_of_nonneg_left e2 hC0]
  have hX : G * (|modeRadialU n μ k ρ| + C * |modeRadialV n μ k ρ|) ≤ (3 / 2 + C) * ρ ^ k := by
    have hρk : ρ ^ (k + 1) ≤ ρ ^ k := pow_le_pow_of_le_one hρ.1 hρ.2 (by omega)
    have e1 : G * |modeRadialU n μ k ρ| ≤ 3 / 2 * ρ ^ k := by
      rw [modeRadialU, abs_mul, abs_pow, abs_of_nonneg hρ.1, mul_left_comm]
      nlinarith [pow_nonneg hρ.1 k]
    have e2 : G * |modeRadialV n μ k ρ| ≤ ρ ^ k := by
      rw [modeRadialV, abs_neg, abs_mul, abs_pow, abs_of_nonneg hρ.1, mul_left_comm]
      nlinarith [pow_nonneg hρ.1 (k + 1), abs_nonneg μ]
    nlinarith [mul_le_mul_of_nonneg_left e2 hC0]
  have hNk : (0 : ℝ) < n + 2 * k + 1 := by positivity
  have hG2 : 0 < 4 * G ^ 2 * (n + 2 * k + 1) := by positivity
  have hDinv : (diracEigenBergmanDenom n μ k)⁻¹ ≤ 4 * G ^ 2 * (n + 2 * k + 1) := by
    rw [inv_le_comm₀ (diracEigenBergmanDenom_pos μ k) hG2]
    simpa [one_div] using le_diracEigenBergmanDenom_of_le (n := n) (μ := μ) (k := k)
      fun t ht => (eigenRadial_bound_of_abs_le_one hn hμ k ht).1
  set X := |modeRadialU n μ k ρ| + C * |modeRadialV n μ k ρ|
  set Y := |modeRadialU n μ k s| + C * |modeRadialV n μ k s|
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  set K := CM * (A * ((k : ℝ) + 1) ^ (2 * n + 2)) * E1
  have hK0 : 0 ≤ K := by positivity
  have hQ : ‖𝔈 (sphereRestrict (n + 1) (diracEigenBergmanPoly μ k ρ w) u)‖ ≤
      (diracEigenBergmanDenom n μ k)⁻¹ * (K * X) := by
    have hc := norm_coord_smul_one_add_le hC (modeRadialU n μ k ρ) (-modeRadialV n μ k ρ) w
    rw [abs_neg, neg_smul, ← sub_eq_add_neg] at hc
    rw [sphereRestrict_diracEigenBergmanPoly, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 (diracEigenBergmanDenom_pos μ k).le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (diracEigenBergmanDenom_pos μ k).le)
    refine (norm_euclideanCliffordCoordinateEquiv_mul_le _ _).trans ?_
    calc CM * ‖𝔈 (monogenicBasisKernel (n + 1) k u w)‖ * ‖𝔈 (modeRadialU n μ k ρ •
          (1 : EuclideanCliffordAlgebra (n + 1)) - modeRadialV n μ k ρ • ι₁ (𝔢 w))‖
        ≤ CM * (A * ((k : ℝ) + 1) ^ (2 * n + 2)) * (X * E1) := by
          gcongr
          exact hA k u w
      _ = K * X := by simp only [K]; ring
  have hnk : (n : ℝ) + 2 * k + 1 ≤ (n + 2) * ((k : ℝ) + 1) := by
    have : (0 : ℝ) ≤ n * k := by positivity
    nlinarith
  refine (norm_coord_diracEigenMode_le_sup hC μ ((mem_homogeneousMonogenicSubmodule _).1
    (diracEigenBergmanPoly_mem μ k ρ w)).1 _ u).trans ?_
  calc Y * ‖𝔈 (sphereRestrict (n + 1) (diracEigenBergmanPoly μ k ρ w) u)‖
      ≤ Y * ((diracEigenBergmanDenom n μ k)⁻¹ * (K * X)) := by gcongr
    _ ≤ Y * (4 * G ^ 2 * (n + 2 * k + 1) * (K * X)) := by gcongr
    _ = 4 * K * (n + 2 * k + 1) * ((G * Y) * (G * X)) := by ring
    _ ≤ 4 * K * ((n + 2) * ((k : ℝ) + 1)) * ((3 / 2 + C) * ((3 / 2 + C) * ρ ^ k)) := by
        gcongr
    _ = c * (((k : ℝ) + 1) ^ (2 * n + 3) * ρ ^ k) := by simp only [c, K]; ring

/-- The terms of the kernel at `rω` are continuous in `λ`. -/
theorem continuous_diracEigenMode_diracEigenBergmanPoly_param (k : ℕ) (ρ r : ℝ)
    (w ω : unitSphere (n + 1)) :
    Continuous fun μ => 𝔈 (diracEigenMode μ k (diracEigenBergmanPoly μ k ρ w) (r • 𝔢 ω)) := by
  have hU := continuous_modeRadialU_param n k r
  have hV := continuous_modeRadialV_param n k r
  have hUρ := continuous_modeRadialU_param n k ρ
  have hVρ := continuous_modeRadialV_param n k ρ
  have hE : Continuous fun μ => (diracEigenBergmanDenom n μ k)⁻¹ :=
    (continuous_diracEigenBergmanDenom_param n k).inv₀ fun μ =>
      (diracEigenBergmanDenom_pos μ k).ne'
  have hA : Continuous fun μ : ℝ => 𝔈 (modeRadialU n μ k r •
      (1 : EuclideanCliffordAlgebra (n + 1)) + modeRadialV n μ k r • ι₁ (𝔢 ω)) := by
    simp only [map_add, map_smul]; fun_prop
  have hB : Continuous fun μ : ℝ => 𝔈 (modeRadialU n μ k ρ •
      (1 : EuclideanCliffordAlgebra (n + 1)) - modeRadialV n μ k ρ • ι₁ (𝔢 w)) := by
    simp only [map_sub, map_smul]; fun_prop
  have h1 := continuousOn_coord_mul (n := n) (s := univ)
    (continuousOn_const (c := 𝔈 (monogenicBasisKernel (n + 1) k ω w))) hB.continuousOn
  have h2 : Continuous fun μ => 𝔈 ((diracEigenBergmanDenom n μ k)⁻¹ •
      (monogenicBasisKernel (n + 1) k ω w * (modeRadialU n μ k ρ •
        (1 : EuclideanCliffordAlgebra (n + 1)) - modeRadialV n μ k ρ • ι₁ (𝔢 w)))) := by
    simp only [map_smul]
    exact hE.smul (continuousOn_univ.1 h1)
  have h3 := continuousOn_univ.1 (continuousOn_coord_mul (n := n) (s := univ) hA.continuousOn
    h2.continuousOn)
  refine h3.congr fun μ => ?_
  rw [diracEigenMode_diracEigenBergmanPoly, sphereRestrict_diracEigenBergmanPoly]

/-- **The formal limit `λ → 0`, as a limit** [BSVA, after Theorem 1.4, p. 8], `m ≥ 3`,
`0 ≤ ρ < 1`, `0 ≤ r ≤ 1`: `B_λ(ρω′, rω) → (1/A_{m−1}) ∑_k (2k + m) (ρr)^k
(C_k^{m/2}(t) + ω ω′ C_{k−1}^{m/2}(t))`, the Bergman kernel of the monogenic functions in the unit
ball; dominated convergence over the modes (`exists_bound_diracEigenBergmanMode_of_abs_le_one`). -/
theorem tendsto_diracEigenBergmanKernel_zero (hn : 2 ≤ n) {ρ r : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (w ω : unitSphere (n + 1)) :
    Tendsto (fun μ => 𝔈 (diracEigenBergmanKernel μ ρ w (r • 𝔢 ω))) (𝓝 0)
      (𝓝 (∑' k : ℕ, 𝔈 (((2 * (k : ℝ) + (n + 1)) * (ρ * r) ^ k *
        ((sphereMeasure (n + 1)).real univ)⁻¹) • gegenbauerHalfFactor n k ω w))) := by
  have hx : euclideanNorm (r • 𝔢 ω) ≤ 1 := by
    rw [euclideanNorm_smul_euclideanSpaceEquiv hr0]; exact hr1
  obtain ⟨c, hc0, hc⟩ := exists_bound_diracEigenBergmanMode_of_abs_le_one (n := n) (by omega)
  have hK : ∀ μ, 𝔈 (diracEigenBergmanKernel μ ρ w (r • 𝔢 ω)) =
      ∑' k, 𝔈 (diracEigenMode μ k (diracEigenBergmanPoly μ k ρ w) (r • 𝔢 ω)) := fun μ =>
    (hasSum_diracEigenBergmanKernel (by omega) μ hρ0 hρ1 w hx).tsum_eq.symm
  have hlim : ∀ k, 𝔈 (diracEigenMode 0 k (diracEigenBergmanPoly 0 k ρ w) (r • 𝔢 ω)) =
      𝔈 (((2 * (k : ℝ) + (n + 1)) * (ρ * r) ^ k * ((sphereMeasure (n + 1)).real univ)⁻¹) •
        gegenbauerHalfFactor n k ω w) := fun k => by
    rw [diracEigenMode_diracEigenBergmanPoly_zero, monogenicBasisKernel_eq_gegenbauerHalfFactor hn,
      smul_smul]
    congr 2
    ring
  simp only [hK, ← hlim]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun k : ℕ => c * (((k : ℝ) + 1) ^ (2 * n + 3) * ρ ^ k))
    ((summable_succ_pow_mul_pow (2 * n + 3) hρ0 hρ1).mul_left c)
    (fun k => (continuous_diracEigenMode_diracEigenBergmanPoly_param k ρ r w ω).tendsto 0) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with μ hμ k
  have hμ' : |μ| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hμ
  exact hc μ hμ' ρ ⟨hρ0, hρ1.le⟩ k w _ hx

/-- **The Bergman kernel of the monogenic functions in the unit ball** [BSVA, §1, p. 2], `m ≥ 3`,
`0 ≤ ρ < 1`, `0 ≤ r ≤ 1`: the kernel `B_λ` at `λ = 0` is
`B(ρω′, rω) = (1/A_{m−1}) ∑_k (2k + m)(ρr)^k (C_k^{m/2}(t) + ω ω′ C_{k−1}^{m/2}(t))`. -/
theorem hasSum_diracEigenBergmanKernel_zero (hn : 2 ≤ n) {ρ r : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (w ω : unitSphere (n + 1)) :
    HasSum (fun k : ℕ => 𝔈 (((2 * (k : ℝ) + (n + 1)) * (ρ * r) ^ k *
        ((sphereMeasure (n + 1)).real univ)⁻¹) • gegenbauerHalfFactor n k ω w))
      (𝔈 (diracEigenBergmanKernel 0 ρ w (r • 𝔢 ω))) := by
  have hx : euclideanNorm (r • 𝔢 ω) ≤ 1 := by
    rw [euclideanNorm_smul_euclideanSpaceEquiv hr0]; exact hr1
  have h := hasSum_diracEigenBergmanKernel (by omega) 0 hρ0 hρ1 w hx
  convert h using 1
  funext k
  rw [diracEigenMode_diracEigenBergmanPoly_zero, monogenicBasisKernel_eq_gegenbauerHalfFactor hn,
    smul_smul]
  congr 2
  ring

/-- **The Bergman kernel of the monogenic functions in the unit ball** [BSVA, §1, p. 2], `m ≥ 3`:
it belongs to `ML₂(B_m(1))`, reproduces, and is the series of
`hasSum_diracEigenBergmanKernel_zero`. -/
theorem exists_monogenicBergmanKernel_ball (hn : 2 ≤ n) :
    ∃ B : ℝ → unitSphere (n + 1) → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ ρ ∈ Ico (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, ∀ w ω : unitSphere (n + 1),
        HasSum (fun k : ℕ => 𝔈 (((2 * (k : ℝ) + (n + 1)) * (ρ * r) ^ k *
          ((sphereMeasure (n + 1)).real univ)⁻¹) • gegenbauerHalfFactor n k ω w))
          (𝔈 (B ρ w (r • 𝔢 ω)))) ∧
      (∀ ρ ∈ Ico (0 : ℝ) 1, ∀ w : unitSphere (n + 1),
        IsDiracEigenL2 0 {x | euclideanNormSq x < 1} (B ρ w)) ∧
      ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        IsDiracEigenL2 0 {x | euclideanNormSq x < 1} f → ∀ ρ ∈ Ico (0 : ℝ) 1,
          ∀ w : unitSphere (n + 1),
            f (ρ • 𝔢 w) = diracEigenInner {x | euclideanNormSq x < 1} (B ρ w) f :=
  ⟨diracEigenBergmanKernel 0, fun _ hρ _ hr w ω =>
    hasSum_diracEigenBergmanKernel_zero hn hρ.1 hρ.2 hr.1 hr.2 w ω,
    fun _ hρ w => isDiracEigenL2_diracEigenBergmanKernel (by omega) 0 hρ.1 hρ.2 w,
    fun _ hf _ hρ w => hf.eq_diracEigenInner_diracEigenBergmanKernel (by omega) hρ.1 hρ.2 w⟩

end CliffordAnalysis

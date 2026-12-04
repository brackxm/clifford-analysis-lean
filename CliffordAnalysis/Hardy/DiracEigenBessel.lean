/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.DiracEigenHardyModule
public import ClassicalAnalysis.SpecialFunctions.BesselFunction
public import ClassicalAnalysis.ODE.RadialSystemRegular

/-!
# Eigenfunctions of the Dirac operator in Bessel functions

[BDSVA, §4, p. 4; §5 (i), p. 7]: for real `λ` (written `μ`), every `C¹` solution of `∂ₓ f = λ f`
in the open unit ball of `ℝ^m`, `m = n + 1 ≥ 2`, is a normally convergent series of the modes
`[α_k(|x|²) − x β_k(|x|²)] P_k(x)`, `P_k ∈ M_k` unique, and conversely; this is the statement
that `∂ₓ − λ` is "of Frobenius type".  With `ν_k = k + m/2 − 1` (`besselOrder`) and the
normalized Bessel function `Λ_ν` of `ClassicalAnalysis/SpecialFunctions/NormalizedBessel.lean`,

  `α_k(s) = Λ_{ν_k}(λ² s)`, `β_k(s) = (λ/2) Λ_{ν_k+1}(λ² s)` (`eigenRadialA`, `eigenRadialB`),

so that `(λr)^{1−m/2} J_{ν_k}(λr) = 2^{1−m/2} (λ/2)^k r^k α_k(r²)` and
`(λr)^{1−m/2} J_{ν_k+1}(λr) = 2^{1−m/2} (λ/2)^k r^{k+1} β_k(r²)` for `λ, r > 0`.

## Main results

* `smoothDirac_diracEigenMode` — **the modes are eigenfunctions** on all of `ℝ^m`:
  `2α′ = −λβ` and `(m + 2k) β + 2s β′ = λα` (`hasDerivAt_eigenRadialA`, `eigenRadialB_identity`),
  through `∂ₓ(φ(|x|²) h) = 2φ′ x h + φ ∂ₓ h` (`smoothDirac_radial_smul_apply`).
* `rpow_smul_besselJ_eq_diracEigenMode` — the paper's form
  `(λr)^{1−m/2} [J_{ν_k}(λr) − ω J_{ν_k+1}(λr)] P(ω)` is the mode of `2^{1−m/2} (λ/2)^k P`, through
  `J_ν(z) = (z/2)^ν Λ_ν(z²)` (`ClassicalAnalysis.besselJ_eq_rpow_mul_normalizedBessel`).
* `exists_diracEigenMode_expansion` — **the expansion**: on the spheres `|x| = R` the degree-`k`
  pieces of `f` are `u_k(R) P_k|_S` and `v_k(R) (x P_k)|_S`, `u_k(R) = R^k α_k(R²)`,
  `v_k(R) = −R^{k+1} β_k(R²)` (`modeRadialU`, `modeRadialV`), the series converges normally
  (`NormalOnUnitBall`) and its sum is `f`.
* `diracEigenMode_expansion_unique` — the `P_k` are unique.
* `diracEigen_of_normalOnUnitBall` — **the converse**: a normally convergent series of modes is a
  smooth eigenfunction in the ball.
* `contDiffOn_of_diracEigen` — a `C¹` eigenfunction is smooth: its lift `e^{−λx₀} f(x)` is a null
  solution of the CK operator.
* `isDiracEigenHardy_diracEigenModeSum` — a normally convergent sum of modes with bounded energy
  `∑_k (u_k(R)² + v_k(R)²) ‖P_k‖²` lies in `H²_λ(B_m(1))`
  (`hasSum_norm_sq_hardySlice_diracEigenModeSum`).

## The argument

The library's Stokes identities for the mode coefficients `A_P(R)`, `A_{xP}(R)`
(`Hardy/DiracEigenHardyModes.lean`) give the radial system `a′ = (k/R) a + λ b`,
`b′ = −((n + k)/R) b − λ a`, which `(u_k, v_k)` solves too (`hasDerivAt_modeRadial`); since
`u_k² + v_k² > 0` on `(0, 1)` (`Λ_ν`, `Λ_{ν+1}` have no common zero), the regular solutions are the
multiples of `(u_k, v_k)` (`ClassicalAnalysis.exists_eq_smul_of_radial_system`), and an
orthonormal basis of `M_k` assembles the multiples into `P_k` (`exists_modePolynomial`).  For the
normal convergence, `|u_k(ρ)| ‖P_k‖ ≤ ‖f_ρ‖`, the asymptotics `Γ(ν_k + 1) Λ_{ν_k} → 1`
(`exists_eigenRadial_bound`) give `|u_k(s)| + |v_k(s)| = O((s/ρ)^k |u_k(ρ)|)`, and
`|P(ω)| ≤ (dim H_k/σ)^{1/2} ‖P‖_{L²}` with `dim H_k ≤ (k + 1)^m` (`Spherical/SupBound.lean`).  The
pointwise identity: the traces of the series converge uniformly on the spheres, their class in
`L²(S^{m−1})` is `∑_k (P(k) + Q(k)) f_R = f_R`, and continuous functions with the same class are
equal (`sphereContinuousL2_injective`); at the origin by continuity.

## Departures

`λ` is real: the paper's `λ ∈ ℂ₀` acting on `ℝ_m`-valued functions only makes sense for real `λ`.
The normalization of the modes is `α_k`, `β_k` rather than the paper's `(λr)^{1−m/2} J_ν(λr)`,
which differ by the factor `2^{1−m/2} (λ/2)^k` (nonzero for `λ ≠ 0`); ours also covers `λ = 0`,
where the expansion is the Taylor series of a monogenic function.  The Bessel functions of the
paper's statement are those of `ClassicalAnalysis/SpecialFunctions/BesselFunction.lean`, for positive arguments.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

/-! ## The radial factors -/

/-- The order `ν_k = k + m/2 − 1` of the Bessel functions of degree `k` in `ℝ^m`, `m = n + 1`. -/
def besselOrder (n k : ℕ) : ℝ := k + ((n : ℝ) - 1) / 2

theorem neg_one_lt_besselOrder (n k : ℕ) : -1 < besselOrder n k := by
  unfold besselOrder
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem neg_one_lt_besselOrder_add_one (n k : ℕ) : -1 < besselOrder n k + 1 := by
  linarith [neg_one_lt_besselOrder n k]

theorem besselOrder_succ (n k : ℕ) : besselOrder n (k + 1) = besselOrder n k + 1 := by
  unfold besselOrder; push_cast; ring

/-- The first radial factor `α_k(s) = Λ_{ν_k}(λ² s)`. -/
def eigenRadialA (n : ℕ) (μ : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  normalizedBessel (besselOrder n k) (μ ^ 2 * s)

/-- The second radial factor `β_k(s) = (λ/2) Λ_{ν_k+1}(λ² s)`. -/
def eigenRadialB (n : ℕ) (μ : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  μ / 2 * normalizedBessel (besselOrder n k + 1) (μ ^ 2 * s)

variable {n : ℕ}

theorem contDiff_eigenRadialA (μ : ℝ) (k : ℕ) : ContDiff ℝ ⊤ (eigenRadialA n μ k) :=
  (contDiff_normalizedBessel (neg_one_lt_besselOrder n k)).comp (contDiff_const.mul contDiff_id)

theorem contDiff_eigenRadialB (μ : ℝ) (k : ℕ) : ContDiff ℝ ⊤ (eigenRadialB n μ k) :=
  contDiff_const.mul ((contDiff_normalizedBessel (neg_one_lt_besselOrder_add_one n k)).comp
    (contDiff_const.mul contDiff_id))

/-- **`2α′ = −λβ`**. -/
theorem hasDerivAt_eigenRadialA (μ : ℝ) (k : ℕ) (s : ℝ) :
    HasDerivAt (eigenRadialA n μ k) (-(μ * eigenRadialB n μ k s) / 2) s := by
  have h : HasDerivAt (eigenRadialA n μ k) _ s :=
    (hasDerivAt_normalizedBessel (neg_one_lt_besselOrder n k) (μ ^ 2 * s)).comp s
      ((hasDerivAt_id s).const_mul (μ ^ 2))
  refine h.congr_deriv ?_
  simp only [eigenRadialB]
  ring

/-- The derivative of `β_k`. -/
theorem hasDerivAt_eigenRadialB (μ : ℝ) (k : ℕ) (s : ℝ) :
    HasDerivAt (eigenRadialB n μ k)
      (μ / 2 * (deriv (normalizedBessel (besselOrder n k + 1)) (μ ^ 2 * s) * μ ^ 2)) s := by
  have h := ((contDiff_normalizedBessel (neg_one_lt_besselOrder_add_one n k)).differentiable
    (by simp) (μ ^ 2 * s)).hasDerivAt.comp s ((hasDerivAt_id s).const_mul (μ ^ 2))
  have h' : HasDerivAt (eigenRadialB n μ k) _ s := h.const_mul (μ / 2)
  refine h'.congr_deriv ?_
  ring

/-- **`(m + 2k) β + 2s β′ = λ α`**, `m = n + 1`. -/
theorem eigenRadialB_identity (μ : ℝ) (k : ℕ) (s : ℝ) :
    ((n : ℝ) + 1 + 2 * k) * eigenRadialB n μ k s +
      2 * s * (μ / 2 * (deriv (normalizedBessel (besselOrder n k + 1)) (μ ^ 2 * s) * μ ^ 2)) =
      μ * eigenRadialA n μ k s := by
  have h := normalizedBessel_add_deriv (neg_one_lt_besselOrder n k) (μ ^ 2 * s)
  simp only [eigenRadialA, eigenRadialB]
  rw [← h]
  unfold besselOrder
  ring

/-- `|Γ(ν + 1) Λ_ν(t) − 1| ≤ 1/2` for `|t| ≤ ν + 1`. -/
theorem abs_gamma_mul_normalizedBessel_sub_one_le_half {ν t : ℝ} (hν : -1 < ν)
    (ht : |t| ≤ ν + 1) : |Real.Gamma (ν + 1) * normalizedBessel ν t - 1| ≤ 1 / 2 := by
  refine (abs_gamma_mul_normalizedBessel_sub_one_le hν t).trans
    (le_trans ?_ exp_quarter_sub_one_le)
  have hν1 : 0 < ν + 1 := by linarith
  refine sub_le_sub_right (Real.exp_le_exp.2 ?_) 1
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- **Uniform bounds on the radial factors**: for `k` large, `Γ(ν_k + 1) α_k(s) ∈ [1/2, 3/2]`
and `Γ(ν_k + 1) |β_k(s)| ≤ |λ|` for `0 ≤ s ≤ 1` (`abs_gamma_mul_normalizedBessel_sub_one_le`). -/
theorem exists_eigenRadial_bound (n : ℕ) (μ : ℝ) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ s ∈ Icc (0 : ℝ) 1,
    1 / 2 ≤ Real.Gamma (besselOrder n k + 1) * eigenRadialA n μ k s ∧
      Real.Gamma (besselOrder n k + 1) * |eigenRadialA n μ k s| ≤ 3 / 2 ∧
      Real.Gamma (besselOrder n k + 1) * |eigenRadialB n μ k s| ≤ |μ| := by
  refine ⟨⌈μ ^ 2⌉₊ + 1, fun k hk s hs => ?_⟩
  have hν := neg_one_lt_besselOrder n k
  have hk' : (⌈μ ^ 2⌉₊ : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have hceil := Nat.le_ceil (μ ^ 2)
  have hνk : (k : ℝ) - 1 / 2 ≤ besselOrder n k := by
    unfold besselOrder
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have ht : |μ ^ 2 * s| ≤ μ ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg μ) hs.1)]
    exact mul_le_of_le_one_right (sq_nonneg μ) hs.2
  have hA := abs_gamma_mul_normalizedBessel_sub_one_le_half hν (t := μ ^ 2 * s) (by linarith)
  have hB := abs_gamma_mul_normalizedBessel_sub_one_le_half (neg_one_lt_besselOrder_add_one n k)
    (t := μ ^ 2 * s) (by linarith)
  have hG := Real.Gamma_pos_of_pos (show 0 < besselOrder n k + 1 by linarith)
  have hG2 : Real.Gamma (besselOrder n k + 1 + 1) =
      (besselOrder n k + 1) * Real.Gamma (besselOrder n k + 1) :=
    Real.Gamma_add_one (by linarith)
  simp only [eigenRadialA, eigenRadialB]
  rw [abs_le] at hA hB
  refine ⟨by linarith, ?_, ?_⟩
  · rw [abs_le] at *
    rw [← abs_of_pos hG, ← abs_mul, abs_le]
    constructor <;> linarith
  · rw [abs_mul, abs_div, abs_two, ← mul_assoc, mul_comm (Real.Gamma _), mul_assoc,
      mul_comm (|μ| / 2)]
    have h1 : Real.Gamma (besselOrder n k + 1) *
        |normalizedBessel (besselOrder n k + 1) (μ ^ 2 * s)| ≤ 3 / 2 := by
      have hpos : 1 ≤ besselOrder n k + 1 := by
        have : (1 : ℝ) ≤ k := by linarith [hceil, sq_nonneg μ]
        linarith
      have h2 : Real.Gamma (besselOrder n k + 1 + 1) *
          |normalizedBessel (besselOrder n k + 1) (μ ^ 2 * s)| ≤ 3 / 2 := by
        rw [← abs_of_pos (Real.Gamma_pos_of_pos (show 0 < besselOrder n k + 1 + 1 by linarith)),
          ← abs_mul, abs_le]
        constructor <;> linarith
      rw [hG2, mul_assoc] at h2
      have h3 := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ Real.Gamma (besselOrder n k + 1)
        * |normalizedBessel (besselOrder n k + 1) (μ ^ 2 * s)|) hpos
      linarith
    have := abs_nonneg μ
    nlinarith

/-! ## Radial factors times Clifford-valued functions -/

/-- `∂ᵢ (φ(|x|²) h) = 2 xᵢ φ′(|x|²) h + φ(|x|²) ∂ᵢ h`. -/
theorem smoothPartial_radial_smul_apply {m : ℕ} {φ : ℝ → ℝ}
    {h : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hφ : DifferentiableAt ℝ φ (euclideanNormSq x))
    (hh : DifferentiableAt ℝ (cliffordCoordinates h) x) (i : Fin m) :
    smoothPartial i (fun y => φ (euclideanNormSq y) • h y) x =
      (2 * x i * deriv φ (euclideanNormSq x)) • h x +
        φ (euclideanNormSq x) • smoothPartial i h x := by
  apply (euclideanCliffordCoordinateEquiv m).injective
  funext s
  obtain ⟨C, hC⟩ : ∃ C, C = euclideanNormSq x - x i ^ 2 := ⟨_, rfl⟩
  have hCρ : C + x i ^ 2 = euclideanNormSq x := by rw [hC]; ring
  have hline : (fun t : ℝ => euclideanCliffordCoordinateEquiv m
      (φ (euclideanNormSq (Function.update x i t)) • h (Function.update x i t)) s) =
      fun t => φ (C + t ^ 2) *
        euclideanCliffordCoordinateEquiv m (h (Function.update x i t)) s := by
    funext t
    rw [map_smul, Pi.smul_apply, smul_eq_mul, euclideanNormSq_update, hC]
  have hq : HasDerivAt (fun t : ℝ => C + t ^ 2) (2 * x i) (x i) :=
    ((hasDerivAt_pow 2 (x i)).const_add C).congr_deriv (by norm_num)
  have hφ' : HasDerivAt (fun t : ℝ => φ (C + t ^ 2)) (deriv φ (C + x i ^ 2) * (2 * x i))
      (x i) := by
    rw [← hCρ] at hφ
    exact hφ.hasDerivAt.comp (x i) hq
  have hd : HasDerivAt (fun t => φ (C + t ^ 2) *
      euclideanCliffordCoordinateEquiv m (h (Function.update x i t)) s) _ (x i) :=
    hφ'.mul (hasDerivAt_coord_update hh i s)
  simp only [smoothPartial, LinearEquiv.apply_symm_apply]
  rw [hline, hd.deriv, hCρ, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  simp only [smoothPartial, LinearEquiv.apply_symm_apply, Function.update_eq_self]
  ring

/-- **`D(φ(|x|²) h) = 2 φ′(|x|²) x h + φ(|x|²) D h`**. -/
theorem smoothDirac_radial_smul_apply {m : ℕ} {φ : ℝ → ℝ}
    {h : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hφ : DifferentiableAt ℝ φ (euclideanNormSq x))
    (hh : DifferentiableAt ℝ (cliffordCoordinates h) x) :
    smoothDirac (fun y => φ (euclideanNormSq y) • h y) x =
      (2 * deriv φ (euclideanNormSq x)) •
          (CliffordAlgebra.ι (euclideanQuadraticForm m) x * h x) +
        φ (euclideanNormSq x) • smoothDirac h x := by
  simp only [smoothDirac, smoothPartial_radial_smul_apply hφ hh, smul_add, Finset.sum_add_distrib]
  congr 1
  · rw [ι_eq_sum_smul_generator, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_smul_comm, smul_mul_assoc, smul_smul]
    congr 1
    ring
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_eq_mul, mul_smul_comm]

/-! ## The modes -/

local notation "ι₁" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)

/-- **The mode** `[α_k(|x|²) − x β_k(|x|²)] P(x)` of degree `k` attached to a Clifford polynomial
`P` [BDSVA, §4, p. 4]. -/
def diracEigenMode (μ : ℝ) (k : ℕ) (P : CliffordPolynomial (n + 1)) (x : EuclideanPoint (n + 1)) :
    EuclideanCliffordAlgebra (n + 1) :=
  eigenRadialA n μ k (euclideanNormSq x) • cliffordPolynomialRealize (n + 1) P x -
    eigenRadialB n μ k (euclideanNormSq x) •
      cliffordPolynomialRealize (n + 1) (polynomialPosition P) x

theorem diracEigenMode_eq (μ : ℝ) (k : ℕ) (P : CliffordPolynomial (n + 1))
    (x : EuclideanPoint (n + 1)) :
    diracEigenMode μ k P x = eigenRadialA n μ k (euclideanNormSq x) • cliffordPolynomialRealize
      (n + 1) P x - eigenRadialB n μ k (euclideanNormSq x) • (ι₁ x *
        cliffordPolynomialRealize (n + 1) P x) := by
  rw [diracEigenMode, cliffordPolynomialRealize_polynomialPosition]
  rfl

theorem cliffordCoordinates_diracEigenMode (μ : ℝ) (k : ℕ) (P : CliffordPolynomial (n + 1)) :
    cliffordCoordinates (diracEigenMode μ k P) = fun x =>
      eigenRadialA n μ k (euclideanNormSq x) • cliffordCoordinates
        (cliffordPolynomialRealize (n + 1) P) x - eigenRadialB n μ k (euclideanNormSq x) •
          cliffordCoordinates (cliffordPolynomialRealize (n + 1) (polynomialPosition P)) x := by
  funext x
  simp [cliffordCoordinates_apply, diracEigenMode, map_sub, map_smul]

theorem polynomialPosition_smul (c : ℝ) (P : CliffordPolynomial (n + 1)) :
    polynomialPosition (c • P) = c • polynomialPosition P := by
  simp only [polynomialPosition, map_smul]

/-- The modes are linear in the polynomial. -/
theorem diracEigenMode_smul (μ : ℝ) (k : ℕ) (c : ℝ) (P : CliffordPolynomial (n + 1))
    (x : EuclideanPoint (n + 1)) :
    diracEigenMode μ k (c • P) x = c • diracEigenMode μ k P x := by
  rw [diracEigenMode, diracEigenMode, polynomialPosition, map_smul, map_smul, map_smul,
    ← polynomialPosition]
  simp only [Pi.smul_apply, smul_sub, smul_comm c]

/-- The modes are smooth. -/
theorem contDiff_diracEigenMode (μ : ℝ) (k : ℕ) (P : CliffordPolynomial (n + 1)) :
    ContDiff ℝ ∞ (cliffordCoordinates (diracEigenMode μ k P)) := by
  rw [cliffordCoordinates_diracEigenMode]
  have h1 : ContDiff ℝ ∞ (cliffordCoordinates (cliffordPolynomialRealize (n + 1) P)) :=
    cliffordPolynomialRealize_smooth P
  have h2 : ContDiff ℝ ∞ (cliffordCoordinates
      (cliffordPolynomialRealize (n + 1) (polynomialPosition P))) :=
    cliffordPolynomialRealize_smooth _
  exact ((((contDiff_eigenRadialA μ k).of_le le_top).comp contDiff_euclideanNormSq).smul h1).sub
    ((((contDiff_eigenRadialB μ k).of_le le_top).comp contDiff_euclideanNormSq).smul h2)

theorem differentiable_realize (P : CliffordPolynomial (n + 1)) :
    Differentiable ℝ (cliffordCoordinates (cliffordPolynomialRealize (n + 1) P)) :=
  (cliffordPolynomialRealize_smooth P).differentiable (by simp)

/-- **The modes are eigenfunctions** [BDSVA, §4, p. 4]: for `P` homogeneous monogenic of degree
`k`, `∂ₓ [α_k(|x|²) − x β_k(|x|²)] P(x) = λ [α_k(|x|²) − x β_k(|x|²)] P(x)` on all of `ℝ^m`:
`∂ₓ (α P) = 2α′ x P`, `∂ₓ (β x P) = −2|x|² β′ P − (m + 2k) β P`, and `2α′ = −λβ`,
`(m + 2k) β + 2sβ′ = λα`. -/
theorem smoothDirac_diracEigenMode (μ : ℝ) {k : ℕ} {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ homogeneousMonogenicSubmodule (n + 1) k) (x : EuclideanPoint (n + 1)) :
    smoothDirac (diracEigenMode μ k P) x = μ • diracEigenMode μ k P x := by
  obtain ⟨hPh, hPm⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  have hDP : smoothDirac (cliffordPolynomialRealize (n + 1) P) x = 0 := by
    rw [smoothDirac_cliffordPolynomialRealize, hPm, map_zero, Pi.zero_apply]
  have hDxP : smoothDirac (cliffordPolynomialRealize (n + 1) (polynomialPosition P)) x =
      -(((2 * k + (n + 1) : ℕ) : ℝ) • cliffordPolynomialRealize (n + 1) P x) := by
    rw [smoothDirac_cliffordPolynomialRealize,
      polynomialDirac_polynomialPosition_of_homogeneous_monogenic hPh hPm, map_neg, map_nsmul,
      Pi.neg_apply, Pi.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ]
  have hA := (hasDerivAt_eigenRadialA (n := n) μ k (euclideanNormSq x))
  have hB := (hasDerivAt_eigenRadialB (n := n) μ k (euclideanNormSq x))
  have e1 := smoothDirac_radial_smul_apply hA.differentiableAt (differentiable_realize P x)
  have e2 := smoothDirac_radial_smul_apply hB.differentiableAt
    (differentiable_realize (polynomialPosition P) x)
  have hd1 : DifferentiableAt ℝ (cliffordCoordinates fun y =>
      eigenRadialA n μ k (euclideanNormSq y) • cliffordPolynomialRealize (n + 1) P y) x := by
    have : (cliffordCoordinates fun y =>
        eigenRadialA n μ k (euclideanNormSq y) • cliffordPolynomialRealize (n + 1) P y) =
        fun y => eigenRadialA n μ k (euclideanNormSq y) •
          cliffordCoordinates (cliffordPolynomialRealize (n + 1) P) y := by
      funext y; simp [cliffordCoordinates_apply, map_smul]
    rw [this]
    exact (((contDiff_eigenRadialA μ k).differentiable (by simp) _).comp x
      ((contDiff_euclideanNormSq (k := 1)).differentiable one_ne_zero x)).smul
        (differentiable_realize P x)
  have hd2 : DifferentiableAt ℝ (cliffordCoordinates fun y =>
      -(eigenRadialB n μ k (euclideanNormSq y) •
        cliffordPolynomialRealize (n + 1) (polynomialPosition P) y)) x := by
    have : (cliffordCoordinates fun y => -(eigenRadialB n μ k (euclideanNormSq y) •
        cliffordPolynomialRealize (n + 1) (polynomialPosition P) y)) =
        fun y => -(eigenRadialB n μ k (euclideanNormSq y) •
          cliffordCoordinates (cliffordPolynomialRealize (n + 1) (polynomialPosition P)) y) := by
      funext y; simp [cliffordCoordinates_apply, map_smul]
    rw [this]
    exact ((((contDiff_eigenRadialB μ k).differentiable (by simp) _).comp x
      ((contDiff_euclideanNormSq (k := 1)).differentiable one_ne_zero x)).smul
        (differentiable_realize _ x)).neg
  have hd2' : DifferentiableAt ℝ (cliffordCoordinates fun y =>
      eigenRadialB n μ k (euclideanNormSq y) •
        cliffordPolynomialRealize (n + 1) (polynomialPosition P) y) x := by
    have h := hd2.neg
    rw [← cliffordCoordinates_neg] at h
    simpa using h
  have hsplit : diracEigenMode μ k P = fun y =>
      eigenRadialA n μ k (euclideanNormSq y) • cliffordPolynomialRealize (n + 1) P y +
        -(eigenRadialB n μ k (euclideanNormSq y) •
          cliffordPolynomialRealize (n + 1) (polynomialPosition P) y) := by
    funext y; rw [diracEigenMode, sub_eq_add_neg]
  rw [hsplit, smoothDirac_add_apply hd1 hd2, smoothDirac_neg_apply hd2', e1, e2, hDP, hDxP,
    hA.deriv, hB.deriv, cliffordPolynomialRealize_polynomialPosition]
  simp only [smoothPosition]
  rw [← mul_assoc (ι₁ x), ι_mul_ι_self, smul_mul_assoc, one_mul]
  have hid := eigenRadialB_identity (n := n) μ k (euclideanNormSq x)
  set a := eigenRadialA n μ k (euclideanNormSq x)
  set b := eigenRadialB n μ k (euclideanNormSq x)
  set d := μ / 2 * (deriv (normalizedBessel (besselOrder n k + 1)) (μ ^ 2 * euclideanNormSq x) *
    μ ^ 2)
  set X := ι₁ x * cliffordPolynomialRealize (n + 1) P x
  set Y := cliffordPolynomialRealize (n + 1) P x
  have hY : (μ * a) • Y = (((n : ℝ) + 1 + 2 * k) * b + 2 * euclideanNormSq x * d) • Y := by
    rw [hid]
  rw [smul_zero, add_zero]
  push_cast at hY ⊢
  have e : μ • (a • Y + -(b • X)) = (μ * a) • Y - (μ * b) • X := by module
  rw [e, hY]
  module

/-! ## Regularity of eigenfunctions -/

/-- **A `C¹` eigenfunction of the Dirac operator is smooth**, `m ≥ 1`: its lift
`e^{−λx₀} f(x)` is a `C¹` null solution of the CK operator `∂₀ + ∂ₓ`
(`ckPointDirac_diracEigenLift`), hence smooth (`contDiffOn_of_ckPointDirac_iterate_eqOn_zero`),
and `f` is its restriction to `x₀ = 0`. -/
theorem contDiffOn_of_diracEigen {m : ℕ} (hm : 1 ≤ m) {Ω : Set (EuclideanPoint m)}
    (hΩ : IsOpen Ω) {μ : ℝ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : ContDiffOn ℝ 1 (fun x => euclideanCliffordCoordinateEquiv m (f x)) Ω)
    (hD : EqOn (smoothDirac f) (fun x => μ • f x) Ω) :
    ContDiffOn ℝ ∞ (fun x => euclideanCliffordCoordinateEquiv m (f x)) Ω := by
  set U := diracEigenLiftDomain 0 Ω
  have hU : IsOpen U := isOpen_diracEigenLiftDomain hΩ 0
  have hL1 : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞)
      (fun y => euclideanCliffordCoordinateEquiv m (diracEigenLift μ f y)) U := by
    have h1 : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv m (f (Fin.tail y))) U :=
      hf.comp (contDiff_fin_tail.contDiffOn.of_le (by norm_cast)) fun y hy => hy.2
    have h2 : ContDiffOn ℝ 1 (fun y : EuclideanPoint (m + 1) => Real.exp (-(μ * y 0))) U := by
      fun_prop
    have := h2.smul h1
    simp only [diracEigenLift, map_smul]
    exact_mod_cast this
  have hLD : EqOn (ckPointDirac^[1] (diracEigenLift μ f)) 0 U := by
    intro y hy
    have hd : DifferentiableAt ℝ (fun x => euclideanCliffordCoordinateEquiv m (f x))
        (Fin.tail y) :=
      (hf.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hy.2)
    rw [Function.iterate_one, ckPointDirac_diracEigenLift μ hd, hD hy.2, sub_self, smul_zero]
    rfl
  have hL := contDiffOn_of_ckPointDirac_iterate_eqOn_zero hm hU hL1 hLD
  have hc : ContDiff ℝ ∞ (fun x : EuclideanPoint m => (Fin.cons 0 x : EuclideanPoint (m + 1))) := by
    refine contDiff_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : EuclideanPoint m => (0 : ℝ))
    · simpa using contDiff_apply ℝ (fun _ : Fin m => ℝ) j
  refine (hL.comp hc.contDiffOn fun x hx => ⟨by simp, by simpa [Fin.tail] using hx⟩).congr
    fun x _ => ?_
  simp [diracEigenLift]

/-! ## The radial parts of the modes on the spheres `|x| = R` -/

/-- `u_k(R) = R^k α_k(R²)`, the coefficient of `P` in the trace of the mode on `|x| = R`. -/
def modeRadialU (n : ℕ) (μ : ℝ) (k : ℕ) (R : ℝ) : ℝ := R ^ k * eigenRadialA n μ k (R ^ 2)

/-- `v_k(R) = −R^{k+1} β_k(R²)`, the coefficient of `ω P` in the trace of the mode on `|x| = R`. -/
def modeRadialV (n : ℕ) (μ : ℝ) (k : ℕ) (R : ℝ) : ℝ := -(R ^ (k + 1) * eigenRadialB n μ k (R ^ 2))

theorem continuous_modeRadialU (μ : ℝ) (k : ℕ) : Continuous (modeRadialU n μ k) :=
  (continuous_pow k).mul ((contDiff_eigenRadialA μ k).continuous.comp (continuous_pow 2))

theorem continuous_modeRadialV (μ : ℝ) (k : ℕ) : Continuous (modeRadialV n μ k) :=
  ((continuous_pow (k + 1)).mul ((contDiff_eigenRadialB μ k).continuous.comp
    (continuous_pow 2))).neg

/-- **The radial system of the modes**: `u′ = (k/R) u + λ v`, `v′ = −((n + k)/R) v − λ u`. -/
theorem hasDerivAt_modeRadial (μ : ℝ) (k : ℕ) {R : ℝ} (hR : R ≠ 0) :
    HasDerivAt (modeRadialU n μ k) (k / R * modeRadialU n μ k R + μ * modeRadialV n μ k R) R ∧
      HasDerivAt (modeRadialV n μ k)
        (-(((n + k : ℕ) : ℝ) / R * modeRadialV n μ k R) - μ * modeRadialU n μ k R) R := by
  have hsq : HasDerivAt (fun R : ℝ => R ^ 2) (2 * R) R := by
    simpa using hasDerivAt_pow 2 R
  have hA := (hasDerivAt_eigenRadialA (n := n) μ k (R ^ 2)).comp R hsq
  have hB := (hasDerivAt_eigenRadialB (n := n) μ k (R ^ 2)).comp R hsq
  have hid := eigenRadialB_identity (n := n) μ k (R ^ 2)
  constructor
  · refine ((hasDerivAt_pow k R).mul hA).congr_deriv ?_
    simp only [modeRadialU, modeRadialV, Function.comp_apply]
    rcases k with _ | k
    · simp only [pow_zero, CharP.cast_eq_zero, zero_div, zero_mul, zero_add, one_mul, pow_one]
      ring
    · rw [pow_succ]
      field_simp
      push_cast
      ring
  · have h := ((hasDerivAt_pow (k + 1) R).mul hB).neg
    refine h.congr_deriv ?_
    simp only [modeRadialU, modeRadialV, Function.comp_apply]
    set d := deriv (normalizedBessel (besselOrder n k + 1)) (μ ^ 2 * R ^ 2)
    have e : 2 * R ^ 2 * (μ / 2 * (d * μ ^ 2)) =
        μ * eigenRadialA n μ k (R ^ 2) - ((n : ℝ) + 1 + 2 * k) * eigenRadialB n μ k (R ^ 2) := by
      linarith
    push_cast
    rw [pow_succ]
    field_simp
    linear_combination (-(R * R ^ k)) * e

/-- `u_k² + v_k² ≠ 0` on `(0, ∞)`: `Λ_{ν_k}` and `Λ_{ν_k+1}` have no common zero. -/
theorem modeRadial_sq_add_sq_ne_zero (μ : ℝ) (k : ℕ) {R : ℝ} (hR : R ≠ 0) :
    modeRadialU n μ k R ^ 2 + modeRadialV n μ k R ^ 2 ≠ 0 := by
  have hpos : 0 < eigenRadialA n μ k (R ^ 2) ^ 2 + (R * eigenRadialB n μ k (R ^ 2)) ^ 2 := by
    by_cases hμ : μ = 0
    · have : eigenRadialA n μ k (R ^ 2) = (Real.Gamma (besselOrder n k + 1))⁻¹ := by
        simp [eigenRadialA, hμ, normalizedBessel_zero (neg_one_lt_besselOrder n k)]
      have hG := Real.Gamma_pos_of_pos (show 0 < besselOrder n k + 1 by
        linarith [neg_one_lt_besselOrder n k])
      rw [this]
      positivity
    · have h := sq_add_sq_normalizedBessel_pos (neg_one_lt_besselOrder n k) (μ ^ 2 * R ^ 2)
      have hc : 0 < (R * μ / 2) ^ 2 := by positivity
      have hc' : 0 < min 1 ((R * μ / 2) ^ 2) := lt_min one_pos hc
      calc 0 < min 1 ((R * μ / 2) ^ 2) * (normalizedBessel (besselOrder n k) (μ ^ 2 * R ^ 2) ^ 2
            + normalizedBessel (besselOrder n k + 1) (μ ^ 2 * R ^ 2) ^ 2) := mul_pos hc' h
        _ ≤ _ := by
          simp only [eigenRadialA, eigenRadialB]
          have h1 := min_le_left 1 ((R * μ / 2) ^ 2)
          have h2 := min_le_right 1 ((R * μ / 2) ^ 2)
          have := sq_nonneg (normalizedBessel (besselOrder n k) (μ ^ 2 * R ^ 2))
          have := sq_nonneg (normalizedBessel (besselOrder n k + 1) (μ ^ 2 * R ^ 2))
          nlinarith
  have e : modeRadialU n μ k R ^ 2 + modeRadialV n μ k R ^ 2 = (R ^ k) ^ 2 *
      (eigenRadialA n μ k (R ^ 2) ^ 2 + (R * eigenRadialB n μ k (R ^ 2)) ^ 2) := by
    simp only [modeRadialU, modeRadialV]; ring
  rw [e]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hR)) hpos.ne'

/-! ## The mode coefficients of an eigenfunction -/

local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **The mode coefficients are multiples of the Bessel ones**: for `∂ₓ f = λ f` in the unit
ball and `P` homogeneous monogenic of degree `k`, `n ≥ 1`, there is `c` with
`A_P(R) = c u_k(R)`, `A_{xP}(R) = c v_k(R)` on `(0, 1)` (`sphereCoeff`): both pairs solve the radial
system and are continuous at `0` (`ClassicalAnalysis.exists_eq_smul_of_radial_system`). -/
theorem exists_sphereCoeff_eq_mul (hn : 1 ≤ n) {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f {x | euclideanNormSq x < 1})
    (hD : EqOn (smoothDirac f) (fun x => μ • f x) {x | euclideanNormSq x < 1}) {k : ℕ}
    {P : CliffordPolynomial (n + 1)} (hP : P ∈ homogeneousMonogenicSubmodule (n + 1) k) :
    ∃ c : ℝ, ∀ R ∈ Ioo (0 : ℝ) 1, sphereCoeff f P R = c * modeRadialU n μ k R ∧
      sphereCoeff f (polynomialPosition P) R = c * modeRadialV n μ k R := by
  have ha := continuousOn_sphereCoeff hf.continuousOn P
  have hb := continuousOn_sphereCoeff hf.continuousOn (polynomialPosition P)
  refine ClassicalAnalysis.exists_eq_smul_of_radial_system (μ := μ) (k := k) (K := n + k)
    (by omega) ha hb
    (continuous_modeRadialU μ k).continuousOn (continuous_modeRadialV μ k).continuousOn
    (fun R hR => ?_) (fun R hR => ?_) (fun R hR => modeRadial_sq_add_sq_ne_zero μ k hR.1.ne')
  · exact ClassicalAnalysis.hasDerivAt_of_radial_integral ha hb
      (fun R hR => sphereCoeff_stokes_monogenic hf hD hP hR)
      (fun R hR => sphereCoeff_stokes_position hf hD hP hR) hR
  · exact hasDerivAt_modeRadial μ k hR.1.ne'

/-- **The mode on the sphere `|x| = R`**: `u_k(R) P(ω) + v_k(R) ω P(ω)`. -/
theorem diracEigenMode_smul_apply (μ : ℝ) {k : ℕ} {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ homogeneousCliffordSubmodule (n + 1) k) (R : ℝ) (u : unitSphere (n + 1)) :
    diracEigenMode μ k P (R • 𝔢 u) = modeRadialU n μ k R • sphereRestrict (n + 1) P u +
      modeRadialV n μ k R • sphereRestrict (n + 1) (polynomialPosition P) u := by
  have hxP : polynomialPosition P ∈ homogeneousCliffordSubmodule (n + 1) (k + 1) :=
    polynomialPositionPower_mem_homogeneous 1 hP
  rw [diracEigenMode, euclideanNormSq_smul_euclideanSpaceEquiv,
    cliffordPolynomialRealize_smul_of_mem_homogeneous hP,
    cliffordPolynomialRealize_smul_of_mem_homogeneous hxP, sphereRestrict_apply,
    sphereRestrict_apply, modeRadialU, modeRadialV, smul_smul, smul_smul, sub_eq_add_neg,
    ← neg_smul]
  congr 2 <;> ring

/-- **The trace of a mode in `L²(S^n)`**: `u_k(R) P|_S + v_k(R) (x P)|_S`. -/
theorem hardySlice_diracEigenMode (μ : ℝ) {k : ℕ} {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ homogeneousCliffordSubmodule (n + 1) k) (R : ℝ) :
    hardySlice (diracEigenMode μ k P) R = modeRadialU n μ k R • sphereRestrictL2 (n + 1) P +
      modeRadialV n μ k R • sphereRestrictL2 (n + 1) (polynomialPosition P) := by
  have hc : Continuous fun u : unitSphere (n + 1) =>
      cliffordCoordinates (diracEigenMode μ k P) (R • 𝔢 u) :=
    (contDiff_diracEigenMode μ k P).continuous.comp
      (((𝔢).continuous.comp continuous_subtype_val).const_smul R)
  rw [hardySlice_of_continuous hc, sphereDataL2, sphereRestrictL2, LinearMap.comp_apply,
    LinearMap.comp_apply]
  simp only [ContinuousLinearMap.coe_coe]
  rw [← (sphereContinuousL2 (n + 1)).map_smul, ← (sphereContinuousL2 (n + 1)).map_smul,
    ← (sphereContinuousL2 (n + 1)).map_add]
  congr 1
  ext u T
  simp [diracEigenMode_smul_apply μ hP, cliffordCoordinates_apply, sphereRestrictCoord,
    map_add, map_smul]

/-- `Q(k) F = ∑ᵢ ⟪Ω bᵢ, F⟫ Ω bᵢ` for an orthonormal basis `b` of `M_k`. -/
theorem sphericalMonogenicPositionProjection_eq_sum {N k : ℕ} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (sphericalMonogenicL2 N k)) (F : CliffordSphereL2 N) :
    sphericalMonogenicPositionProjection N k F =
      ∑ i, inner ℝ (spherePositionL2 N (b i : CliffordSphereL2 N)) F •
        spherePositionL2 N (b i : CliffordSphereL2 N) := by
  rw [sphericalMonogenicPositionProjection_eq_neg, sphericalMonogenicProjection,
    b.starProjection_eq_sum_rankOne]
  simp only [FunLike.coe_sum, Finset.sum_apply, InnerProductSpace.rankOne_apply, map_sum,
    map_smul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_spherePositionL2_left, neg_smul]

/-- **The degree-`k` parts of the traces of an eigenfunction**, `n ≥ 1`: there is `P_k ∈ M_k`
with `P(k) f_R = u_k(R) P_k|_S` and `Q(k) f_R = v_k(R) (x P_k)|_S` for `0 < R < 1`.  With an
orthonormal basis `Q_i` of `M_k`, `P(k) f_R = ∑ᵢ A_{Q_i}(R) Q_i` and
`Q(k) f_R = ∑ᵢ A_{x Q_i}(R) x Q_i` (`Q(k) = −Ω P(k) Ω`), and `A_{Q_i} = cᵢ u_k`,
`A_{x Q_i} = cᵢ v_k` (`exists_sphereCoeff_eq_mul`): `P_k = ∑ᵢ cᵢ Q_i`. -/
theorem exists_modePolynomial (hn : 1 ≤ n) {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f {x | euclideanNormSq x < 1})
    (hD : EqOn (smoothDirac f) (fun x => μ • f x) {x | euclideanNormSq x < 1}) (k : ℕ) :
    ∃ Pk ∈ homogeneousMonogenicSubmodule (n + 1) k, ∀ R ∈ Ioo (0 : ℝ) 1,
      sphericalMonogenicProjection (n + 1) k (hardySlice f R) =
          modeRadialU n μ k R • sphereRestrictL2 (n + 1) Pk ∧
        sphericalMonogenicPositionProjection (n + 1) k (hardySlice f R) =
          modeRadialV n μ k R • sphereRestrictL2 (n + 1) (polynomialPosition Pk) := by
  set e := stdOrthonormalBasis ℝ (sphericalMonogenicL2 (n + 1) k)
  have hmem : ∀ i, ∃ P ∈ homogeneousMonogenicSubmodule (n + 1) k,
      sphereRestrictL2 (n + 1) P = (e i : CliffordSphereL2 (n + 1)) := fun i =>
    Submodule.mem_map.1 (e i).2
  choose Q hQ hQe using hmem
  choose c hc using fun i => exists_sphereCoeff_eq_mul (μ := μ) hn hf hD (hQ i)
  have hpos : polynomialPosition (∑ i, c i • Q i) = ∑ i, c i • polynomialPosition (Q i) := by
    simp only [polynomialPosition, map_sum, map_smul]
  refine ⟨∑ i, c i • Q i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hQ i),
    fun R hR => ⟨?_, ?_⟩⟩
  · rw [sphericalMonogenicProjection, e.starProjection_eq_sum_rankOne]
    simp only [FunLike.coe_sum, Finset.sum_apply, InnerProductSpace.rankOne_apply]
    rw [map_sum (sphereRestrictL2 (n + 1)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hQe i, inner_sphereRestrictL2_hardySlice hf.continuousOn _ hR.1.le hR.2,
      (hc i R hR).1, (sphereRestrictL2 (n + 1)).map_smul, smul_smul, mul_comm]
  · rw [hpos, map_sum (sphereRestrictL2 (n + 1)), Finset.smul_sum,
      sphericalMonogenicPositionProjection_eq_sum e]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : spherePositionL2 (n + 1) (e i : CliffordSphereL2 (n + 1)) =
        sphereRestrictL2 (n + 1) (polynomialPosition (Q i)) := by
      rw [← hQe i, spherePositionL2_sphereRestrictL2]
    rw [h2, inner_sphereRestrictL2_hardySlice hf.continuousOn _ hR.1.le hR.2, (hc i R hR).2,
      (sphereRestrictL2 (n + 1)).map_smul, smul_smul, mul_comm]

/-! ## The expansion -/

/-- **Normal convergence in the open unit ball**: on each closed ball `|x| ≤ r < 1` the terms
are bounded, in coordinates, by a summable sequence. -/
def NormalOnUnitBall {m : ℕ} (g : ℕ → EuclideanPoint m → EuclideanCliffordAlgebra m) : Prop :=
  ∀ r < 1, ∃ M : ℕ → ℝ, Summable M ∧
    ∀ k x, euclideanNorm x ≤ r → ‖euclideanCliffordCoordinateEquiv m (g k x)‖ ≤ M k

/-- Polar form `x = |x| ω`. -/
theorem exists_polar_unitSphere (x : EuclideanPoint (n + 1)) :
    ∃ u : unitSphere (n + 1), x = euclideanNorm x • 𝔢 u := by
  by_cases hx : x = 0
  · refine ⟨⟨EuclideanSpace.single 0 1, by simp⟩, ?_⟩
    simp [hx, euclideanNorm, euclideanNormSq]
  · obtain ⟨r, hr, u, rfl⟩ := exists_eq_smul_euclideanSpaceEquiv hx
    exact ⟨u, by rw [euclideanNorm_smul_euclideanSpaceEquiv hr.le]⟩

/-- Left multiplication by a unit vector is bounded in coordinates. -/
theorem exists_norm_coord_ι_mul_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : unitSphere (n + 1))
    (a : EuclideanCliffordAlgebra (n + 1)), ‖𝔈 (ι₁ (𝔢 u) * a)‖ ≤ C * ‖𝔈 a‖ := by
  set L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanCliffordCoordinates (n + 1) :=
    LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ ι₁ ∘ₗ (𝔢).toLinearMap)
  refine ⟨‖cliffordMulCoord (n + 1)‖ * ‖L‖, by positivity, fun u a => ?_⟩
  refine (norm_euclideanCliffordCoordinateEquiv_mul_le _ _).trans ?_
  have h1 : ‖𝔈 (ι₁ (𝔢 u))‖ ≤ ‖L‖ := by
    have := L.le_opNorm (u : EuclideanSpace ℝ (Fin (n + 1)))
    rw [show ‖(u : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 from mem_unitSphere_iff.1 u.2,
      mul_one] at this
    exact this
  gcongr

/-- **A bound for a mode on the sphere `|x| = s`**: `|u_k(s)| + C |v_k(s)|` times
`√(dim H_k/σ) ‖P‖_{L²(S)}` (`abs_euclideanCliffordCoordinateEquiv_sphereRestrict_le`). -/
theorem norm_coord_diracEigenMode_le {C : ℝ}
    (hC : ∀ (u : unitSphere (n + 1)) (a : EuclideanCliffordAlgebra (n + 1)),
      ‖𝔈 (ι₁ (𝔢 u) * a)‖ ≤ C * ‖𝔈 a‖) (hC0 : 0 ≤ C) (μ : ℝ) {k : ℕ}
    {P : CliffordPolynomial (n + 1)} (hP : P ∈ homogeneousMonogenicSubmodule (n + 1) k) (s : ℝ)
    (u : unitSphere (n + 1)) :
    ‖𝔈 (diracEigenMode μ k P (s • 𝔢 u))‖ ≤ (|modeRadialU n μ k s| + C * |modeRadialV n μ k s|) *
      (sphericalHarmonicSupConst (n + 1) k * ‖sphereRestrictL2 (n + 1) P‖) := by
  obtain ⟨hPh, hPm⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  have hPH : P ∈ homogeneousHarmonicSubmodule (n + 1) k :=
    (mem_homogeneousHarmonicSubmodule P).2 ⟨hPh, PolynomialMonogenic.polynomialHarmonic P hPm⟩
  have hP0 : ‖𝔈 (sphereRestrict (n + 1) P u)‖ ≤
      sphericalHarmonicSupConst (n + 1) k * ‖sphereRestrictL2 (n + 1) P‖ :=
    (pi_norm_le_iff_of_nonneg (by
      have : 0 ≤ sphericalHarmonicSupConst (n + 1) k := Real.sqrt_nonneg _
      positivity)).2 fun T =>
      abs_euclideanCliffordCoordinateEquiv_sphereRestrict_le hPH u T
  have hxP : sphereRestrict (n + 1) (polynomialPosition P) u =
      ι₁ (𝔢 u) * sphereRestrict (n + 1) P u := by
    rw [sphereRestrict_apply, sphereRestrict_apply, cliffordPolynomialRealize_polynomialPosition]
    rfl
  rw [diracEigenMode_smul_apply μ hPh, map_add, map_smul, map_smul, hxP]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
  have h2 := (hC u (sphereRestrict (n + 1) P u)).trans (mul_le_mul_of_nonneg_left hP0 hC0)
  have hu := abs_nonneg (modeRadialU n μ k s)
  have hv := abs_nonneg (modeRadialV n μ k s)
  calc |modeRadialU n μ k s| * ‖𝔈 (sphereRestrict (n + 1) P u)‖ +
        |modeRadialV n μ k s| * ‖𝔈 (ι₁ (𝔢 ↑u) * sphereRestrict (n + 1) P u)‖
      ≤ |modeRadialU n μ k s| * (sphericalHarmonicSupConst (n + 1) k *
          ‖sphereRestrictL2 (n + 1) P‖) + |modeRadialV n μ k s| * (C *
          (sphericalHarmonicSupConst (n + 1) k * ‖sphereRestrictL2 (n + 1) P‖)) := by gcongr
    _ = _ := by ring

/-- `‖P|_S‖_{L²} ≤ ‖sphereContinuousL2‖ sup_S |P|`. -/
theorem norm_sphereRestrictL2_le {N : ℕ} (P : CliffordPolynomial N) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ η, ‖euclideanCliffordCoordinateEquiv N (sphereRestrict N P η)‖ ≤ q) :
    ‖sphereRestrictL2 N P‖ ≤ ‖sphereContinuousL2 N‖ * q := by
  rw [sphereRestrictL2, LinearMap.comp_apply]
  exact ((sphereContinuousL2 N).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le _ hq).2 h) (norm_nonneg _))

/-- `sphereContinuousL2` is injective: continuous functions equal almost everywhere are equal. -/
theorem sphereContinuousL2_injective {N : ℕ} : Function.Injective (sphereContinuousL2 N) := by
  intro F G h
  have hG : sphereContinuousL2 N F =ᵐ[sphereMeasure N]
      fun u => cliffordCoordinatesEuclideanEquiv N (G u) := by
    rw [h]; exact sphereContinuousL2_ae_eq G
  have h1 : (cliffordCoordinatesEuclideanEquiv N ∘ F) =ᵐ[sphereMeasure N]
      (cliffordCoordinatesEuclideanEquiv N ∘ G) := (sphereContinuousL2_ae_eq F).symm.trans hG
  rw [Continuous.ae_eq_iff_eq _ ((cliffordCoordinatesEuclideanEquiv N).continuous.comp F.continuous)
    ((cliffordCoordinatesEuclideanEquiv N).continuous.comp G.continuous)] at h1
  ext u T
  have := congrFun h1 u
  simp only [Function.comp_apply] at this
  rw [(cliffordCoordinatesEuclideanEquiv N).injective this]

/-- **Normal convergence of the expansion**: if the traces of the `k`-th degree pieces are
`u_k(R) P_k|_S + v_k(R) (x P_k)|_S` for `0 < R < 1`, as for a `C¹` eigenfunction
(`exists_modePolynomial`), then `∑_k [α_k − x β_k] P_k` converges normally in the open ball:
`|u_k(ρ)| ‖P_k‖ ≤ ‖f_ρ‖`, and for `k` large `|u_k(s)| + |v_k(s)| ≤ C (s/ρ)^k |u_k(ρ)|`
(`exists_eigenRadial_bound`), while `|P(ω)| ≤ √(dim H_k/σ) ‖P‖` with `dim H_k ≤ (k + 1)^m`. -/
theorem normalOnUnitBall_diracEigenMode {μ : ℝ} {F : ℝ → CliffordSphereL2 (n + 1)}
    {P : ℕ → CliffordPolynomial (n + 1)} (hP : ∀ k, P k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hproj : ∀ k, ∀ R ∈ Ioo (0 : ℝ) 1,
      sphericalMonogenicProjection (n + 1) k (F R) = modeRadialU n μ k R • sphereRestrictL2 (n + 1)
        (P k)) :
    NormalOnUnitBall fun k => diracEigenMode μ k (P k) := by
  intro r hr
  set r' := max r 0 with hr'
  have hr'0 : 0 ≤ r' := le_max_right _ _
  have hr'1 : r' < 1 := max_lt hr one_pos
  set ρ := (r' + 1) / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by linarith
  have hr'ρ : r' < ρ := by linarith
  set θ := r' / ρ with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := (div_lt_one hρ0).2 hr'ρ
  set Cρ := ‖F ρ‖ with hCρ
  obtain ⟨C, hC0, hC⟩ := exists_norm_coord_ι_mul_le (n := n)
  obtain ⟨k₀, hk₀⟩ := exists_eigenRadial_bound n μ
  have hPk : ∀ k, |modeRadialU n μ k ρ| * ‖sphereRestrictL2 (n + 1) (P k)‖ ≤ Cρ := fun k => by
    rw [← Real.norm_eq_abs, ← norm_smul, ← hproj k ρ ⟨hρ0, hρ1⟩]
    exact Submodule.norm_starProjection_apply_le _ _
  set S := fun k => sphericalHarmonicSupConst (n + 1) k
  set A := 2 * Cρ * (3 / 2 + C * |μ|)
  -- the small degrees, by compactness
  have hsmall : ∀ k, ∃ B : ℝ, ∀ x ∈ euclideanClosedBall (0 : EuclideanPoint (n + 1)) r',
      ‖𝔈 (diracEigenMode μ k (P k) x)‖ ≤ B := fun k => by
    obtain ⟨B, hB⟩ :=
      (isCompact_euclideanClosedBall (0 : EuclideanPoint (n + 1)) r').exists_bound_of_continuousOn
      ((contDiff_diracEigenMode μ k (P k)).continuous.continuousOn)
    exact ⟨B, fun x hx => hB x hx⟩
  choose B hB using hsmall
  refine ⟨fun k => (if k < k₀ then |B k| else 0) + A * (θ ^ k * S k), ?_, fun k x hx => ?_⟩
  · refine (summable_of_ne_finset_zero (s := Finset.range k₀) fun k hk => ?_).add
      ((summable_pow_mul_sphericalHarmonicSupConst (by omega) hθ0 hθ1).mul_left A)
    rw [Finset.mem_range] at hk
    simp [hk]
  have hS0 : ∀ k, 0 ≤ S k := fun k => Real.sqrt_nonneg _
  have hA0 : 0 ≤ A := by positivity
  have hxr : euclideanNorm x ≤ r' := hx.trans (le_max_left _ _)
  by_cases hk : k < k₀
  · have h1 := hB k x (by simpa [euclideanClosedBall] using hxr)
    simp only [hk, ite_true]
    have : 0 ≤ A * (θ ^ k * S k) := mul_nonneg hA0 (mul_nonneg (pow_nonneg hθ0 k) (hS0 k))
    linarith [le_abs_self (B k)]
  · simp only [hk, ite_false, zero_add]
    push Not at hk
    obtain ⟨u, hu⟩ := exists_polar_unitSphere x
    set s := euclideanNorm x
    have hs0 : 0 ≤ s := euclideanNorm_nonneg x
    rw [hu]
    refine (norm_coord_diracEigenMode_le hC hC0 μ (hP k) s u).trans ?_
    obtain ⟨hρa, -, -⟩ := hk₀ k hk (ρ ^ 2) ⟨by positivity, by nlinarith⟩
    obtain ⟨-, hsa, hsb⟩ := hk₀ k hk (s ^ 2) ⟨by positivity, by nlinarith⟩
    set G := Real.Gamma (besselOrder n k + 1)
    have hG : 0 < G := Real.Gamma_pos_of_pos (by linarith [neg_one_lt_besselOrder n k])
    have hu' : G * |modeRadialU n μ k s| ≤ r' ^ k * (3 / 2) := by
      rw [modeRadialU, abs_mul, abs_pow, abs_of_nonneg hs0, mul_left_comm]
      exact mul_le_mul (pow_le_pow_left₀ hs0 hxr k) hsa (by positivity) (by positivity)
    have hv' : G * |modeRadialV n μ k s| ≤ |μ| * r' ^ k := by
      rw [modeRadialV, abs_neg, abs_mul, abs_pow, abs_of_nonneg hs0, mul_left_comm, pow_succ]
      have hs1 : s ≤ 1 := by linarith
      calc s ^ k * s * (G * |eigenRadialB n μ k (s ^ 2)|) ≤ r' ^ k * 1 * |μ| :=
            mul_le_mul (mul_le_mul (pow_le_pow_left₀ hs0 hxr k) hs1 hs0 (by positivity)) hsb
              (by positivity) (by positivity)
        _ = |μ| * r' ^ k := by ring
    have hρu : ρ ^ k / 2 ≤ G * |modeRadialU n μ k ρ| := by
      rw [modeRadialU, abs_mul, abs_pow, abs_of_pos hρ0, mul_left_comm]
      have := le_abs_self (G * eigenRadialA n μ k (ρ ^ 2))
      rw [abs_mul, abs_of_pos hG] at this
      nlinarith [pow_pos hρ0 k]
    have hPn : ‖sphereRestrictL2 (n + 1) (P k)‖ ≤ 2 * G * Cρ / ρ ^ k := by
      rw [le_div_iff₀ (pow_pos hρ0 k)]
      have := hPk k
      have hn0 := norm_nonneg (sphereRestrictL2 (n + 1) (P k))
      nlinarith
    have hθk : θ ^ k = r' ^ k / ρ ^ k := by rw [hθ, div_pow]
    calc (|modeRadialU n μ k s| + C * |modeRadialV n μ k s|) *
          (S k * ‖sphereRestrictL2 (n + 1) (P k)‖)
        ≤ ((3 / 2 + C * |μ|) * r' ^ k / G) * (S k * (2 * G * Cρ / ρ ^ k)) := by
          refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hPn (hS0 k))
            (mul_nonneg (hS0 k) (norm_nonneg _)) (by positivity)
          rw [le_div_iff₀ hG]
          nlinarith
      _ = A * (θ ^ k * S k) := by
          rw [hθk]
          field_simp
          ring

/-- The pointwise expansion off the origin: the trace of the series on `|x| = R` converges
uniformly, its class in `L²(S^n)` is `∑_k (P(k) + Q(k)) f_R = f_R`, and continuous functions with
the same class are equal (`sphereContinuousL2_injective`). -/
theorem hasSum_diracEigenMode_of_ne_zero {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hfc : ContinuousOn (cliffordCoordinates f) {x | euclideanNormSq x < 1})
    {P : ℕ → CliffordPolynomial (n + 1)} (hP : ∀ k, P k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hproj : ∀ k, ∀ R ∈ Ioo (0 : ℝ) 1,
      sphericalMonogenicProjection (n + 1) k (hardySlice f R) =
          modeRadialU n μ k R • sphereRestrictL2 (n + 1) (P k) ∧
        sphericalMonogenicPositionProjection (n + 1) k (hardySlice f R) =
          modeRadialV n μ k R • sphereRestrictL2 (n + 1) (polynomialPosition (P k)))
    (hN : NormalOnUnitBall fun k => diracEigenMode μ k (P k)) {x : EuclideanPoint (n + 1)}
    (hx : euclideanNormSq x < 1) (hx0 : x ≠ 0) :
    HasSum (fun k => 𝔈 (diracEigenMode μ k (P k) x)) (𝔈 (f x)) := by
  obtain ⟨u, hu⟩ := exists_polar_unitSphere x
  set R := euclideanNorm x with hRdef
  have hR0 : 0 < R := by
    rw [hRdef, euclideanNorm, Real.sqrt_pos]
    exact lt_of_le_of_ne (euclideanNormSq_nonneg x) (euclideanNormSq_ne_zero hx0).symm
  have hR1 : R < 1 := by
    rw [hRdef, euclideanNorm, Real.sqrt_lt' one_pos]
    simpa using hx
  obtain ⟨M, hMs, hM⟩ := hN R hR1
  have hM0 : ∀ k, 0 ≤ M k := fun k =>
    (norm_nonneg _).trans (hM k 0 (by simp [euclideanNorm, euclideanNormSq, hR0.le]))
  have hGc : ∀ k, Continuous fun w : unitSphere (n + 1) =>
      cliffordCoordinates (diracEigenMode μ k (P k)) (R • 𝔢 w) :=
    fun k => (contDiff_diracEigenMode μ k (P k)).continuous.comp
      (((𝔢).continuous.comp continuous_subtype_val).const_smul R)
  set G : ℕ → C(unitSphere (n + 1), EuclideanCliffordCoordinates (n + 1)) := fun k => ⟨_, hGc k⟩
  have hGb : ∀ k, ‖G k‖ ≤ M k := fun k =>
    (ContinuousMap.norm_le _ (hM0 k)).2 fun w => hM k _
      (by rw [euclideanNorm_smul_euclideanSpaceEquiv hR0.le])
  have hGs : Summable G := Summable.of_norm_bounded hMs hGb
  have hfR : Continuous fun w : unitSphere (n + 1) => cliffordCoordinates f (R • 𝔢 w) :=
    continuous_trace_of_continuousOn hfc hR0.le hR1
  have hslice : ∀ k, sphereContinuousL2 (n + 1) (G k) =
      sphericalMonogenicProjection (n + 1) k (hardySlice f R) +
        sphericalMonogenicPositionProjection (n + 1) k (hardySlice f R) := fun k => by
    rw [(hproj k R ⟨hR0, hR1⟩).1, (hproj k R ⟨hR0, hR1⟩).2, ← hardySlice_diracEigenMode μ
      ((mem_homogeneousMonogenicSubmodule _).1 (hP k)).1 R, hardySlice_of_continuous (hGc k),
      sphereDataL2]
  have h1 : HasSum (fun k => sphereContinuousL2 (n + 1) (G k))
      (sphereContinuousL2 (n + 1) (∑' k, G k)) := (sphereContinuousL2 (n + 1)).hasSum hGs.hasSum
  simp only [hslice] at h1
  have h2 := hasSum_sphericalMonogenicProjection_add (hardySlice f R)
  have h3 := h1.unique h2
  rw [hardySlice_of_continuous hfR, sphereDataL2] at h3
  have h4 := sphereContinuousL2_injective h3
  have h5 : HasSum (fun k => G k u) ((∑' k, G k) u) := ContinuousMap.hasSum_apply hGs.hasSum u
  have h6 : (∑' k, G k) u = 𝔈 (f (R • 𝔢 u)) := by rw [h4]; rfl
  rw [h6] at h5
  have h7 : HasSum (fun k => 𝔈 (diracEigenMode μ k (P k) (R • 𝔢 u))) (𝔈 (f (R • 𝔢 u))) := h5
  rwa [← hu] at h7

/-- The sum of a normally convergent series of modes is continuous on the open ball. -/
theorem continuousOn_tsum_diracEigenMode {μ : ℝ} {P : ℕ → CliffordPolynomial (n + 1)}
    (hN : NormalOnUnitBall fun k => diracEigenMode μ k (P k)) {r : ℝ} (hr : r < 1) :
    ContinuousOn (fun x => ∑' k, 𝔈 (diracEigenMode μ k (P k) x))
      (euclideanClosedBall 0 r) := by
  obtain ⟨M, hMs, hM⟩ := hN r hr
  exact continuousOn_tsum (fun k => (contDiff_diracEigenMode μ k (P k)).continuous.continuousOn)
    hMs fun k x hx => hM k x (by simpa [euclideanClosedBall] using hx)

/-- **The expansion of eigenfunctions of the Dirac operator in Bessel functions**
[BDSVA, §4, p. 4; §5 (i), p. 7]: for `n ≥ 1` (`m = n + 1 ≥ 2`), real `λ` and `f` of class `C¹` in
the open unit ball with `∂ₓ f = λ f` there, there are `P_k ∈ M_k` with
`f(x) = ∑_k [α_k(|x|²) − x β_k(|x|²)] P_k(x)`, `α_k(s) = Λ_{ν_k}(λ² s)`,
`β_k(s) = (λ/2) Λ_{ν_k+1}(λ² s)`, the series converging normally in the open ball; on the spheres
`|x| = R` the degree-`k` pieces of `f` are `u_k(R) P_k|_S` and `v_k(R) (x P_k)|_S`. -/
theorem exists_diracEigenMode_expansion (hn : 1 ≤ n) {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f {x | euclideanNormSq x < 1})
    (hD : EqOn (smoothDirac f) (fun x => μ • f x) {x | euclideanNormSq x < 1}) :
    ∃ P : ℕ → CliffordPolynomial (n + 1), (∀ k, P k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      (∀ k, ∀ R ∈ Ioo (0 : ℝ) 1,
        sphericalMonogenicProjection (n + 1) k (hardySlice f R) =
            modeRadialU n μ k R • sphereRestrictL2 (n + 1) (P k) ∧
          sphericalMonogenicPositionProjection (n + 1) k (hardySlice f R) =
            modeRadialV n μ k R • sphereRestrictL2 (n + 1) (polynomialPosition (P k))) ∧
      NormalOnUnitBall (fun k => diracEigenMode μ k (P k)) ∧
      ∀ x, euclideanNormSq x < 1 → HasSum (fun k => 𝔈 (diracEigenMode μ k (P k) x)) (𝔈 (f x)) := by
  choose P hP hproj using exists_modePolynomial (μ := μ) hn hf hD
  have hN := normalOnUnitBall_diracEigenMode hP (fun k R hR => (hproj k R hR).1)
  refine ⟨P, hP, hproj, hN, fun x hx => ?_⟩
  have hfc : ContinuousOn (cliffordCoordinates f) {x | euclideanNormSq x < 1} := hf.continuousOn
  by_cases hx0 : x ≠ 0
  · exact hasSum_diracEigenMode_of_ne_zero hfc hP hproj hN hx hx0
  push Not at hx0
  subst hx0
  obtain ⟨M, hMs, hM⟩ := hN (1 / 2) (by norm_num)
  have hsum : Summable fun k => 𝔈 (diracEigenMode μ k (P k) 0) :=
    Summable.of_norm_bounded hMs fun k => hM k 0 (by simp [euclideanNorm, euclideanNormSq])
  refine (hsum.hasSum_iff).2 ?_
  -- continuity at the origin
  set g := fun x => ∑' k, 𝔈 (diracEigenMode μ k (P k) x)
  have hB : euclideanBall (0 : EuclideanPoint (n + 1)) (1 / 2) ∈ 𝓝 0 :=
    (isOpen_euclideanBall 0 _).mem_nhds (by simp [euclideanBall, euclideanNorm, euclideanNormSq])
  have hgc : ContinuousAt g 0 :=
    ((continuousOn_tsum_diracEigenMode hN (r := 1 / 2) (by norm_num)).mono
      (euclideanBall_subset_euclideanClosedBall _ _)).continuousAt hB
  have hfc0 : ContinuousAt (fun x => 𝔈 (f x)) 0 :=
    hfc.continuousAt ((isOpen_lt (contDiff_euclideanNormSq (k := 0)).continuous
      continuous_const).mem_nhds (by simp [euclideanNormSq]))
  have heq : ∀ᶠ y in 𝓝[≠] (0 : EuclideanPoint (n + 1)), g y = 𝔈 (f y) := by
    filter_upwards [nhdsWithin_le_nhds hB, self_mem_nhdsWithin] with y hy hy0
    have hy1 : euclideanNormSq y < 1 := by
      have h := hy
      simp only [euclideanBall, sub_zero, mem_ofPred_eq, euclideanNorm] at h
      have := Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 2) |>.1 h
      nlinarith
    exact (hasSum_diracEigenMode_of_ne_zero hfc hP hproj hN hy1 hy0).tsum_eq
  exact tendsto_nhds_unique ((hgc.tendsto.mono_left nhdsWithin_le_nhds).congr' heq)
    (hfc0.tendsto.mono_left nhdsWithin_le_nhds)

/-! ## Uniqueness of the expansion -/

theorem mem_sphericalMonogenicL2_of_mem {N j : ℕ} {D : CliffordPolynomial N}
    (hD : D ∈ homogeneousMonogenicSubmodule N j) :
    sphereRestrictL2 N D ∈ sphericalMonogenicL2 N j :=
  Submodule.mem_map_of_mem hD

theorem mem_sphericalMonogenicPositionL2_of_mem {N j : ℕ} {D : CliffordPolynomial N}
    (hD : D ∈ homogeneousMonogenicSubmodule N j) :
    sphereRestrictL2 N (polynomialPosition D) ∈ sphericalMonogenicPositionL2 N j :=
  ⟨_, ⟨D, hD, rfl⟩, rfl⟩

/-- `P(k)` on the trace of a mode of degree `j`: the trace itself if `j = k`, else `0`. -/
theorem sphericalMonogenicProjection_mode {N j k : ℕ} {D : CliffordPolynomial N}
    (hD : D ∈ homogeneousMonogenicSubmodule N j) (a b : ℝ) :
    sphericalMonogenicProjection N k (a • sphereRestrictL2 N D +
      b • sphereRestrictL2 N (polynomialPosition D)) =
        if j = k then a • sphereRestrictL2 N D else 0 := by
  have h2 : sphericalMonogenicProjection N k (sphereRestrictL2 N (polynomialPosition D)) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).2
      ((sphericalMonogenicL2_isOrtho_sphericalMonogenicPositionL2 k j).symm.le
        (mem_sphericalMonogenicPositionL2_of_mem hD))
  rw [map_add, map_smul, map_smul, h2, smul_zero, add_zero]
  split_ifs with hjk
  · subst hjk
    rw [sphericalMonogenicProjection, Submodule.starProjection_eq_self_iff.2
      (mem_sphericalMonogenicL2_of_mem hD)]
  · rw [sphericalMonogenicProjection, (Submodule.starProjection_apply_eq_zero_iff _).2
      ((sphericalMonogenicL2_isOrtho hjk).le (mem_sphericalMonogenicL2_of_mem hD)),
      smul_zero]

/-- `Q(k)` on the trace of a mode of degree `j`. -/
theorem sphericalMonogenicPositionProjection_mode {N j k : ℕ} {D : CliffordPolynomial N}
    (hD : D ∈ homogeneousMonogenicSubmodule N j) (a b : ℝ) :
    sphericalMonogenicPositionProjection N k (a • sphereRestrictL2 N D +
      b • sphereRestrictL2 N (polynomialPosition D)) =
        if j = k then b • sphereRestrictL2 N (polynomialPosition D) else 0 := by
  have h1 : sphericalMonogenicPositionProjection N k (sphereRestrictL2 N D) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).2
      ((sphericalMonogenicL2_isOrtho_sphericalMonogenicPositionL2 j k).le
        (mem_sphericalMonogenicL2_of_mem hD))
  rw [map_add, map_smul, map_smul, h1, smul_zero, zero_add]
  split_ifs with hjk
  · subst hjk
    rw [sphericalMonogenicPositionProjection, Submodule.starProjection_eq_self_iff.2
      (mem_sphericalMonogenicPositionL2_of_mem hD)]
  · rw [sphericalMonogenicPositionProjection, (Submodule.starProjection_apply_eq_zero_iff _).2
      ((sphericalMonogenicPositionL2_isOrtho hjk).le
        (mem_sphericalMonogenicPositionL2_of_mem hD)), smul_zero]

theorem diracEigenMode_sub (μ : ℝ) (k : ℕ) (P Q : CliffordPolynomial (n + 1))
    (x : EuclideanPoint (n + 1)) :
    diracEigenMode μ k (P - Q) x = diracEigenMode μ k P x - diracEigenMode μ k Q x := by
  simp only [diracEigenMode, polynomialPosition, map_sub, Pi.sub_apply, smul_sub]
  abel

/-- A polynomial of `M_k` whose class in `L²(S^n)` vanishes is `0`. -/
theorem eq_zero_of_sphereRestrictL2_eq_zero {k : ℕ} {D : CliffordPolynomial (n + 1)}
    (hD : D ∈ homogeneousMonogenicSubmodule (n + 1) k) (h : sphereRestrictL2 (n + 1) D = 0) :
    D = 0 := by
  refine eq_zero_of_sphereRestrict_eq_zero (by omega)
    ((mem_homogeneousMonogenicSubmodule D).1 hD).1 ?_
  have h' := sphereRestrict_eq_of_sphereRestrictL2_eq (P := D) (Q := 0) (by rw [h, map_zero])
  rw [h', map_zero]

/-- **The expansion is unique** [BDSVA, §4, p. 4]: two normally convergent series of modes with
the same sum in the open ball have the same coefficients `P_k`: on `|x| = R` the series converges
uniformly, and `P(k)`, `Q(k)` pick out `u_k(R) P_k|_S` and `v_k(R) (x P_k)|_S`, which do not both
vanish (`modeRadial_sq_add_sq_ne_zero`). -/
theorem diracEigenMode_expansion_unique {μ : ℝ} {P Q : ℕ → CliffordPolynomial (n + 1)}
    (hP : ∀ k, P k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hQ : ∀ k, Q k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hNP : NormalOnUnitBall fun k => diracEigenMode μ k (P k))
    (hNQ : NormalOnUnitBall fun k => diracEigenMode μ k (Q k))
    (h : ∀ x, euclideanNormSq x < 1 → ∑' k, 𝔈 (diracEigenMode μ k (P k) x) =
      ∑' k, 𝔈 (diracEigenMode μ k (Q k) x)) : P = Q := by
  funext k
  set D : ℕ → CliffordPolynomial (n + 1) := fun j => P j - Q j
  have hD : ∀ j, D j ∈ homogeneousMonogenicSubmodule (n + 1) j := fun j => sub_mem (hP j) (hQ j)
  set R : ℝ := 1 / 2
  have hR0 : (0 : ℝ) ≤ R := by norm_num
  obtain ⟨MP, hMPs, hMP⟩ := hNP R (by norm_num)
  obtain ⟨MQ, hMQs, hMQ⟩ := hNQ R (by norm_num)
  have hGc : ∀ j, Continuous fun w : unitSphere (n + 1) =>
      cliffordCoordinates (diracEigenMode μ j (D j)) (R • 𝔢 w) :=
    fun j => (contDiff_diracEigenMode μ j (D j)).continuous.comp
      (((𝔢).continuous.comp continuous_subtype_val).const_smul R)
  set G : ℕ → C(unitSphere (n + 1), EuclideanCliffordCoordinates (n + 1)) := fun j => ⟨_, hGc j⟩
  have hnorm : ∀ w : unitSphere (n + 1), euclideanNorm (R • 𝔢 w) ≤ R := fun w => by
    rw [euclideanNorm_smul_euclideanSpaceEquiv hR0]
  have hM0 : ∀ j, 0 ≤ MP j + MQ j := fun j => add_nonneg
    ((norm_nonneg _).trans (hMP j _ (hnorm ⟨EuclideanSpace.single 0 1, by simp⟩)))
    ((norm_nonneg _).trans (hMQ j _ (hnorm ⟨EuclideanSpace.single 0 1, by simp⟩)))
  have hGb : ∀ j, ‖G j‖ ≤ MP j + MQ j := fun j =>
    (ContinuousMap.norm_le _ (hM0 j)).2 fun w => by
      change ‖𝔈 (diracEigenMode μ j (P j - Q j) (R • 𝔢 w))‖ ≤ _
      rw [diracEigenMode_sub, map_sub]
      exact (norm_sub_le _ _).trans (add_le_add (hMP j _ (hnorm w)) (hMQ j _ (hnorm w)))
  have hGs : Summable G := Summable.of_norm_bounded (hMPs.add hMQs) hGb
  have hG0 : ∑' j, G j = 0 := by
    ext w T
    have hw := ContinuousMap.hasSum_apply hGs.hasSum w
    have hsP : Summable fun j => 𝔈 (diracEigenMode μ j (P j) (R • 𝔢 w)) :=
      Summable.of_norm_bounded hMPs fun j => hMP j _ (hnorm w)
    have hsQ : Summable fun j => 𝔈 (diracEigenMode μ j (Q j) (R • 𝔢 w)) :=
      Summable.of_norm_bounded hMQs fun j => hMQ j _ (hnorm w)
    have hx : euclideanNormSq (R • 𝔢 w) < 1 := by
      rw [euclideanNormSq_smul_euclideanSpaceEquiv]; norm_num [R]
    have e : (fun j => G j w) = fun j => 𝔈 (diracEigenMode μ j (P j) (R • 𝔢 w)) -
        𝔈 (diracEigenMode μ j (Q j) (R • 𝔢 w)) := funext fun j => by
      change 𝔈 (diracEigenMode μ j (P j - Q j) (R • 𝔢 w)) = _
      rw [diracEigenMode_sub, map_sub]
    rw [e] at hw
    have := hw.unique (hsP.hasSum.sub hsQ.hasSum)
    rw [h _ hx, sub_self] at this
    rw [this]
    rfl
  have hL : HasSum (fun j => sphereContinuousL2 (n + 1) (G j)) 0 := by
    have := (sphereContinuousL2 (n + 1)).hasSum hGs.hasSum
    rwa [hG0, map_zero] at this
  have hslice : ∀ j, sphereContinuousL2 (n + 1) (G j) =
      modeRadialU n μ j R • sphereRestrictL2 (n + 1) (D j) +
        modeRadialV n μ j R • sphereRestrictL2 (n + 1) (polynomialPosition (D j)) := fun j => by
    rw [← hardySlice_diracEigenMode μ ((mem_homogeneousMonogenicSubmodule _).1 (hD j)).1 R,
      hardySlice_of_continuous (hGc j), sphereDataL2]
  simp only [hslice] at hL
  set T : ℕ → CliffordSphereL2 (n + 1) := fun j =>
    modeRadialU n μ j R • sphereRestrictL2 (n + 1) (D j) +
      modeRadialV n μ j R • sphereRestrictL2 (n + 1) (polynomialPosition (D j)) with hT
  have hu := (sphericalMonogenicProjection (n + 1) k).hasSum hL
  have hv := (sphericalMonogenicPositionProjection (n + 1) k).hasSum hL
  rw [map_zero] at hu hv
  have hu2 : HasSum (fun j => sphericalMonogenicProjection (n + 1) k (T j))
      (sphericalMonogenicProjection (n + 1) k (T k)) := hasSum_single k fun j hj => by
    simp only [hT, sphericalMonogenicProjection_mode (hD j), hj, ite_false]
  have hv2 : HasSum (fun j => sphericalMonogenicPositionProjection (n + 1) k (T j))
      (sphericalMonogenicPositionProjection (n + 1) k (T k)) := hasSum_single k fun j hj => by
    simp only [hT, sphericalMonogenicPositionProjection_mode (hD j), hj, ite_false]
  have hu' := hu2.unique hu
  have hv' := hv2.unique hv
  simp only [hT] at hu' hv'
  simp only [sphericalMonogenicProjection_mode (hD k), ite_true] at hu'
  simp only [sphericalMonogenicPositionProjection_mode (hD k), ite_true] at hv'
  have hne := modeRadial_sq_add_sq_ne_zero (n := n) μ k (R := R) (by norm_num)
  have hDk : sphereRestrictL2 (n + 1) (D k) = 0 := by
    by_cases hu0 : modeRadialU n μ k R = 0
    · have hv0 : modeRadialV n μ k R ≠ 0 := fun hv0 => hne (by rw [hu0, hv0]; ring)
      have h1 := (smul_eq_zero.1 hv').resolve_left hv0
      rw [← spherePositionL2_sphereRestrictL2] at h1
      exact (spherePositionL2 (n + 1)).map_eq_zero_iff.1 h1
    · exact (smul_eq_zero.1 hu').resolve_left hu0
  exact sub_eq_zero.1 (eq_zero_of_sphereRestrictL2_eq_zero (hD k) hDk)

/-! ## The converse: a normally convergent series of modes is an eigenfunction -/

/-- The partial sums of the modes are eigenfunctions on all of `ℝ^m`. -/
theorem smoothDirac_sum_diracEigenMode (μ : ℝ) {P : ℕ → CliffordPolynomial (n + 1)}
    (hP : ∀ k, P k ∈ homogeneousMonogenicSubmodule (n + 1) k) (N : ℕ)
    (x : EuclideanPoint (n + 1)) :
    smoothDirac (fun y => ∑ k ∈ Finset.range N, diracEigenMode μ k (P k) y) x =
      μ • ∑ k ∈ Finset.range N, diracEigenMode μ k (P k) x := by
  rw [smoothDirac_finset_sum_apply _ isOpen_univ
    (fun k _ => ((contDiff_diracEigenMode μ k (P k)).of_le (by norm_cast)).contDiffOn)
    (mem_univ x), Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => smoothDirac_diracEigenMode μ (hP k) x

theorem contDiff_sum_diracEigenMode (μ : ℝ) (P : ℕ → CliffordPolynomial (n + 1)) (N : ℕ) :
    ContDiff ℝ ∞
      (cliffordCoordinates fun y => ∑ k ∈ Finset.range N, diracEigenMode μ k (P k) y) := by
  rw [cliffordCoordinates_finset_sum]
  have := ContDiff.sum (s := Finset.range N) fun k _ => contDiff_diracEigenMode μ k (P k)
  convert this using 1
  funext x
  simp [Finset.sum_apply]

/-- **A normally convergent series of modes is a smooth eigenfunction** [BDSVA, §4, p. 4]: for
`P_k ∈ M_k` with `∑_k [α_k − x β_k] P_k` normally convergent in the open unit ball, the sum `g`
is smooth there with `∂ₓ g = λ g`.  The lifts `e^{−λx₀} S_N(x)` of the partial sums are null
solutions of `∂₀ + ∂ₓ` converging locally uniformly on `]−1, 1[ × B`, and so is their limit
(`tendstoLocallyUniformlyOn_ckPointDirac`). -/
theorem diracEigen_of_normalOnUnitBall {μ : ℝ} {P : ℕ → CliffordPolynomial (n + 1)}
    (hP : ∀ k, P k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hN : NormalOnUnitBall fun k => diracEigenMode μ k (P k)) :
    ContDiffOn ℝ ∞ (fun x => 𝔈 ((𝔈).symm (∑' k, 𝔈 (diracEigenMode μ k (P k) x))))
        {x | euclideanNormSq x < 1} ∧
      EqOn (smoothDirac fun x => (𝔈).symm (∑' k, 𝔈 (diracEigenMode μ k (P k) x)))
        (fun x => μ • (𝔈).symm (∑' k, 𝔈 (diracEigenMode μ k (P k) x)))
        {x | euclideanNormSq x < 1} := by
  set B : Set (EuclideanPoint (n + 1)) := {x | euclideanNormSq x < 1} with hBdef
  have hB : IsOpen B := isOpen_lt (contDiff_euclideanNormSq (k := 0)).continuous continuous_const
  set g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
    fun x => (𝔈).symm (∑' k, 𝔈 (diracEigenMode μ k (P k) x)) with hg
  set S : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
    fun N y => ∑ k ∈ Finset.range N, diracEigenMode μ k (P k) y with hS
  set U := diracEigenLiftDomain 0 B
  have hU : IsOpen U := isOpen_diracEigenLiftDomain hB 0
  set L := diracEigenLift μ g
  have hexp : ContDiff ℝ ∞ (fun y : EuclideanPoint (n + 1 + 1) => Real.exp (-(μ * y 0))) := by
    fun_prop
  have hF' : ∀ N, ContDiffOn ℝ ∞ (fun y => 𝔈 (diracEigenLift μ (S N) y)) U ∧
      EqOn (ckPointDirac^[1] (diracEigenLift μ (S N))) 0 U := fun N => by
    have hSc := contDiff_sum_diracEigenMode μ P N
    refine ⟨?_, fun y _ => ?_⟩
    · have h1 : ContDiff ℝ ∞ (fun y : EuclideanPoint (n + 1 + 1) => 𝔈 (S N (Fin.tail y))) :=
        hSc.comp contDiff_fin_tail
      have := (hexp.smul h1).contDiffOn (s := U)
      simp only [diracEigenLift, map_smul]
      exact this
    · rw [Function.iterate_one, ckPointDirac_diracEigenLift μ
        ((hSc.differentiable (by simp)) _), smoothDirac_sum_diracEigenMode μ hP, sub_self,
        smul_zero]
      rfl
  have hF : ∀ᶠ N in atTop, ContDiffOn ℝ ∞ (fun y => 𝔈 (diracEigenLift μ (S N) y)) U ∧
      EqOn (ckPointDirac^[1] (diracEigenLift μ (S N))) 0 U := Eventually.of_forall hF'
  have hlim : TendstoLocallyUniformlyOn (fun N y => 𝔈 (diracEigenLift μ (S N) y))
      (fun y => 𝔈 (L y)) atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
    intro K hKU hK
    rcases K.eq_empty_or_nonempty with hK0 | hK0
    · rw [hK0]; exact tendstoUniformlyOn_empty
    obtain ⟨y₀, hy₀, hmax⟩ := hK.exists_isMaxOn hK0
      ((continuous_euclideanNorm (n := n + 1)).comp (contDiff_fin_tail.continuous)).continuousOn
    set r := euclideanNorm (Fin.tail y₀)
    have hr : r < 1 := by
      have h : euclideanNormSq (Fin.tail y₀) < 1 := (hKU hy₀).2
      exact (Real.sqrt_lt' one_pos).2 (by simpa using h)
    obtain ⟨M, hMs, hM⟩ := hN r hr
    have hT := tendstoUniformlyOn_tsum_nat hMs (s := euclideanClosedBall (0 : EuclideanPoint
      (n + 1)) r) (f := fun k x => 𝔈 (diracEigenMode μ k (P k) x))
      fun k x hx => hM k x (by simpa [euclideanClosedBall] using hx)
    rw [Metric.tendstoUniformlyOn_iff] at hT ⊢
    intro ε hε
    filter_upwards [hT (ε / Real.exp |μ|) (by positivity)] with N hN y hy
    have hyB : Fin.tail y ∈ euclideanClosedBall (0 : EuclideanPoint (n + 1)) r := by
      simpa [euclideanClosedBall] using hmax hy
    have h1 := hN (Fin.tail y) hyB
    have hy0 : |y 0| < 0 + 1 := (hKU hy).1
    have he : Real.exp (-(μ * y 0)) ≤ Real.exp |μ| := Real.exp_le_exp.2 (by
      have := abs_mul μ (y 0)
      have := neg_abs_le (μ * y 0)
      have := abs_nonneg μ
      nlinarith [abs_nonneg (y 0)])
    simp only [L, diracEigenLift, map_smul, hg, LinearEquiv.apply_symm_apply, hS, map_sum]
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(μ * y 0)) * dist _ _ ≤ Real.exp |μ| * dist _ _ :=
          mul_le_mul_of_nonneg_right he dist_nonneg
      _ < Real.exp |μ| * (ε / Real.exp |μ|) := mul_lt_mul_of_pos_left h1 (Real.exp_pos _)
      _ = ε := by field_simp
  obtain ⟨hLs, hDlim⟩ := tendstoLocallyUniformlyOn_ckPointDirac (n := n + 1) (by omega) hU hF hlim
  have hL0 : ∀ y ∈ U, ckPointDirac L y = 0 := fun y hy => by
    have h1 := hDlim.tendsto_at hy
    have h2 : ∀ N, 𝔈 (ckPointDirac (diracEigenLift μ (S N)) y) = 0 := fun N => by
      have h3 := (hF' N).2 hy
      rw [Function.iterate_one] at h3
      rw [h3]
      exact map_zero _
    simp only [h2] at h1
    exact (𝔈).map_eq_zero_iff.1 (tendsto_nhds_unique h1 tendsto_const_nhds)
  have hc : ContDiff ℝ ∞ (fun x : EuclideanPoint (n + 1) =>
      (Fin.cons 0 x : EuclideanPoint (n + 1 + 1))) := by
    refine contDiff_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : EuclideanPoint (n + 1) => (0 : ℝ))
    · simpa using contDiff_apply ℝ (fun _ : Fin (n + 1) => ℝ) j
  have hmem : ∀ x ∈ B, (Fin.cons 0 x : EuclideanPoint (n + 1 + 1)) ∈ U := fun x hx =>
    ⟨by simp, by simpa [Fin.tail] using hx⟩
  have hgs : ContDiffOn ℝ ∞ (fun x => 𝔈 (g x)) B :=
    (hLs.comp hc.contDiffOn hmem).congr fun x _ => by simp [L, diracEigenLift]
  refine ⟨hgs, fun x hx => ?_⟩
  have hd : DifferentiableAt ℝ (fun x => 𝔈 (g x)) (Fin.tail (Fin.cons 0 x : EuclideanPoint
      (n + 1 + 1))) := by
    simp only [Fin.tail_cons]
    exact (hgs.differentiableOn (by simp)).differentiableAt (hB.mem_nhds hx)
  have h := hL0 _ (hmem x hx)
  rw [ckPointDirac_diracEigenLift μ hd] at h
  simp only [Fin.cons_zero, mul_zero, neg_zero, Real.exp_zero, one_smul, Fin.tail_cons] at h
  exact sub_eq_zero.1 h

/-! ## The paper's Bessel form -/

/-- The rescaling `(λr)^{1−m/2} (λr/2)^{ν_k} = 2^{1−m/2} (λ/2)^k r^k`. -/
theorem rpow_mul_rpow_besselOrder {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) (k : ℕ) :
    (μ * r) ^ ((1 - (n : ℝ)) / 2) * ((μ * r) / 2) ^ besselOrder n k =
      (2 : ℝ) ^ ((1 - (n : ℝ)) / 2) * (μ / 2) ^ k * r ^ k := by
  have hz : 0 < μ * r := mul_pos hμ hr
  rw [besselOrder, Real.rpow_add (by positivity), Real.rpow_natCast, Real.div_rpow hz.le
    (by norm_num), show ((n : ℝ) - 1) / 2 = -((1 - (n : ℝ)) / 2) by ring,
    Real.rpow_neg hz.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_pow, mul_pow, div_pow]
  field_simp

/-- **The paper's radial factors** [BDSVA, §4, p. 4]: for `λ, r > 0`,
`(λr)^{1−m/2} J_{ν_k}(λr) = 2^{1−m/2} (λ/2)^k u_k(r)` and
`(λr)^{1−m/2} J_{ν_k+1}(λr) = −2^{1−m/2} (λ/2)^k v_k(r)`, `1 − m/2 = (1 − n)/2`. -/
theorem rpow_mul_besselJ_eq_modeRadial {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) (k : ℕ) :
    (μ * r) ^ ((1 - (n : ℝ)) / 2) * besselJ (besselOrder n k) (μ * r) =
        (2 : ℝ) ^ ((1 - (n : ℝ)) / 2) * (μ / 2) ^ k * modeRadialU n μ k r ∧
      (μ * r) ^ ((1 - (n : ℝ)) / 2) * besselJ (besselOrder n k + 1) (μ * r) =
        -((2 : ℝ) ^ ((1 - (n : ℝ)) / 2) * (μ / 2) ^ k * modeRadialV n μ k r) := by
  have hz : 0 < μ * r := mul_pos hμ hr
  have h := rpow_mul_rpow_besselOrder (n := n) hμ hr k
  constructor
  · rw [besselJ_eq_rpow_mul_normalizedBessel _ hz, ← mul_assoc, h, modeRadialU, eigenRadialA,
      mul_pow]
    ring
  · rw [besselJ_eq_rpow_mul_normalizedBessel _ hz, Real.rpow_add (by positivity), Real.rpow_one,
      ← mul_assoc, ← mul_assoc, h, modeRadialV, eigenRadialB, mul_pow]
    ring

/-- **The paper's form of the modes** [BDSVA, §4, p. 4], for `λ, r > 0`:
`(λr)^{1−m/2} [J_{ν_k}(λr) − ω J_{ν_k+1}(λr)] P(ω)` is the mode of `2^{1−m/2} (λ/2)^k P` at
`rω`; for `λ ≠ 0` this rescaling of `P_k` is invertible, so the paper's expansion and
`exists_diracEigenMode_expansion` have the same terms. -/
theorem rpow_smul_besselJ_eq_diracEigenMode {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) {k : ℕ}
    {P : CliffordPolynomial (n + 1)} (hP : P ∈ homogeneousCliffordSubmodule (n + 1) k)
    (u : unitSphere (n + 1)) :
    (μ * r) ^ ((1 - (n : ℝ)) / 2) • (besselJ (besselOrder n k) (μ * r) •
        sphereRestrict (n + 1) P u - besselJ (besselOrder n k + 1) (μ * r) •
          (ι₁ (𝔢 u) * sphereRestrict (n + 1) P u)) =
      diracEigenMode μ k (((2 : ℝ) ^ ((1 - (n : ℝ)) / 2) * (μ / 2) ^ k) • P) (r • 𝔢 u) := by
  obtain ⟨h1, h2⟩ := rpow_mul_besselJ_eq_modeRadial (n := n) hμ hr k
  have hxP : sphereRestrict (n + 1) (polynomialPosition P) u =
      ι₁ (𝔢 u) * sphereRestrict (n + 1) P u := by
    rw [sphereRestrict_apply, sphereRestrict_apply, cliffordPolynomialRealize_polynomialPosition]
    rfl
  rw [diracEigenMode_smul_apply μ (Submodule.smul_of_tower_mem _
      ((2 : ℝ) ^ ((1 - (n : ℝ)) / 2) * (μ / 2) ^ k) hP), polynomialPosition, map_smul,
    map_smul, map_smul, ← polynomialPosition, Pi.smul_apply, Pi.smul_apply, hxP, smul_sub,
    smul_smul, smul_smul, h1, h2, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 1 <;> ring_nf

/-! ## Sums of modes in the Hardy module -/

/-- The sum `∑_k [α_k(|x|²) − x β_k(|x|²)] P_k(x)`, in coordinates. -/
def diracEigenModeSum (μ : ℝ) (P : ℕ → CliffordPolynomial (n + 1)) (x : EuclideanPoint (n + 1)) :
    EuclideanCliffordAlgebra (n + 1) :=
  (𝔈).symm (∑' k, 𝔈 (diracEigenMode μ k (P k) x))

/-- **The traces of a normally convergent sum of modes** are the `L²` sums of the traces of the
modes: on `|x| = R` the series converges uniformly. -/
theorem hasSum_hardySlice_diracEigenModeSum {μ : ℝ} {P : ℕ → CliffordPolynomial (n + 1)}
    (hN : NormalOnUnitBall fun k => diracEigenMode μ k (P k)) {R : ℝ} (hR0 : 0 ≤ R)
    (hR1 : R < 1) :
    HasSum (fun k => hardySlice (diracEigenMode μ k (P k)) R)
      (hardySlice (diracEigenModeSum μ P) R) := by
  obtain ⟨M, hMs, hM⟩ := hN R hR1
  have hnorm : ∀ w : unitSphere (n + 1), euclideanNorm (R • 𝔢 w) ≤ R := fun w => by
    rw [euclideanNorm_smul_euclideanSpaceEquiv hR0]
  have hM0 : ∀ k, 0 ≤ M k := fun k =>
    (norm_nonneg _).trans (hM k _ (hnorm ⟨EuclideanSpace.single 0 1, by simp⟩))
  have hGc : ∀ k, Continuous fun w : unitSphere (n + 1) =>
      cliffordCoordinates (diracEigenMode μ k (P k)) (R • 𝔢 w) :=
    fun k => (contDiff_diracEigenMode μ k (P k)).continuous.comp
      (((𝔢).continuous.comp continuous_subtype_val).const_smul R)
  set G : ℕ → C(unitSphere (n + 1), EuclideanCliffordCoordinates (n + 1)) := fun k => ⟨_, hGc k⟩
  have hGb : ∀ k, ‖G k‖ ≤ M k := fun k =>
    (ContinuousMap.norm_le _ (hM0 k)).2 fun w => hM k _ (hnorm w)
  have hGs : Summable G := Summable.of_norm_bounded hMs hGb
  have hT : ∀ w, (∑' k, G k) w = cliffordCoordinates (diracEigenModeSum μ P) (R • 𝔢 w) :=
    fun w => by
      rw [(ContinuousMap.hasSum_apply hGs.hasSum w).tsum_eq.symm, cliffordCoordinates_apply,
        diracEigenModeSum, LinearEquiv.apply_symm_apply]
      rfl
  have hTc : Continuous fun w : unitSphere (n + 1) =>
      cliffordCoordinates (diracEigenModeSum μ P) (R • 𝔢 w) :=
    (∑' k, G k).continuous.congr hT
  have h1 := (sphereContinuousL2 (n + 1)).hasSum hGs.hasSum
  rw [hardySlice_of_continuous hTc, sphereDataL2]
  have e : (⟨_, hTc⟩ : C(unitSphere (n + 1), EuclideanCliffordCoordinates (n + 1))) =
      ∑' k, G k := ContinuousMap.ext fun w => (hT w).symm
  rw [e]
  refine h1.congr_fun fun k => ?_
  rw [hardySlice_of_continuous (hGc k), sphereDataL2]

/-- `P(k)` and `Q(k)` of the traces of a sum of modes. -/
theorem projection_hardySlice_diracEigenModeSum {μ : ℝ} {P : ℕ → CliffordPolynomial (n + 1)}
    (hP : ∀ k, P k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hN : NormalOnUnitBall fun k => diracEigenMode μ k (P k)) {R : ℝ} (hR0 : 0 ≤ R)
    (hR1 : R < 1) (k : ℕ) :
    sphericalMonogenicProjection (n + 1) k (hardySlice (diracEigenModeSum μ P) R) =
        modeRadialU n μ k R • sphereRestrictL2 (n + 1) (P k) ∧
      sphericalMonogenicPositionProjection (n + 1) k (hardySlice (diracEigenModeSum μ P) R) =
        modeRadialV n μ k R • sphereRestrictL2 (n + 1) (polynomialPosition (P k)) := by
  have h := hasSum_hardySlice_diracEigenModeSum hN hR0 hR1
  have hslice : ∀ j, hardySlice (diracEigenMode μ j (P j)) R =
      modeRadialU n μ j R • sphereRestrictL2 (n + 1) (P j) +
        modeRadialV n μ j R • sphereRestrictL2 (n + 1) (polynomialPosition (P j)) := fun j =>
    hardySlice_diracEigenMode μ ((mem_homogeneousMonogenicSubmodule _).1 (hP j)).1 R
  simp only [hslice] at h
  set T : ℕ → CliffordSphereL2 (n + 1) := fun j =>
    modeRadialU n μ j R • sphereRestrictL2 (n + 1) (P j) +
      modeRadialV n μ j R • sphereRestrictL2 (n + 1) (polynomialPosition (P j)) with hT
  have hu := (sphericalMonogenicProjection (n + 1) k).hasSum h
  have hv := (sphericalMonogenicPositionProjection (n + 1) k).hasSum h
  have hu2 : HasSum (fun j => sphericalMonogenicProjection (n + 1) k (T j))
      (sphericalMonogenicProjection (n + 1) k (T k)) := hasSum_single k fun j hj => by
    simp only [hT, sphericalMonogenicProjection_mode (hP j), hj, ite_false]
  have hv2 : HasSum (fun j => sphericalMonogenicPositionProjection (n + 1) k (T j))
      (sphericalMonogenicPositionProjection (n + 1) k (T k)) := hasSum_single k fun j hj => by
    simp only [hT, sphericalMonogenicPositionProjection_mode (hP j), hj, ite_false]
  have hu' := hu.unique hu2
  have hv' := hv.unique hv2
  simp only [hT, sphericalMonogenicProjection_mode (hP k),
    sphericalMonogenicPositionProjection_mode (hP k), ite_true] at hu' hv'
  exact ⟨hu', hv'⟩

/-- `‖(x P)|_S‖ = ‖P|_S‖`: `Ω` is an isometry. -/
theorem norm_sphereRestrictL2_polynomialPosition {N : ℕ} (P : CliffordPolynomial N) :
    ‖sphereRestrictL2 N (polynomialPosition P)‖ = ‖sphereRestrictL2 N P‖ := by
  rw [← spherePositionL2_sphereRestrictL2, LinearIsometryEquiv.norm_map]

/-- **The energy of a sum of modes on `|x| = R`**:
`‖g_R‖² = ∑_k (u_k(R)² + v_k(R)²) ‖P_k‖²_{L²(S)}`. -/
theorem hasSum_norm_sq_hardySlice_diracEigenModeSum {μ : ℝ} {P : ℕ → CliffordPolynomial (n + 1)}
    (hP : ∀ k, P k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hN : NormalOnUnitBall fun k => diracEigenMode μ k (P k)) {R : ℝ} (hR0 : 0 ≤ R)
    (hR1 : R < 1) :
    HasSum (fun k => (modeRadialU n μ k R ^ 2 + modeRadialV n μ k R ^ 2) *
      ‖sphereRestrictL2 (n + 1) (P k)‖ ^ 2) (‖hardySlice (diracEigenModeSum μ P) R‖ ^ 2) := by
  refine (hasSum_norm_sq_sphericalMonogenicProjection_add _).congr_fun fun k => ?_
  obtain ⟨h1, h2⟩ := projection_hardySlice_diracEigenModeSum hP hN hR0 hR1 k
  rw [h1, h2, norm_smul, norm_smul, norm_sphereRestrictL2_polynomialPosition, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- **A sum of modes with bounded energy lies in `H²_λ`**: if the series converges normally and
`∑_k (u_k(R)² + v_k(R)²) ‖P_k‖² ≤ C` for `0 ≤ R < 1`, the sum is in `H²_λ(B_m(1))`. -/
theorem isDiracEigenHardy_diracEigenModeSum {μ : ℝ} {P : ℕ → CliffordPolynomial (n + 1)}
    (hP : ∀ k, P k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hN : NormalOnUnitBall fun k => diracEigenMode μ k (P k)) {C : ℝ}
    (hC : ∀ R ∈ Ico (0 : ℝ) 1, ∀ s : Finset ℕ, ∑ k ∈ s, (modeRadialU n μ k R ^ 2 +
      modeRadialV n μ k R ^ 2) * ‖sphereRestrictL2 (n + 1) (P k)‖ ^ 2 ≤ C) :
    IsDiracEigenHardy μ (diracEigenModeSum μ P) := by
  obtain ⟨hs, hD⟩ := diracEigen_of_normalOnUnitBall hP hN
  refine isDiracEigenHardy_of_bound (C := √C) (hs.of_le (by norm_cast)) hD fun R hR => ?_
  have h := hasSum_norm_sq_hardySlice_diracEigenModeSum hP hN hR.1 hR.2
  have hle : ‖hardySlice (diracEigenModeSum μ P) R‖ ^ 2 ≤ C :=
    hasSum_le_of_sum_le h (hC R hR)
  calc ‖hardySlice (diracEigenModeSum μ P) R‖ = √(‖hardySlice (diracEigenModeSum μ P) R‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √C := Real.sqrt_le_sqrt hle

end CliffordAnalysis

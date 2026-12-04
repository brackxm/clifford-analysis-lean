/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.PlaneCliffordFourierSeminorm
public import CliffordAnalysis.Transform.CylindricalFourierKernel
public import ClassicalAnalysis.Fourier.GaborFilters
public import CliffordAnalysis.Euclidean.SignatureSplit
public import ClassicalAnalysis.HalfSpace.PotentialDimThree

/-!
# The two-dimensional Clifford–Gabor filters: relations and joint localization

For the Clifford–Gabor filters `h^±(x) = g(x) exp(±(x ∧ y*))` of [BDeSS06, §7] (`cliffordGaborFilter`), as
[BDeSS06e, §5.3] develops them:

* `inner_planeE_planeE`, `inner_idemPlus_idemMinus`, `norm_idemPlus_add_idemMinus_sq` — left multiplication by
  `P^±` is a pair of orthogonal projections of `ℂ₂`: `|P^+a + P^−b|² = |P^+a|² + |P^−b|²`;
* `cliffordGaborFilter_eq_idem` — (20), `h^+ = g P^+ exp(e₁₂ t) + g P^− exp(e₁₂ t)`, `t = x₁y₂* − x₂y₁*`;
  `cliffordGaborFilter_plus_eq_planeGabor`, `cliffordGaborFilter_minus_eq_planeGabor` — (21),
  `h^+(x) = P^+ h(−e₁₂x) + P^− h(e₁₂x)` and `h^−(x) = P^+ h(e₁₂x) + P^− h(−e₁₂x)`, `h` the classical
  two-dimensional Gabor filter and `e₁₂x = (−x₂, x₁)` (`quarterTurn`);
* `cliffordGaborFilter_eq_prod` — `h^±` through one-dimensional Gabor filters;
* `eblingScheuermannGabor_eq` — the Gabor filter of Ebling and Scheuermann with a symmetric Gaussian is
  `h^±(∓e₁₂x)`;
* `cliffordGaborFilter_mul_dagger`, `norm_cliffordGaborFilter_sq` — `[h^± (h^±)†]₀ = g²`;
* `integral_sq_mul_norm_planeCliffordFourier_sq` — `∫ y₁² |𝓕_{𝓗^±}[f](y)|² = ∫ y₂² |𝓕[f](y)|²` and the
  same with the coordinates exchanged, so `spreadSq_planeCliffordFourier_mul_ge` — **Daugman's relation for
  `ℂ₂`-valued signals with the Clifford–Fourier transform**, `Δx₁² Δx₂² Δy₁² Δy₂² ≥ 1/16`;
* `spreadSq_cliffordGaborFilter` — the spreads of `𝒢^±`: `Δxⱼ² = σ²/2`, `Δyⱼ² = 1/(2σ²)` about the mean
  `yⱼ*` and `1/(2σ²) + yⱼ*²` about `0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real SchwartzMap
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ₂" => CliffordCoordVec 2

/-! ### The Clifford algebras `ℝ_{p,q}` and the pseudoscalars of Ebling and Scheuermann -/

/-- **The multiplication rules of `ℝ_{p,q}`**: `eⱼ² = 1` for `j ≤ p`, `e_{p+j}² = −1`, `eⱼeₖ + eₖeⱼ = 0` for
`j ≠ k`. -/
theorem sigClifford_rules (p q : ℕ) :
    (∀ a : Fin p, CliffordAlgebra.ι (sigQuadraticForm p q) (sigVec p q (Fin.castAdd q a)) *
        CliffordAlgebra.ι (sigQuadraticForm p q) (sigVec p q (Fin.castAdd q a)) = 1) ∧
      (∀ b : Fin q, CliffordAlgebra.ι (sigQuadraticForm p q) (sigVec p q (Fin.natAdd p b)) *
        CliffordAlgebra.ι (sigQuadraticForm p q) (sigVec p q (Fin.natAdd p b)) = -1) ∧
      ∀ i j : Fin (p + q), i ≠ j →
        CliffordAlgebra.ι (sigQuadraticForm p q) (sigVec p q i) *
            CliffordAlgebra.ι (sigQuadraticForm p q) (sigVec p q j) +
          CliffordAlgebra.ι (sigQuadraticForm p q) (sigVec p q j) *
            CliffordAlgebra.ι (sigQuadraticForm p q) (sigVec p q i) = 0 := by
  refine ⟨fun a => ?_, fun b => ?_, fun i j hij => CliffordAlgebra.ι_mul_ι_add_swap_of_isOrtho (sigVec_isOrtho hij)⟩
  · rw [CliffordAlgebra.ι_sq_scalar, sigQuadraticForm_apply]
    have hne : ∀ x : Fin q, Fin.natAdd p x ≠ Fin.castAdd q a := fun x h =>
      absurd h (Fin.ne_of_gt (by simp [Fin.lt_def]; omega))
    simp [sigVec_fst, sigVec_snd, Pi.single_apply, Fin.castAdd_inj, hne]
  · rw [CliffordAlgebra.ι_sq_scalar, sigQuadraticForm_apply]
    have hne : ∀ x : Fin p, Fin.castAdd q x ≠ Fin.natAdd p b := fun x h =>
      absurd h (Fin.ne_of_lt (by simp [Fin.lt_def]; omega))
    simp [sigVec_fst, sigVec_snd, Pi.single_apply, Fin.natAdd_inj, hne]

/-- **The multiplication is associative but not commutative**: `(ab)c = a(bc)` in `ℝ_{0,m}`, and in `ℝ_{0,2}`
`e₂e₁ = −e₁e₂ ≠ e₁e₂`. -/
theorem clifford_assoc_not_comm :
    (∀ (m : ℕ) (a b c : EuclideanCliffordAlgebra m), a * b * c = a * (b * c)) ∧
      euclideanCliffordGenerator (1 : Fin 2) * euclideanCliffordGenerator 0 = -bivector12 ∧
      euclideanCliffordGenerator (0 : Fin 2) * euclideanCliffordGenerator 1 ≠
        euclideanCliffordGenerator (1 : Fin 2) * euclideanCliffordGenerator 0 := by
  refine ⟨fun m a b c => mul_assoc a b c, gen_one_mul_gen_zero_eq_neg_bivector12, ?_⟩
  rw [gen_one_mul_gen_zero_eq_neg_bivector12, ← bivector12]
  intro h
  have h2 : (2 : ℝ) • bivector12 = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel _
  have h0 : bivector12 = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have h1 := bivector12_mul_self
  rw [h0, zero_mul, zero_eq_neg] at h1
  exact one_ne_zero h1

/-- **The pseudoscalars `e₁₂` of `ℝ_{2,0}` and `e₁₂₃` of `ℝ_{3,0}`** of the Ebling–Scheuermann kernels square to
`−1`, as `e₁₂` of `ℝ_{0,2}`; `e₁₂₃` is central in `ℝ_{3,0}`. -/
theorem eblingScheuermann_pseudoscalars :
    sigPseudoscalar 2 0 * sigPseudoscalar 2 0 = -1 ∧ sigPseudoscalar 3 0 * sigPseudoscalar 3 0 = -1 ∧
      bivector12 * bivector12 = -1 ∧
      sigPseudoscalar 3 0 ∈ Subalgebra.center ℝ (SigCliffordAlgebra 3 0) := by
  refine ⟨?_, ?_, bivector12_mul_self, ?_⟩
  · rw [sigPseudoscalar_mul_self]; norm_num
  · rw [sigPseudoscalar_mul_self]; norm_num
  · rw [← sigMonomial_univ_eq_sigPseudoscalar]
    exact sigMonomial_univ_mem_center (by decide)

/-! ### `P^±` as orthogonal projections -/

theorem planeExp_pi_div_two : planeExp (π / 2) = bivector12 := by
  simp [planeExp, Real.cos_pi_div_two, Real.sin_pi_div_two]

theorem norm_planeE (v : ℂ₂) : ‖planeE v‖ = ‖v‖ := by
  have h := norm_cliffordMulC_planeExp (π / 2) v
  rwa [planeExp_pi_div_two] at h

/-- `e₁₂ ·` as a linear isometry of `ℂ₂`. -/
def planeELI : ℂ₂ →ₗᵢ[ℂ] ℂ₂ := { planeE.toLinearMap with norm_map' := norm_planeE }

/-- `⟪e₁₂v, e₁₂w⟫ = ⟪v, w⟫`. -/
theorem inner_planeE_planeE (v w : ℂ₂) : inner ℂ (planeE v) (planeE w) = inner ℂ v w :=
  planeELI.inner_map_map v w

/-- `⟪e₁₂v, w⟫ = −⟪v, e₁₂w⟫`. -/
theorem inner_planeE_left (v w : ℂ₂) : inner ℂ (planeE v) w = -inner ℂ v (planeE w) := by
  have h := inner_planeE_planeE v (planeE w)
  rw [planeE_planeE, inner_neg_right] at h
  rw [← h, neg_neg]

/-- **`P^+` and `P^−` project onto orthogonal subspaces**: `⟪P^+a, P^−b⟫ = 0`. -/
theorem inner_idemPlus_idemMinus (a b : ℂ₂) :
    inner ℂ (cliffordCoordMul idemPlus a) (cliffordCoordMul idemMinus b) = 0 := by
  rw [cliffordCoordMul_idemPlus, cliffordCoordMul_idemMinus, inner_smul_left, inner_smul_right,
    inner_add_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_right,
    inner_smul_left, inner_planeE_planeE, inner_planeE_left]
  simp only [Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `|P^+a + P^−b|² = |P^+a|² + |P^−b|²`. -/
theorem norm_idemPlus_add_idemMinus_sq (a b : ℂ₂) :
    ‖cliffordCoordMul idemPlus a + cliffordCoordMul idemMinus b‖ ^ 2 =
      ‖cliffordCoordMul idemPlus a‖ ^ 2 + ‖cliffordCoordMul idemMinus b‖ ^ 2 := by
  rw [sq, sq, sq, ← @inner_self_eq_norm_mul_norm ℂ, ← @inner_self_eq_norm_mul_norm ℂ,
    ← @inner_self_eq_norm_mul_norm ℂ]
  rw [inner_add_left, inner_add_right, inner_add_right, inner_idemPlus_idemMinus,
    ← inner_conj_symm (cliffordCoordMul idemMinus b), inner_idemPlus_idemMinus]
  simp

/-- `|P^+a|² + |P^−a|² = |a|²`. -/
theorem norm_idemPlus_sq_add_norm_idemMinus_sq (a : ℂ₂) :
    ‖cliffordCoordMul idemPlus a‖ ^ 2 + ‖cliffordCoordMul idemMinus a‖ ^ 2 = ‖a‖ ^ 2 := by
  rw [← norm_idemPlus_add_idemMinus_sq, idemPlus_add_idemMinus]

/-! ### The impulse responses -/

/-- **(17)**: `h^±(x) = g(x) exp(±(x ∧ y*)) = g(x) cos(x₁y₂* − x₂y₁*) ± e₁₂ g(x) sin(x₁y₂* − x₂y₁*)`, a
parabivector. -/
theorem cliffordGaborFilter_eq_cos_sin {s : ℝ} (hs : s = 1 ∨ s = -1) (y₀ : E2) (τ : ℝ) (z : E2) :
    cliffordGaborFilter s y₀ τ z =
      ((gaussDensityPlane τ z * Real.cos (z 0 * y₀ 1 - z 1 * y₀ 0) : ℝ) : ℂ) • cliffordC 2 1 +
        ((s * gaussDensityPlane τ z * Real.sin (z 0 * y₀ 1 - z 1 * y₀ 0) : ℝ) : ℂ) • cliffordC 2 bivector12 := by
  rw [cliffordGaborFilter, planeExp, wedge12_apply, map_add, map_smul, map_smul, smul_add]
  rcases hs with rfl | rfl
  · simp only [one_mul, ← Complex.coe_smul, smul_smul]; push_cast; ring_nf
  · simp only [neg_mul, one_mul, Real.cos_neg, Real.sin_neg, ← Complex.coe_smul, smul_smul]
    push_cast; ring_nf

/-- **The Clifford–Gabor filters are bandpass filters**: `|H^±(y)| ≤ |H^±(y*)| = 1/(2π)`, the transfer function
a Gaussian shifted to `y*`. -/
theorem norm_planeCliffordFourier_cliffordGaborFilter_le {σ : ℝ} (hσ : σ ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (y₀ y : E2) :
    ‖planeCliffordFourier s (cliffordGaborFilter s y₀ σ) y‖ ≤
      ‖planeCliffordFourier s (cliffordGaborFilter s y₀ σ) y₀‖ ∧
      ‖planeCliffordFourier s (cliffordGaborFilter s y₀ σ) y₀‖ = (2 * π)⁻¹ := by
  rw [planeCliffordFourier_cliffordGaborFilter hσ hs, planeCliffordFourier_cliffordGaborFilter hσ hs,
    norm_smul, norm_smul, norm_cliffordC_one, sub_self, norm_zero]
  simp only [Complex.norm_real, Real.norm_eq_abs, mul_one]
  refine ⟨?_, ?_⟩
  · rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    gcongr
    exact norm_nonneg _
  · rw [abs_of_pos (by positivity)]; simp

/-- **(20)**: `h^+(x) = g(x) P^+ exp(e₁₂ t) + g(x) P^− exp(e₁₂ t)`, `t = x₁y₂* − x₂y₁*`. -/
theorem cliffordGaborFilter_eq_idem (s : ℝ) (y₀ : E2) (σ : ℝ) (x : E2) :
    cliffordGaborFilter s y₀ σ x =
      cliffordCoordMul idemPlus (cliffordGaborFilter s y₀ σ x) +
        cliffordCoordMul idemMinus (cliffordGaborFilter s y₀ σ x) :=
  (idemPlus_add_idemMinus _).symm

/-- The series step of (21): `P^+ exp(e₁₂ t) = P^+ exp(−it)`, `P^− exp(e₁₂ t) = P^− exp(it)`. -/
theorem idem_planeExp (t : ℝ) :
    cliffordCoordMul idemPlus (cliffordC 2 (planeExp t)) = Complex.exp (-(Complex.I * t)) • idemPlus ∧
      cliffordCoordMul idemMinus (cliffordC 2 (planeExp t)) = Complex.exp (Complex.I * t) • idemMinus := by
  have h1 := idemPlus_planeExp t (cliffordC 2 1)
  have h2 := idemMinus_planeExp t (cliffordC 2 1)
  rw [cliffordMulC_cliffordC, mul_one, cliffordCoordMul_cliffordC_one_right] at h1 h2
  exact ⟨h1, h2⟩

theorem planeGabor_neg_quarterTurn (σ : ℝ) (y₀ x : E2) :
    planeGabor σ y₀ (-quarterTurn x) =
      ((gaussDensityPlane σ x : ℝ) : ℂ) * Complex.exp (-(Complex.I * (wedge12 x y₀ : ℝ))) := by
  have hn : ‖-quarterTurn x‖ = ‖x‖ := by
    rw [norm_neg, ← rotationPlane_pi_div_two, LinearIsometryEquiv.norm_map]
  rw [planeGabor, gaussDensityPlane, gaussDensityPlane, hn, inner_neg_right, ← wedge12_eq_inner,
    wedge12_swap]
  congr 2
  push_cast; ring_nf

theorem planeGabor_quarterTurn (σ : ℝ) (y₀ x : E2) :
    planeGabor σ y₀ (quarterTurn x) =
      ((gaussDensityPlane σ x : ℝ) : ℂ) * Complex.exp (Complex.I * (wedge12 x y₀ : ℝ)) := by
  have hn : ‖quarterTurn x‖ = ‖x‖ := by
    rw [← rotationPlane_pi_div_two, LinearIsometryEquiv.norm_map]
  rw [planeGabor, gaussDensityPlane, gaussDensityPlane, hn, ← wedge12_eq_inner, wedge12_swap]
  congr 2
  push_cast; ring_nf

/-- **(21)**: `h^+(x) = P^+ h(x₂, −x₁) + P^− h(−x₂, x₁) = P^+ h(−e₁₂x) + P^− h(e₁₂x)`, with
`h(x) = g(x) e^{i⟨y*, x⟩}` the classical two-dimensional Gabor filter and `e₁₂x = (−x₂, x₁)`. -/
theorem cliffordGaborFilter_plus_eq_planeGabor (σ : ℝ) (y₀ x : E2) :
    cliffordGaborFilter 1 y₀ σ x =
      cliffordCoordMul idemPlus (planeGabor σ y₀ (-quarterTurn x) • cliffordC 2 1) +
        cliffordCoordMul idemMinus (planeGabor σ y₀ (quarterTurn x) • cliffordC 2 1) := by
  rw [cliffordGaborFilter_eq_idem, cliffordGaborFilter, one_mul, cliffordCoordMul_smul_right,
    cliffordCoordMul_smul_right, (idem_planeExp _).1, (idem_planeExp _).2, cliffordCoordMul_smul_right,
    cliffordCoordMul_smul_right, cliffordCoordMul_cliffordC_one_right, cliffordCoordMul_cliffordC_one_right,
    planeGabor_neg_quarterTurn, planeGabor_quarterTurn, smul_smul, smul_smul]

/-- **(21) for `𝒢^−`**: `h^−(x) = P^+ h(e₁₂x) + P^− h(−e₁₂x)`. -/
theorem cliffordGaborFilter_minus_eq_planeGabor (σ : ℝ) (y₀ x : E2) :
    cliffordGaborFilter (-1) y₀ σ x =
      cliffordCoordMul idemPlus (planeGabor σ y₀ (quarterTurn x) • cliffordC 2 1) +
        cliffordCoordMul idemMinus (planeGabor σ y₀ (-quarterTurn x) • cliffordC 2 1) := by
  rw [cliffordGaborFilter_eq_idem, cliffordGaborFilter, cliffordCoordMul_smul_right,
    cliffordCoordMul_smul_right, (idem_planeExp _).1, (idem_planeExp _).2, cliffordCoordMul_smul_right,
    cliffordCoordMul_smul_right, cliffordCoordMul_cliffordC_one_right, cliffordCoordMul_cliffordC_one_right,
    planeGabor_neg_quarterTurn, planeGabor_quarterTurn, smul_smul, smul_smul]
  congr 2 <;> congr 2 <;> push_cast <;> ring

/-- **Remark 5.1**: `x ↦ e₁₂x` is the anticlockwise and `x ↦ −e₁₂x` the clockwise rotation over a right
angle. -/
theorem remark_quarterTurn (x : E2) :
    rotationPlane (π / 2) x = quarterTurn x ∧ rotationPlane (-(π / 2)) x = -quarterTurn x :=
  ⟨rotationPlane_pi_div_two x, rotationPlane_neg_pi_div_two x⟩

/-- **`h^±` through one-dimensional Gabor filters**, `h^w(t) = g(t) e^{iwt}`, `g(t) = e^{−t²/(2σ²)}/(√(2π)σ)`:
`h^+(x) = P^+ h^{−y₂*}(x₁) h^{y₁*}(x₂) + P^− h^{y₂*}(x₁) h^{−y₁*}(x₂)` and
`h^−(x) = P^+ h^{y₂*}(x₁) h^{−y₁*}(x₂) + P^− h^{−y₂*}(x₁) h^{y₁*}(x₂)`. -/
theorem cliffordGaborFilter_eq_prod {σ : ℝ} (hσ : 0 < σ) (y₀ x : E2) :
    cliffordGaborFilter 1 y₀ σ x =
        cliffordCoordMul idemPlus ((complexGaborAngular (1 / (√(2 * π) * σ)) σ (-y₀ 1) (x 0) *
          complexGaborAngular (1 / (√(2 * π) * σ)) σ (y₀ 0) (x 1)) • cliffordC 2 1) +
        cliffordCoordMul idemMinus ((complexGaborAngular (1 / (√(2 * π) * σ)) σ (y₀ 1) (x 0) *
          complexGaborAngular (1 / (√(2 * π) * σ)) σ (-y₀ 0) (x 1)) • cliffordC 2 1) ∧
      cliffordGaborFilter (-1) y₀ σ x =
        cliffordCoordMul idemPlus ((complexGaborAngular (1 / (√(2 * π) * σ)) σ (y₀ 1) (x 0) *
          complexGaborAngular (1 / (√(2 * π) * σ)) σ (-y₀ 0) (x 1)) • cliffordC 2 1) +
        cliffordCoordMul idemMinus ((complexGaborAngular (1 / (√(2 * π) * σ)) σ (-y₀ 1) (x 0) *
          complexGaborAngular (1 / (√(2 * π) * σ)) σ (y₀ 0) (x 1)) • cliffordC 2 1) := by
  have e1 : planeGabor σ y₀ (-quarterTurn x) = complexGaborAngular (1 / (√(2 * π) * σ)) σ (-y₀ 1) (x 0) *
      complexGaborAngular (1 / (√(2 * π) * σ)) σ (y₀ 0) (x 1) := by
    rw [planeGabor_eq_prod hσ]
    simp only [PiLp.neg_apply, quarterTurn_apply_zero, quarterTurn_apply_one, neg_neg]
    rw [mul_comm]
    congr 1
    · rw [complexGaborAngular, complexGaborAngular, neg_sq]; congr 3; ring_nf
  have e2 : planeGabor σ y₀ (quarterTurn x) = complexGaborAngular (1 / (√(2 * π) * σ)) σ (y₀ 1) (x 0) *
      complexGaborAngular (1 / (√(2 * π) * σ)) σ (-y₀ 0) (x 1) := by
    rw [planeGabor_eq_prod hσ]
    simp only [quarterTurn_apply_zero, quarterTurn_apply_one]
    rw [mul_comm]
    congr 1
    · rw [complexGaborAngular, complexGaborAngular, neg_sq]; congr 3; ring_nf
  rw [cliffordGaborFilter_plus_eq_planeGabor, cliffordGaborFilter_minus_eq_planeGabor, e1, e2]
  exact ⟨rfl, rfl⟩

/-- **The Gabor filters of Ebling and Scheuermann with a symmetric Gaussian**:
`h^e(x) = g(x) exp(e₁₂(y₁*x₁ + y₂*x₂)) = h^±(∓e₁₂x)`, the pseudoscalar of `ℝ_{2,0}` read as `e₁₂` of
`ℝ_{0,2}`. -/
theorem eblingScheuermannGabor_eq (σ : ℝ) (y₀ x : E2) :
    ((gaussDensityPlane σ x : ℝ) : ℂ) • cliffordC 2 (planeExp ⟪y₀, x⟫) = cliffordGaborFilter 1 y₀ σ (-quarterTurn x) ∧
      ((gaussDensityPlane σ x : ℝ) : ℂ) • cliffordC 2 (planeExp ⟪y₀, x⟫) =
        cliffordGaborFilter (-1) y₀ σ (quarterTurn x) := by
  have hn1 : ‖-quarterTurn x‖ = ‖x‖ := by
    rw [norm_neg, ← rotationPlane_pi_div_two, LinearIsometryEquiv.norm_map]
  have hn2 : ‖quarterTurn x‖ = ‖x‖ := by
    rw [← rotationPlane_pi_div_two, LinearIsometryEquiv.norm_map]
  have hin : ⟪y₀, x⟫ = y₀ 0 * x 0 + y₀ 1 * x 1 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
  have hw1 : wedge12 (-quarterTurn x) y₀ = ⟪y₀, x⟫ := by
    rw [wedge12_apply, hin]
    simp only [PiLp.neg_apply, quarterTurn_apply_zero, quarterTurn_apply_one]
    ring
  have hw2 : -1 * wedge12 (quarterTurn x) y₀ = ⟪y₀, x⟫ := by
    rw [wedge12_apply, hin]
    simp only [quarterTurn_apply_zero, quarterTurn_apply_one]
    ring
  constructor
  · rw [cliffordGaborFilter, gaussDensityPlane, gaussDensityPlane, hn1, one_mul, hw1]
  · rw [cliffordGaborFilter, gaussDensityPlane, gaussDensityPlane, hn2, hw2]

/-! ### The energy distribution -/

/-- `[λλ†]₀ = |λ|²` in `ℂ₂`. -/
theorem norm_sq_eq_mul_dagger (v : ℂ₂) : ((‖v‖ ^ 2 : ℝ) : ℂ) = cliffordCoordMul v (cliffordDagger 2 v) ∅ := by
  have h := (norm_sq_eq_cliffordDagger_mul_self_eq_sum (cliffordDagger 2 v)).1
  rwa [cliffordDagger_cliffordDagger, norm_cliffordDagger] at h

/-- `exp(±(x ∧ y*))† = exp(∓(x ∧ y*))`. -/
theorem cliffordDagger_cliffordC_planeExp (t : ℝ) :
    cliffordDagger 2 (cliffordC 2 (planeExp t)) = cliffordC 2 (planeExp (-t)) := by
  rw [cliffordDagger_cliffordC, cliffordConj_planeExp]

/-- **`|h^±(x)|² = [h^±(h^±)†]₀ = [g(x)²]₀ = e^{−|x|²/σ²}/(4π²σ⁴)`**. -/
theorem cliffordGaborFilter_mul_dagger {s : ℝ} (y₀ : E2) (σ : ℝ) (x : E2) :
    cliffordCoordMul (cliffordGaborFilter s y₀ σ x) (cliffordDagger 2 (cliffordGaborFilter s y₀ σ x)) =
      ((gaussDensityPlane σ x ^ 2 : ℝ) : ℂ) • cliffordC 2 1 := by
  rw [cliffordGaborFilter, cliffordDagger_smul, cliffordDagger_cliffordC_planeExp, cliffordCoordMul_smul_left,
    cliffordCoordMul_smul_right, cliffordCoordMul_cliffordC, ← planeExp_add, add_neg_cancel, planeExp_zero,
    smul_smul, Complex.conj_ofReal]
  push_cast; ring_nf

theorem norm_cliffordC_planeExp (t : ℝ) : ‖cliffordC 2 (planeExp t)‖ = 1 := by
  rw [← mul_one (planeExp t), ← cliffordMulC_cliffordC, norm_cliffordMulC_planeExp, norm_cliffordC_one]

theorem norm_cliffordGaborFilter_sq {s : ℝ} (y₀ : E2) (σ : ℝ) (x : E2) :
    ‖cliffordGaborFilter s y₀ σ x‖ ^ 2 = gaussDensityPlane σ x ^ 2 ∧
      gaussDensityPlane σ x ^ 2 = (4 * π ^ 2 * σ ^ 4)⁻¹ * Real.exp (-‖x‖ ^ 2 / σ ^ 2) := by
  constructor
  · rw [cliffordGaborFilter, norm_smul, norm_cliffordC_planeExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  · rw [gaussDensityPlane, mul_pow, ← Real.exp_nat_mul]
    congr 1
    · ring
    · congr 1; push_cast; field_simp

/-! ### Daugman's relation for `ℂ₂`-valued signals and the Clifford–Fourier transform -/

theorem sq_rotationPlane_apply {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (z : E2) :
    (rotationPlane (σ * (π / 2)) z 0) ^ 2 = z 1 ^ 2 ∧ (rotationPlane (σ * (π / 2)) z 1) ^ 2 = z 0 ^ 2 ∧
      (rotationPlane (-(σ * (π / 2))) z 0) ^ 2 = z 1 ^ 2 ∧
        (rotationPlane (-(σ * (π / 2))) z 1) ^ 2 = z 0 ^ 2 := by
  rw [(rotationPlane_sign_mul_pi_div_two hσ z).1, (rotationPlane_sign_mul_pi_div_two hσ z).2]
  have hs : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  simp [quarterTurn_apply_zero, quarterTurn_apply_one, mul_pow, hs]

/-- `∫ yⱼ² g(Ry) dy = ∫ ((R⁻¹z)ⱼ)² g(z) dz` for the rotation `R` over `θ`. -/
theorem integral_sq_coord_mul_rotation (g : E2 → ℝ) (θ : ℝ) (j : Fin 2) :
    ∫ y : E2, y j ^ 2 * g (rotationPlane θ y) = ∫ z : E2, (rotationPlane (-θ) z j) ^ 2 * g z := by
  have h := (rotationPlane θ).measurePreserving.integral_comp (rotationPlane θ).toHomeomorph.measurableEmbedding
    (fun z => (rotationPlane (-θ) z j) ^ 2 * g z)
  simp only [rotationPlane_neg] at h
  exact h

theorem integrable_sq_coord_mul_norm_sq (φ : CliffordSchwartz 2) (j : Fin 2) (L : ℂ₂ →L[ℂ] ℂ₂)
    (hL : ∀ v, ‖L v‖ ≤ ‖v‖) (θ : ℝ) :
    Integrable fun y : E2 => y j ^ 2 * ‖L (φ (rotationPlane θ y))‖ ^ 2 := by
  set C := SchwartzMap.seminorm ℂ 0 0 φ
  have hint : Integrable fun z : E2 => C * (‖z‖ ^ 2 * ‖φ z‖) := (φ.integrable_pow_mul volume 2).const_mul C
  have hR := (rotationPlane θ).measurePreserving.integrable_comp_emb
    (rotationPlane θ).toHomeomorph.measurableEmbedding (g := fun z : E2 => C * (‖z‖ ^ 2 * ‖φ z‖))
  have hint' := hR.2 hint
  refine hint'.mono' (by
    have : Continuous fun y : E2 => y j ^ 2 * ‖L (φ (rotationPlane θ y))‖ ^ 2 := by
      have hc : Continuous fun y : E2 => φ (rotationPlane θ y) :=
        φ.continuous.comp (rotationPlane θ).continuous
      exact ((PiLp.continuous_apply 2 _ j).pow 2).mul ((L.continuous.comp hc).norm.pow 2)
    exact this.aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
  simp only [Function.comp_apply]
  have hy : y j ^ 2 ≤ ‖rotationPlane θ y‖ ^ 2 := by
    rw [LinearIsometryEquiv.norm_map, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by
      have := PiLp.norm_apply_le (p := 2) y j
      simpa [Real.norm_eq_abs] using this) 2
  have h1 : ‖L (φ (rotationPlane θ y))‖ ≤ ‖φ (rotationPlane θ y)‖ := hL _
  have h2 : ‖φ (rotationPlane θ y)‖ ≤ C := SchwartzMap.norm_le_seminorm ℂ φ _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc y j ^ 2 * ‖L (φ (rotationPlane θ y))‖ ^ 2
      ≤ ‖rotationPlane θ y‖ ^ 2 * (C * ‖φ (rotationPlane θ y)‖) := by
        gcongr
        rw [sq]
        exact mul_le_mul (h1.trans h2) h1 (norm_nonneg _) ((norm_nonneg _).trans h2)
    _ = C * (‖rotationPlane θ y‖ ^ 2 * ‖φ (rotationPlane θ y)‖) := by ring

theorem norm_idemPlus_le (v : ℂ₂) : ‖cliffordCoordMul idemPlus v‖ ≤ ‖v‖ := by
  have h := norm_idemPlus_sq_add_norm_idemMinus_sq v
  nlinarith [norm_nonneg (cliffordCoordMul idemPlus v), norm_nonneg (cliffordCoordMul idemMinus v),
    norm_nonneg v]

theorem norm_idemMinus_le (v : ℂ₂) : ‖cliffordCoordMul idemMinus v‖ ≤ ‖v‖ := by
  have h := norm_idemPlus_sq_add_norm_idemMinus_sq v
  nlinarith [norm_nonneg (cliffordCoordMul idemPlus v), norm_nonneg (cliffordCoordMul idemMinus v),
    norm_nonneg v]

/-- **The second moments of `𝓕_{𝓗^±}[f]`**: `∫ y₁² |𝓕_{𝓗^±}[f](y)|² = ∫ y₂² |𝓕[f](y)|²` and
`∫ y₂² |𝓕_{𝓗^±}[f](y)|² = ∫ y₁² |𝓕[f](y)|²`, through `|P^+a + P^−b|² = |P^+a|² + |P^−b|²` and the
rotations over a right angle in (4)–(5). -/
theorem integral_sq_mul_norm_planeCliffordFourier_sq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (f : CliffordSchwartz 2) :
    (∫ y : E2, y 0 ^ 2 * ‖planeCliffordFourier σ f y‖ ^ 2) =
        ∫ y : E2, y 1 ^ 2 * ‖unitaryFourier E2 ℂ₂ f y‖ ^ 2 ∧
      (∫ y : E2, y 1 ^ 2 * ‖planeCliffordFourier σ f y‖ ^ 2) =
        ∫ y : E2, y 0 ^ 2 * ‖unitaryFourier E2 ℂ₂ f y‖ ^ 2 := by
  set φ := unitaryFourier E2 ℂ₂ f
  have hrot := fun z => sq_rotationPlane_apply hσ z
  have key : ∀ j k : Fin 2, (∀ z : E2, (rotationPlane (-(σ * (π / 2))) z j) ^ 2 = z k ^ 2) →
      (∀ z : E2, (rotationPlane (-(-(σ * (π / 2)))) z j) ^ 2 = z k ^ 2) →
      ∫ y : E2, y j ^ 2 * ‖planeCliffordFourier σ f y‖ ^ 2 = ∫ y : E2, y k ^ 2 * ‖φ y‖ ^ 2 := by
    intro j k h1 h2
    have e : ∀ y, y j ^ 2 * ‖planeCliffordFourier σ f y‖ ^ 2 =
        y j ^ 2 * ‖cliffordCoordMul idemPlus (φ (rotationPlane (σ * (π / 2)) y))‖ ^ 2 +
          y j ^ 2 * ‖cliffordCoordMul idemMinus (φ (rotationPlane (-(σ * (π / 2))) y))‖ ^ 2 := by
      intro y
      rw [← planeCliffordFourierSchwartz_apply hσ, planeCliffordFourierSchwartz_apply',
        norm_idemPlus_add_idemMinus_sq]
      ring
    simp_rw [e]
    have i1 : Integrable fun y : E2 => y j ^ 2 * ‖cliffordCoordMul idemPlus (φ (rotationPlane (σ * (π / 2)) y))‖ ^ 2 :=
      integrable_sq_coord_mul_norm_sq φ j (cliffordCoordMulL 2 idemPlus) (fun v => norm_idemPlus_le v) _
    have i2 : Integrable fun y : E2 =>
        y j ^ 2 * ‖cliffordCoordMul idemMinus (φ (rotationPlane (-(σ * (π / 2))) y))‖ ^ 2 :=
      integrable_sq_coord_mul_norm_sq φ j (cliffordCoordMulL 2 idemMinus) (fun v => norm_idemMinus_le v) _
    rw [integral_add i1 i2]
    rw [integral_sq_coord_mul_rotation (fun z => ‖cliffordCoordMul idemPlus (φ z)‖ ^ 2),
      integral_sq_coord_mul_rotation (fun z => ‖cliffordCoordMul idemMinus (φ z)‖ ^ 2)]
    simp_rw [h1, h2]
    rw [← integral_add]
    · congr 1; funext z
      rw [← mul_add, norm_idemPlus_sq_add_norm_idemMinus_sq]
    · have := integrable_sq_coord_mul_norm_sq φ k (cliffordCoordMulL 2 idemPlus) (fun v => norm_idemPlus_le v) 0
      simp only [rotationPlane_zero] at this
      exact this
    · have := integrable_sq_coord_mul_norm_sq φ k (cliffordCoordMulL 2 idemMinus) (fun v => norm_idemMinus_le v) 0
      simp only [rotationPlane_zero] at this
      exact this
  refine ⟨key 0 1 (fun z => (hrot z).2.2.1) (fun z => ?_), key 1 0 (fun z => (hrot z).2.2.2) (fun z => ?_)⟩
  · rw [neg_neg]; exact (hrot z).1
  · rw [neg_neg]; exact (hrot z).2.1

/-- **The uncertainty relation for `ℂ₂`-valued signals with the Clifford–Fourier transform** is Daugman's
(23): for `f ∈ 𝓢(ℝ²; ℂ₂)`, `f ≠ 0`, `Δx₁² Δx₂² Δy₁² Δy₂² ≥ 1/16`, the spatial spreads of `|f|² = [f f†]₀` and
the spectral spreads of `|𝓕_{𝓗^±}[f]|²`, about `0`. -/
theorem spreadSq_planeCliffordFourier_mul_ge {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (f : CliffordSchwartz 2)
    (hf : f ≠ 0) :
    1 / 16 ≤ spreadSq (⇑f) (EuclideanSpace.single 0 1) 0 * spreadSq (⇑f) (EuclideanSpace.single 1 1) 0 *
      spreadSq (planeCliffordFourier σ f) (EuclideanSpace.single 0 1) 0 *
        spreadSq (planeCliffordFourier σ f) (EuclideanSpace.single 1 1) 0 := by
  have h0 := spreadSq_mul_spreadSq_fourier_ge f hf (v := EuclideanSpace.single 0 1) (by simp)
  have h1 := spreadSq_mul_spreadSq_fourier_ge f hf (v := EuclideanSpace.single 1 1) (by simp)
  have hden : ∫ y, ‖planeCliffordFourier σ f y‖ ^ 2 = ∫ y, ‖unitaryFourier E2 ℂ₂ f y‖ ^ 2 := by
    rw [← integral_norm_sq_planeCliffordFourier hσ, integral_norm_sq_unitaryFourier]
  have hH := integral_sq_mul_norm_planeCliffordFourier_sq hσ f
  have e0 : spreadSq (planeCliffordFourier σ f) (EuclideanSpace.single 0 1) 0 =
      spreadSq (unitaryFourier E2 ℂ₂ f) (EuclideanSpace.single 1 1) 0 := by
    simp only [spreadSq, ClassicalAnalysis.inner_single_two, sub_zero]
    rw [hH.1, hden]
  have e1 : spreadSq (planeCliffordFourier σ f) (EuclideanSpace.single 1 1) 0 =
      spreadSq (unitaryFourier E2 ℂ₂ f) (EuclideanSpace.single 0 1) 0 := by
    simp only [spreadSq, ClassicalAnalysis.inner_single_two, sub_zero]
    rw [hH.2, hden]
  rw [e0, e1]
  have := mul_le_mul h0 h1 (by norm_num) (le_trans (by norm_num) h0)
  calc (1 : ℝ) / 16 = 1 / 4 * (1 / 4) := by norm_num
    _ ≤ _ := this
    _ = _ := by ring

/-- **Daugman's relation (23) for `ℂ₂`-valued signals**: `Δx₁ Δx₂ Δy₁ Δy₂ ≥ 1/4`, the spectral spreads taken
with `𝓕_{𝓗^±}`. -/
theorem quarter_le_sqrt_spreadSq_planeCliffordFourier {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (f : CliffordSchwartz 2)
    (hf : f ≠ 0) :
    1 / 4 ≤ √(spreadSq (⇑f) (EuclideanSpace.single 0 1) 0) * √(spreadSq (⇑f) (EuclideanSpace.single 1 1) 0) *
      √(spreadSq (planeCliffordFourier σ f) (EuclideanSpace.single 0 1) 0) *
        √(spreadSq (planeCliffordFourier σ f) (EuclideanSpace.single 1 1) 0) := by
  have h := spreadSq_planeCliffordFourier_mul_ge hσ f hf
  have a0 := spreadSq_nonneg (⇑f) (EuclideanSpace.single 0 1) 0
  have a1 := spreadSq_nonneg (⇑f) (EuclideanSpace.single 1 1) 0
  have a2 := spreadSq_nonneg (planeCliffordFourier σ f) (EuclideanSpace.single 0 1) 0
  rw [← Real.sqrt_mul a0, ← Real.sqrt_mul (mul_nonneg a0 a1), ← Real.sqrt_mul (mul_nonneg (mul_nonneg a0 a1) a2)]
  have e : (1 : ℝ) / 4 = √(1 / 16) := by
    rw [show (1 : ℝ) / 16 = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e]
  exact Real.sqrt_le_sqrt h

/-! ### The joint localization of the Clifford–Gabor filters -/

theorem norm_planeCliffordFourier_cliffordGaborFilter_sq {σ : ℝ} (hσ : σ ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (y₀ y : E2) :
    ‖planeCliffordFourier s (cliffordGaborFilter s y₀ σ) y‖ ^ 2 =
      ((2 * π)⁻¹) ^ 2 * Real.exp (-(σ ^ 2) * ‖y - y₀‖ ^ 2) := by
  rw [planeCliffordFourier_cliffordGaborFilter hσ hs, norm_smul, norm_cliffordC_one, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ← Real.exp_nat_mul]
  congr 2; push_cast; ring

/-- **The spreads of the Clifford–Gabor filters `𝒢^±`**: `Δxⱼ² = σ²/2`; for the energy distribution
`|𝓕_{𝓗^±}[h^±](y)|² = e^{−σ²|y − y*|²}/(4π²)` the mean is `yⱼ*`, the variance (the spread about the mean)
`1/(2σ²)` and the spread about `0`, the printed `Δyⱼ²`, `1/(2σ²) + yⱼ*²`. -/
theorem spreadSq_cliffordGaborFilter {σ : ℝ} (hσ : σ ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1) (y₀ : E2) (j : Fin 2) :
    spreadSq (cliffordGaborFilter s y₀ σ) (EuclideanSpace.single j 1) 0 = σ ^ 2 / 2 ∧
      (∫ y, y j * ‖planeCliffordFourier s (cliffordGaborFilter s y₀ σ) y‖ ^ 2) /
          (∫ y, ‖planeCliffordFourier s (cliffordGaborFilter s y₀ σ) y‖ ^ 2) = y₀ j ∧
      spreadSq (planeCliffordFourier s (cliffordGaborFilter s y₀ σ)) (EuclideanSpace.single j 1) (y₀ j) =
        1 / (2 * σ ^ 2) ∧
      spreadSq (planeCliffordFourier s (cliffordGaborFilter s y₀ σ)) (EuclideanSpace.single j 1) 0 =
        1 / (2 * σ ^ 2) + y₀ j ^ 2 := by
  have hs2 : 0 < σ ^ 2 := by positivity
  have hx : ∀ x, ‖cliffordGaborFilter s y₀ σ x‖ ^ 2 = ((2 * π * σ ^ 2)⁻¹) ^ 2 *
      Real.exp (-(σ ^ 2)⁻¹ * ‖x - 0‖ ^ 2) := fun x => by
    rw [(norm_cliffordGaborFilter_sq y₀ σ x).1, gaussDensityPlane, mul_pow, ← Real.exp_nat_mul, sub_zero]
    congr 2; push_cast; field_simp
  have h1 := spreadSq_gaussian_plane (b := (σ ^ 2)⁻¹) (by positivity) 0 (A := ((2 * π * σ ^ 2)⁻¹) ^ 2)
    (by positivity) hx j
  have hy := norm_planeCliffordFourier_cliffordGaborFilter_sq hσ hs y₀
  have h2 := spreadSq_gaussian_plane (b := σ ^ 2) hs2 y₀ (A := ((2 * π)⁻¹) ^ 2) (by positivity) hy j
  have hm := mean_gaussian_plane (b := σ ^ 2) hs2 y₀ (A := ((2 * π)⁻¹) ^ 2) (by positivity) hy j
  refine ⟨?_, hm, h2.2, h2.1⟩
  rw [h1.1]
  simp only [PiLp.zero_apply]
  field_simp
  ring

/-- **The joint localization of `𝒢^±`**: with the spectral spreads about the means,
`Δx₁ Δx₂ Δy₁ Δy₂ = (σ/√2)²(1/(√2σ))² = 1/4`, the minimum in Daugman's relation. -/
theorem cliffordGaborFilter_joint_localization {σ : ℝ} (hσ : σ ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1) (y₀ : E2) :
    √(spreadSq (cliffordGaborFilter s y₀ σ) (EuclideanSpace.single 0 1) 0) *
        √(spreadSq (cliffordGaborFilter s y₀ σ) (EuclideanSpace.single 1 1) 0) *
        √(spreadSq (planeCliffordFourier s (cliffordGaborFilter s y₀ σ)) (EuclideanSpace.single 0 1) (y₀ 0)) *
        √(spreadSq (planeCliffordFourier s (cliffordGaborFilter s y₀ σ)) (EuclideanSpace.single 1 1) (y₀ 1)) =
      1 / 4 := by
  rw [(spreadSq_cliffordGaborFilter hσ hs y₀ 0).1, (spreadSq_cliffordGaborFilter hσ hs y₀ 1).1,
    (spreadSq_cliffordGaborFilter hσ hs y₀ 0).2.2.1, (spreadSq_cliffordGaborFilter hσ hs y₀ 1).2.2.1]
  have hs2 : 0 < σ ^ 2 := by positivity
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  rw [show σ ^ 2 / 2 * (σ ^ 2 / 2) * (1 / (2 * σ ^ 2)) * (1 / (2 * σ ^ 2)) = (1 / 4) ^ 2 by field_simp; ring,
    Real.sqrt_sq (by norm_num)]

/-- **Erratum to [BDeSS06e, §5.3.3], p. 20**, as printed: `(Δy₁)² = ∫ y₁² e^{−σ²|y−y*|²}/∫ e^{−σ²|y−y*|²} = 1/(2σ²)`
for every `σ` and `y*` — refuted at `σ = 1`, `y* = e₁`, where the quotient is `3/2`. -/
theorem spreadSq_cliffordGaborFilter_printed :
    ¬ ∀ (σ : ℝ), 0 < σ → ∀ y₀ : E2,
      spreadSq (planeCliffordFourier 1 (cliffordGaborFilter 1 y₀ σ)) (EuclideanSpace.single 0 1) 0 =
        1 / (2 * σ ^ 2) := by
  intro h
  have h1 := h 1 one_pos (EuclideanSpace.single 0 1)
  rw [(spreadSq_cliffordGaborFilter one_ne_zero (Or.inl rfl) (EuclideanSpace.single 0 1) 0).2.2.2] at h1
  simp at h1

end CliffordAnalysis

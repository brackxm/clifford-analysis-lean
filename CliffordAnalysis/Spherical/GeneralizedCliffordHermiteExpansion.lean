/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.GeneralizedCliffordHermiteTransform
public import CliffordAnalysis.Spherical.CliffordHermiteTransformExpansion
public import CliffordAnalysis.Polynomial.BasisConstruction
public import CliffordAnalysis.Spherical.BallDivergence
public import Mathlib.Analysis.Real.Pi.Irrational

/-!
# The decomposition of the localized signal of [BDeSS03, §7] fails

[BDeSS03, §7] decomposes the localized signal as
`L(x) V^σ(x − p) = ∑_j ∑_l L_{j,l}^σ(p) K̄_{j,l}^σ(x − p)` with one inner spherical monogenic `P_l`
of each degree `l`.  For `m ≥ 3` this is false: for the family `P_l = zˡ`, `z = x₂ + x₁ e₁e₂` the
plane variable of the first two coordinates (`planeVarPolynomial`), and the signal
`L(x) = x₃ (2x₃² − 3x₁² − 3x₂²)` (`planeVarWitness`), every generalized coefficient at `p = 0`
vanishes, while `L V^σ ≠ 0`.  Even orders, and the components `x_k`, `k ≠ 3`, of odd orders, vanish by
the reflection in the third coordinate hyperplane (`L` is odd in `x₃`, `zˡ` does not see `x₃`).  The
component `x₃` of odd orders vanishes by rotation averaging (`integral_mul_coordPlaneComplex_pow_eq_zero`):
`L x₃` and the radial weight are invariant under the rotations of the `(x₁, x₂)`-plane
(`coordPlaneRotation`), which multiply `zˡ` by the phase `e^{ilt}` in the even subalgebra spanned
by `1` and `e₁e₂`; the rotation by `t = 1` gives `e^{il} ≠ 1` for `l ≥ 1` since `π` is irrational.  For
`l = 0` the pointwise identity `x₃ L = Re w₁⁴ + (x₃² + x₁²) Re w₁² − 3x₃² Re w₂²`, `w₁ = x₃ + x₁ i`,
`w₂ = x₂ + x₁ i`, reduces it to rotation averaging in the planes `(x₃, x₁)` and `(x₂, x₁)`.

## Main results

* `planeVarPolynomial`, `planeVarPolynomial_pow_mem` — `zˡ ∈ M⁺(m; l)` (the two-dimensional
  `polynomialMonogenic_planeVariable_pow_mul` of `Polynomial/BasisConstruction.lean`, in `ℝᵐ`);
* `coordPlaneRotation`, `measurePreserving_coordPlaneRotation` — the rotations of a coordinate
  plane of `ℝᵐ` (`planeRotationIsometry` of `Spherical/BallDivergence.lean`) preserve Lebesgue measure;
* `integral_mul_coordPlaneComplex_pow_eq_zero` — rotation averaging:
  `∫ G Re wˡ = ∫ G Im wˡ = 0` for `G` invariant under a rotation by `t` with `e^{ilt} ≠ 1`;
* `genCliffordHermiteCoeff_planeVarWitness_eq_zero` — `L_{j,l}^σ(0) = 0` for
  `L = x₃ (2x₃² − 3x₁² − 3x₂²)`;
* `not_forall_genCliffordHermiteLocalizedExpansion_printed` — **the printed decomposition is false** for
  `m ≥ 3`, every `σ > 0`;
* `eq_cliffordHermiteCoeff_of_eq_sum` — the corrected statement for §6: the coefficients of a finite
  expansion `V^σ(x − p) L(x) = ∑_j a_j K̄_j^σ(x − p)` are the `L_j^σ(p)`; the generalized statement is
  `eq_genCliffordHermiteCoeff_of_eq_sum`.

## Comparison with the source

For `m = 2` one `P_l` per degree generates `M⁺(2; l)` as a right module
(`mem_homogeneousMonogenicSubmodule_two_iff`), so a counterexample needs a third dimension, and
`m ≥ 3` is the whole range of the refutation.  For `m = 3` the signal is the zonal harmonic
`5x₃³ − 3x₃|x|² = 2|x|³ P₃(x₃/|x|)` of degree three.  It is a polynomial: the localized signal
`V^σ(x − p) L(x)` is a Schwartz function.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real MvPolynomial

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝐞" => (euclideanCliffordGenerator : Fin m → EuclideanCliffordAlgebra m)

/-! ## The plane variable in `ℝᵐ` -/

/-- The plane variable `z = x_{i₁} + e_{i₀} e_{i₁} x_{i₀}` of the coordinates `i₀`, `i₁`. -/
def planeVarPolynomial (i₀ i₁ : Fin m) : CliffordPolynomial m :=
  CliffordPolynomial.ofMvPolynomial (X i₁) + CliffordPolynomial.tmul (𝐞 i₀ * 𝐞 i₁) (X i₀)

/-- `z̄ = x_{i₁} − e_{i₀} e_{i₁} x_{i₀}`. -/
def planeVarPolynomialConj (i₀ i₁ : Fin m) : CliffordPolynomial m :=
  CliffordPolynomial.ofMvPolynomial (X i₁) + CliffordPolynomial.tmul (-(𝐞 i₀ * 𝐞 i₁)) (X i₀)

/-- `z` is homogeneous of degree one. -/
theorem planeVarPolynomial_mem_homogeneous (i₀ i₁ : Fin m) :
    planeVarPolynomial i₀ i₁ ∈ homogeneousCliffordSubmodule m 1 :=
  Submodule.add_mem _ (CliffordPolynomial.tmul_mem_homogeneous _ (isHomogeneous_X ℝ i₁))
    (CliffordPolynomial.tmul_mem_homogeneous _ (isHomogeneous_X ℝ i₀))

/-- `∂_j z`: `1` for `j = i₁`, `e_{i₀} e_{i₁}` for `j = i₀`, `0` otherwise. -/
theorem polynomialPartialDerivative_planeVarPolynomial (i₀ i₁ j : Fin m) :
    polynomialPartialDerivative j (planeVarPolynomial i₀ i₁) =
      (if i₁ = j then 1 else 0) + if i₀ = j then CliffordPolynomial.ofClifford (𝐞 i₀ * 𝐞 i₁) else 0 := by
  simp only [planeVarPolynomial, CliffordPolynomial.ofMvPolynomial, map_add, polynomialPartialDerivative_tmul,
    pderiv_X, Pi.single_apply]
  split_ifs <;>
    simp [Algebra.TensorProduct.one_def,
      CliffordPolynomial.ofClifford, CliffordPolynomial.tmul]

/-- `z` commutes with `e_{i₀} e_{i₁}`. -/
theorem commute_planeVarPolynomial_ofClifford (i₀ i₁ : Fin m) :
    Commute (planeVarPolynomial i₀ i₁) (CliffordPolynomial.ofClifford (𝐞 i₀ * 𝐞 i₁)) := by
  refine (CliffordPolynomial.commute_ofMvPolynomial _ _).add_left ?_
  rw [CliffordPolynomial.tmul_eq_ofClifford_mul]
  exact (Commute.refl _).mul_left (CliffordPolynomial.commute_ofMvPolynomial _ _)

/-- `eᵢ z = z̄ eᵢ` for `i ∈ {i₀, i₁}`. -/
theorem ofClifford_mul_planeVarPolynomial {i₀ i₁ : Fin m} (h01 : i₀ ≠ i₁) {i : Fin m}
    (hi : i = i₀ ∨ i = i₁) :
    CliffordPolynomial.ofClifford (𝐞 i) * planeVarPolynomial i₀ i₁ =
      planeVarPolynomialConj i₀ i₁ * CliffordPolynomial.ofClifford (𝐞 i) := by
  have ha : 𝐞 i₁ * 𝐞 i₀ = -(𝐞 i₀ * 𝐞 i₁) :=
    eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute (Ne.symm h01))
  have key : 𝐞 i * (𝐞 i₀ * 𝐞 i₁) = -(𝐞 i₀ * 𝐞 i₁ * 𝐞 i) := by
    rcases hi with rfl | rfl
    · rw [← mul_assoc, euclideanCliffordGenerator_sq, neg_one_mul, mul_assoc, ha, mul_neg, ← mul_assoc,
        euclideanCliffordGenerator_sq, neg_one_mul, neg_neg]
    · rw [← mul_assoc, ha, neg_mul, mul_assoc, euclideanCliffordGenerator_sq]
  simp only [planeVarPolynomial, planeVarPolynomialConj, CliffordPolynomial.ofMvPolynomial,
    CliffordPolynomial.ofClifford, CliffordPolynomial.tmul, mul_add, add_mul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, key, neg_mul]

/-- **`zˡ` is monogenic in `ℝᵐ`**. -/
theorem polynomialMonogenic_planeVarPolynomial_pow {i₀ i₁ : Fin m} (h01 : i₀ ≠ i₁) (l : ℕ) :
    PolynomialMonogenic (planeVarPolynomial i₀ i₁ ^ l) := by
  rw [PolynomialMonogenic, polynomialDirac_eq_sum]
  cases l with
  | zero =>
    have hc : ∀ j : Fin m, polynomialPartialDerivative j (1 : CliffordPolynomial m) = 0 := fun j => by
      rw [Algebra.TensorProduct.one_def]
      simp [polynomialPartialDerivative_tmul]
    simp [hc]
  | succ l =>
    have hd : ∀ j, polynomialPartialDerivative j (planeVarPolynomial i₀ i₁ ^ (l + 1)) =
        (l + 1) • (planeVarPolynomial i₀ i₁ ^ l *
          polynomialPartialDerivative j (planeVarPolynomial i₀ i₁)) := fun j =>
      polynomialPartialDerivative_pow_succ j (by
        rw [polynomialPartialDerivative_planeVarPolynomial]
        split_ifs
        · exact ((Commute.one_right _).add_right (commute_planeVarPolynomial_ofClifford i₀ i₁))
        · simp
        · simpa using commute_planeVarPolynomial_ofClifford i₀ i₁
        · simp) l
    rw [Finset.sum_eq_add i₀ i₁ h01 (fun j _ hj => by
        rw [hd, polynomialPartialDerivative_planeVarPolynomial, ite_eq_right (Ne.symm hj.2), ite_eq_right (Ne.symm hj.1)]; simp)
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h), hd, hd,
      polynomialPartialDerivative_planeVarPolynomial, polynomialPartialDerivative_planeVarPolynomial,
      ite_eq_right (Ne.symm h01), ite_eq_left rfl, ite_eq_left rfl, ite_eq_right h01, zero_add, add_zero]
    change 𝐞 i₀ • _ + 𝐞 i₁ • _ = (0 : CliffordPolynomial m)
    simp only [CliffordPolynomial.smul_eq_ofClifford_mul, mul_smul_comm, mul_one, ← mul_assoc]
    rw [(SemiconjBy.pow_right (ofClifford_mul_planeVarPolynomial h01 (Or.inl rfl)) l).eq,
      (SemiconjBy.pow_right (ofClifford_mul_planeVarPolynomial h01 (Or.inr rfl)) l).eq, mul_assoc,
      CliffordPolynomial.ofClifford_mul_ofClifford, ← mul_assoc (𝐞 i₀), euclideanCliffordGenerator_sq,
      ← smul_add, ← mul_add,
      show CliffordPolynomial.ofClifford (-1 * 𝐞 i₁) + CliffordPolynomial.ofClifford (𝐞 i₁) = 0 by
        simp [CliffordPolynomial.ofClifford, CliffordPolynomial.tmul, ← TensorProduct.add_tmul]]
    simp

/-- **`zˡ ∈ M⁺(m; l)`**. -/
theorem planeVarPolynomial_pow_mem {i₀ i₁ : Fin m} (l : ℕ) :
    planeVarPolynomial i₀ i₁ ^ l ∈ homogeneousCliffordSubmodule m l := by
  simpa using pow_mem_homogeneousCliffordSubmodule (planeVarPolynomial_mem_homogeneous i₀ i₁) l

/-! ## Realizing `zˡ` -/

/-- Realization is multiplicative. -/
theorem cliffordPolynomialRealize_mul_eq_mul (F G : CliffordPolynomial m) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (F * G) x =
      cliffordPolynomialRealize m F x * cliffordPolynomialRealize m G x := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      induction G using TensorProduct.inductionOn with
      | tmul c q =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul]
          change cliffordPolynomialRealize m (CliffordPolynomial.tmul _ _) x =
            cliffordPolynomialRealize m (CliffordPolynomial.tmul _ _) x *
              cliffordPolynomialRealize m (CliffordPolynomial.tmul _ _) x
          rw [cliffordPolynomialRealize_tmul, cliffordPolynomialRealize_tmul,
            cliffordPolynomialRealize_tmul, MvPolynomial.eval_mul, smul_mul_smul_comm, mul_smul]
      | add G₁ G₂ h₁ h₂ => simp only [mul_add, map_add, Pi.add_apply, h₁, h₂]
  | add F₁ F₂ h₁ h₂ => simp only [add_mul, map_add, Pi.add_apply, h₁, h₂]

/-- `z(x) = x_{i₁} + x_{i₀} e_{i₀} e_{i₁}`. -/
theorem cliffordPolynomialRealize_planeVarPolynomial (i₀ i₁ : Fin m) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (planeVarPolynomial i₀ i₁) x = x i₁ • 1 + x i₀ • (𝐞 i₀ * 𝐞 i₁) := by
  simp [planeVarPolynomial, CliffordPolynomial.ofMvPolynomial, cliffordPolynomialRealize_tmul]

/-- `zˡ` does not see the coordinates off its plane. -/
theorem cliffordPolynomialRealize_planeVarPolynomial_pow_coordReflection {i₀ i₁ i : Fin m}
    (h0 : i ≠ i₀) (h1 : i ≠ i₁) (l : ℕ) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (planeVarPolynomial i₀ i₁ ^ l) (coordReflection i x) =
      cliffordPolynomialRealize m (planeVarPolynomial i₀ i₁ ^ l) x := by
  induction l with
  | zero =>
    rw [pow_zero, Algebra.TensorProduct.one_def]
    change cliffordPolynomialRealize m (CliffordPolynomial.tmul 1 1) _ =
      cliffordPolynomialRealize m (CliffordPolynomial.tmul 1 1) _
    simp [cliffordPolynomialRealize_tmul]
  | succ l ih =>
    rw [pow_succ, cliffordPolynomialRealize_mul_eq_mul, cliffordPolynomialRealize_mul_eq_mul, ih,
      cliffordPolynomialRealize_planeVarPolynomial, cliffordPolynomialRealize_planeVarPolynomial,
      coordReflection_apply, coordReflection_apply, ite_eq_right (Ne.symm h0), ite_eq_right (Ne.symm h1)]

/-- `zˡ ≠ 0`: it is `1` at the unit vector `e_{i₁}`. -/
theorem planeVarPolynomial_pow_ne_zero {i₀ i₁ : Fin m} (h01 : i₀ ≠ i₁) (l : ℕ) :
    planeVarPolynomial i₀ i₁ ^ l ≠ 0 := by
  intro h
  have hx : ∀ l : ℕ, cliffordPolynomialRealize m (planeVarPolynomial i₀ i₁ ^ l) (Pi.single i₁ 1) = 1 := by
    intro l
    induction l with
    | zero =>
      rw [pow_zero, Algebra.TensorProduct.one_def]
      change cliffordPolynomialRealize m (CliffordPolynomial.tmul 1 1) _ = 1
      rw [cliffordPolynomialRealize_tmul, map_one, one_smul]
    | succ l ih =>
      rw [pow_succ, cliffordPolynomialRealize_mul_eq_mul, ih, one_mul,
        cliffordPolynomialRealize_planeVarPolynomial]
      simp [h01]
  have := hx l
  rw [h, map_zero, Pi.zero_apply] at this
  exact zero_ne_one this

/-! ## Rotations in a coordinate plane -/

/-- The rotation by `t` in the coordinate plane `(i, j)` of `ℝᵐ`, as a measurable equivalence. -/
def coordPlaneRotation {i j : Fin m} (hij : i ≠ j) (t : ℝ) : EuclideanPoint m ≃ᵐ EuclideanPoint m :=
  ((euclideanSpaceEquiv m).symm.trans ((planeRotationIsometry hij t).toContinuousLinearEquiv.trans
    (euclideanSpaceEquiv m))).toHomeomorph.toMeasurableEquiv

/-- The coordinates of a rotated point:
`x + ((cos t − 1)xᵢ − sin t xⱼ) eᵢ + (sin t xᵢ + (cos t − 1)xⱼ) eⱼ`. -/
theorem coordPlaneRotation_apply {i j : Fin m} (hij : i ≠ j) (t : ℝ) (x : EuclideanPoint m) (k : Fin m) :
    coordPlaneRotation hij t x k = x k + (if k = i then (Real.cos t - 1) * x i - Real.sin t * x j else 0) +
      (if k = j then Real.sin t * x i + (Real.cos t - 1) * x j else 0) := by
  simp [coordPlaneRotation, planeRotation_apply, planeRotationLinear_apply, euclideanSpaceEquiv]

/-- Plane rotations preserve Lebesgue measure (`LinearIsometryEquiv.measurePreserving`). -/
theorem measurePreserving_coordPlaneRotation {i j : Fin m} (hij : i ≠ j) (t : ℝ) :
    MeasurePreserving (coordPlaneRotation hij t) :=
  (measurePreserving_euclideanSpaceEquiv.comp (planeRotationIsometry hij t).measurePreserving).comp
    measurePreserving_euclideanSpaceEquiv_symm

/-- Plane rotations preserve `|x|²`. -/
theorem euclideanNormSq_coordPlaneRotation {i j : Fin m} (hij : i ≠ j) (t : ℝ) (x : EuclideanPoint m) :
    euclideanNormSq (coordPlaneRotation hij t x) = euclideanNormSq x := by
  have h := norm_planeRotationLinear hij t ((euclideanSpaceEquiv m).symm x)
  rw [← sq_euclideanNorm, ← norm_euclideanSpaceEquiv_symm, ← sq_euclideanNorm, ← norm_euclideanSpaceEquiv_symm]
  exact congrArg (· ^ 2) h

/-- Plane rotations are linear. -/
theorem coordPlaneRotation_smul {i j : Fin m} (hij : i ≠ j) (t c : ℝ) (x : EuclideanPoint m) :
    coordPlaneRotation hij t (c • x) = c • coordPlaneRotation hij t x := by
  funext k; simp only [coordPlaneRotation_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- `e^{il} ≠ 1` for `l ≥ 1`: `π` is irrational. -/
theorem cexp_ofReal_one_mul_I_pow_ne_one {l : ℕ} (hl : l ≠ 0) : Complex.exp ((1 : ℝ) * Complex.I) ^ l ≠ 1 := by
  rw [← Complex.exp_nat_mul]
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  have hn' : (l : ℝ) = n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have hn0 : (n : ℝ) ≠ 0 := by
    rintro h0; rw [h0, zero_mul] at hn'; exact hl (by exact_mod_cast hn')
  apply irrational_pi
  refine ⟨(l : ℚ) / (2 * n), ?_⟩
  push_cast
  field_simp
  linarith


/-- Substituting `c xᵢ` for `xᵢ`: `q(c x)` as a polynomial in `x`. -/
theorem eval_aeval_C_mul_X (c : ℝ) (q : MvPolynomial (Fin m) ℝ) (x : EuclideanPoint m) :
    eval x (aeval (fun i => C c * X i) q) = eval (c • x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, map_mul]; simp

/-- A polynomial times `V^σ(x)²` is integrable. -/
theorem integrable_eval_mul_cliffordHermiteWindow_sq {σ : ℝ} (hσ : σ ≠ 0) (q : MvPolynomial (Fin m) ℝ) :
    Integrable fun x : EuclideanPoint m => eval x q * cliffordHermiteWindow σ x ^ 2 := by
  have hc : √2 / σ ≠ 0 := div_ne_zero (by positivity) hσ
  refine ((integrable_eval_mul_gaussian (aeval (fun i => C (√2 / σ)⁻¹ * X i) q)).comp_smul hc).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [eval_aeval_C_mul_X, smul_smul, inv_mul_cancel₀ hc, one_smul,
    cliffordHermiteWindow_sq_eq_gaussian hσ]

/-- The `i`th coordinate of a point rotated in the plane `(i, j)`. -/
theorem coordPlaneRotation_apply_left {i j : Fin m} (hij : i ≠ j) (t : ℝ) (x : EuclideanPoint m) :
    coordPlaneRotation hij t x i = Real.cos t * x i - Real.sin t * x j := by
  rw [coordPlaneRotation_apply]; simp [hij]; ring

/-- The `j`th coordinate of a point rotated in the plane `(i, j)`. -/
theorem coordPlaneRotation_apply_right {i j : Fin m} (hij : i ≠ j) (t : ℝ) (x : EuclideanPoint m) :
    coordPlaneRotation hij t x j = Real.sin t * x i + Real.cos t * x j := by
  rw [coordPlaneRotation_apply]; simp [hij.symm]; ring

/-- A rotation in the plane `(i, j)` fixes the other coordinates. -/
theorem coordPlaneRotation_apply_of_ne {i j k : Fin m} (hij : i ≠ j) (t : ℝ) (x : EuclideanPoint m)
    (hi : k ≠ i) (hj : k ≠ j) : coordPlaneRotation hij t x k = x k := by
  rw [coordPlaneRotation_apply]; simp [hi, hj]

/-- A rotation in the plane `(i, j)` preserves `xᵢ² + xⱼ²`. -/
theorem coordPlaneRotation_sq_add_sq {i j : Fin m} (hij : i ≠ j) (t : ℝ) (x : EuclideanPoint m) :
    coordPlaneRotation hij t x i ^ 2 + coordPlaneRotation hij t x j ^ 2 = x i ^ 2 + x j ^ 2 := by
  rw [coordPlaneRotation_apply_left, coordPlaneRotation_apply_right]
  linear_combination (x i ^ 2 + x j ^ 2) * Real.sin_sq_add_cos_sq t

/-- The complex coordinate `w = xᵢ + xⱼ i` of the plane `(i, j)`. -/
def coordPlaneComplex (i j : Fin m) (x : EuclideanPoint m) : ℂ := ⟨x i, x j⟩

/-- The rotation by `t` multiplies `w = xᵢ + xⱼ i` by `e^{it}`. -/
theorem coordPlaneComplex_coordPlaneRotation {i j : Fin m} (hij : i ≠ j) (t : ℝ) (x : EuclideanPoint m) :
    coordPlaneComplex i j (coordPlaneRotation hij t x) =
      Complex.exp (t * Complex.I) * coordPlaneComplex i j x := by
  apply Complex.ext
  · simp [coordPlaneComplex, coordPlaneRotation_apply_left, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  · simp [coordPlaneComplex, coordPlaneRotation_apply_right, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring

/-- `Re wˡ` and `Im wˡ`, `w = xᵢ + xⱼ i`, as polynomials in `x`. -/
def coordPlanePowPoly (i j : Fin m) : ℕ → MvPolynomial (Fin m) ℝ × MvPolynomial (Fin m) ℝ
  | 0 => (1, 0)
  | l + 1 => ((coordPlanePowPoly i j l).1 * X i - (coordPlanePowPoly i j l).2 * X j,
      (coordPlanePowPoly i j l).1 * X j + (coordPlanePowPoly i j l).2 * X i)

/-- The polynomials `coordPlanePowPoly` evaluate to `Re wˡ` and `Im wˡ`. -/
theorem eval_coordPlanePowPoly (i j : Fin m) (l : ℕ) (x : EuclideanPoint m) :
    eval x (coordPlanePowPoly i j l).1 = (coordPlaneComplex i j x ^ l).re ∧
      eval x (coordPlanePowPoly i j l).2 = (coordPlaneComplex i j x ^ l).im := by
  induction l with
  | zero => simp [coordPlanePowPoly]
  | succ l ih =>
    simp only [coordPlanePowPoly, map_sub, map_add, map_mul, eval_X, ih.1, ih.2, pow_succ,
      Complex.mul_re, Complex.mul_im, coordPlaneComplex]
    exact ⟨trivial, trivial⟩

/-- **Rotation averaging**: if `G` is invariant under the rotation by `t` in the plane `(i, j)` and
`e^{ilt} ≠ 1`, then `∫ G Re wˡ = ∫ G Im wˡ = 0`, `w = xᵢ + xⱼ i`: the rotation turns the pair
`(∫ G Re wˡ, ∫ G Im wˡ)` by the angle `lt`. -/
theorem integral_mul_coordPlaneComplex_pow_eq_zero {i j : Fin m} (hij : i ≠ j) {t : ℝ} {l : ℕ}
    (hl : Complex.exp (t * Complex.I) ^ l ≠ 1) {G : EuclideanPoint m → ℝ}
    (hG : ∀ x, G (coordPlaneRotation hij t x) = G x)
    (hre : Integrable fun x => G x * (coordPlaneComplex i j x ^ l).re)
    (him : Integrable fun x => G x * (coordPlaneComplex i j x ^ l).im) :
    (∫ x, G x * (coordPlaneComplex i j x ^ l).re) = 0 ∧
      ∫ x, G x * (coordPlaneComplex i j x ^ l).im = 0 := by
  set ζ := Complex.exp (t * Complex.I) ^ l with hζ
  have hw : ∀ x, coordPlaneComplex i j (coordPlaneRotation hij t x) ^ l =
      ζ * coordPlaneComplex i j x ^ l := fun x => by
    rw [coordPlaneComplex_coordPlaneRotation, mul_pow]
  have h1 := (measurePreserving_coordPlaneRotation hij t).integral_comp'
    (fun x => G x * (coordPlaneComplex i j x ^ l).re)
  have h2 := (measurePreserving_coordPlaneRotation hij t).integral_comp'
    (fun x => G x * (coordPlaneComplex i j x ^ l).im)
  simp only [hG, hw, Complex.mul_re, Complex.mul_im, mul_sub, mul_add, mul_left_comm (G _)] at h1 h2
  rw [integral_sub (hre.const_mul _) (him.const_mul _), integral_const_mul, integral_const_mul] at h1
  rw [integral_add (him.const_mul _) (hre.const_mul _), integral_const_mul, integral_const_mul] at h2
  have hn : (1 - ζ.re) ^ 2 + ζ.im ^ 2 ≠ 0 := by
    intro h0
    apply hl
    have hr : 1 - ζ.re = 0 := by nlinarith [sq_nonneg (1 - ζ.re), sq_nonneg ζ.im]
    have hi : ζ.im = 0 := by nlinarith [sq_nonneg (1 - ζ.re), sq_nonneg ζ.im]
    exact Complex.ext (by simp; linarith) (by simpa using hi)
  constructor
  · refine (mul_eq_zero.1 ?_).resolve_left hn
    linear_combination (ζ.re - 1) * h1 + ζ.im * h2
  · refine (mul_eq_zero.1 ?_).resolve_left hn
    linear_combination (ζ.re - 1) * h2 - ζ.im * h1

/-! ## The coefficients of the witness vanish -/

/-- `(e_{i₀} e_{i₁})² = −1`. -/
theorem planeVar_bivector_sq {i₀ i₁ : Fin m} (h01 : i₀ ≠ i₁) :
    𝐞 i₀ * 𝐞 i₁ * (𝐞 i₀ * 𝐞 i₁) = -1 := by
  have ha : 𝐞 i₁ * 𝐞 i₀ = -(𝐞 i₀ * 𝐞 i₁) :=
    eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute (Ne.symm h01))
  rw [mul_assoc, ← mul_assoc (𝐞 i₁), ha, neg_mul, mul_neg, mul_assoc, euclideanCliffordGenerator_sq,
    ← mul_assoc, mul_neg_one, euclideanCliffordGenerator_sq, neg_neg]

/-- `zˡ(x) = Re wˡ + Im wˡ e_{i₀} e_{i₁}`, `w = x_{i₁} + x_{i₀} i`. -/
theorem cliffordPolynomialRealize_planeVarPolynomial_pow {i₀ i₁ : Fin m} (h01 : i₀ ≠ i₁) (l : ℕ)
    (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (planeVarPolynomial i₀ i₁ ^ l) x =
      (coordPlaneComplex i₁ i₀ x ^ l).re • 1 + (coordPlaneComplex i₁ i₀ x ^ l).im • (𝐞 i₀ * 𝐞 i₁) := by
  induction l with
  | zero =>
    rw [pow_zero, Algebra.TensorProduct.one_def]
    change cliffordPolynomialRealize m (CliffordPolynomial.tmul 1 1) _ = _
    simp [cliffordPolynomialRealize_tmul]
  | succ l ih =>
    rw [pow_succ, cliffordPolynomialRealize_mul_eq_mul, ih, cliffordPolynomialRealize_planeVarPolynomial,
      pow_succ, Complex.mul_re, Complex.mul_im]
    simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, planeVar_bivector_sq h01,
      coordPlaneComplex]
    module

/-- The vector components of the odd-order integrand are integrable, for a polynomial signal `q`. -/
theorem integrable_planeVar_component {σ : ℝ} (hσ : 0 < σ) {i₀ i₁ : Fin m} (q : MvPolynomial (Fin m) ℝ)
    (k : Fin m) (N n l : ℕ) :
    Integrable fun x : EuclideanPoint m => euclideanCliffordCoordinateEquiv m
      ((eval x q * cliffordHermiteWindow σ x ^ 2 *
          hermiteRadialProfile N n (euclideanNormSq ((√2 / σ) • x)) * (√2 / σ) * x k) •
        (𝐞 k * cliffordPolynomialRealize m (planeVarPolynomial i₀ i₁ ^ l) x)) := by
  set c := √2 / σ with hc
  have hc0 : 0 < c := by positivity
  have h := ((integrable_gaussianTerm (hermiteRadialProfilePoly N n * aeval (fun i => C c⁻¹ * X i) q * X k)
    (CliffordPolynomial.ofClifford 1) (𝐞 k) (planeVarPolynomial i₀ i₁ ^ l)).comp_smul hc0.ne')
  refine (Integrable.smul ((c ^ l)⁻¹) h).congr (Filter.Eventually.of_forall fun x => ?_)
  have hZ := cliffordPolynomialRealize_smul_of_mem_homogeneous
    (planeVarPolynomial_pow_mem (i₀ := i₀) (i₁ := i₁) l) c x
  simp only [Pi.smul_apply, gaussianTerm, map_smul, eval_mul, eval_X, eval_hermiteRadialProfilePoly,
    eval_aeval_C_mul_X, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul,
    CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul, map_one, cliffordConj_one,
    one_mul, hZ, mul_smul_comm]
  rw [← cliffordHermiteWindow_sq_eq_gaussian hσ.ne']
  congr 1
  field_simp
  rw [smul_eq_mul]
  ring

/-- The signal `L(x) = x_a (2x_a² − 3x_{i₀}² − 3x_{i₁}²)`. -/
def planeVarWitness (i₀ i₁ a : Fin m) (x : EuclideanPoint m) : ℝ :=
  x a * (2 * x a ^ 2 - 3 * x i₀ ^ 2 - 3 * x i₁ ^ 2)

/-- **The order-zero coefficients of the witness vanish**: `∫ L(x) x_a g(|x|²) dx = 0` for
`L = x_a (2x_a² − 3x_{i₀}² − 3x_{i₁}²)` and the radial weight `g = (V^σ)² h(|√2 x/σ|²) √2/σ`. Pointwise
`x_a L = Re w₁⁴ + (x_a² + x_{i₀}²) Re w₁² − 3x_a² Re w₂²`, `w₁ = x_a + x_{i₀} i`, `w₂ = x_{i₁} + x_{i₀} i`,
and each term integrates to zero by rotation averaging. -/
theorem integral_planeVarWitness_eq_zero {σ : ℝ} (hσ : 0 < σ) {i₀ i₁ a : Fin m} (h01 : i₀ ≠ i₁)
    (ha0 : a ≠ i₀) (ha1 : a ≠ i₁) (N n : ℕ) :
    ∫ x, planeVarWitness i₀ i₁ a x * cliffordHermiteWindow σ x ^ 2 *
      hermiteRadialProfile N n (euclideanNormSq ((√2 / σ) • x)) * (√2 / σ) * x a = 0 := by
  set g : EuclideanPoint m → ℝ := fun x => cliffordHermiteWindow σ x ^ 2 *
    hermiteRadialProfile N n (euclideanNormSq ((√2 / σ) • x)) * (√2 / σ) with hg_def
  have hg : ∀ {i j : Fin m} (hij : i ≠ j) (x : EuclideanPoint m), g (coordPlaneRotation hij 1 x) = g x := by
    intro i j hij x
    simp only [g, cliffordHermiteWindow, ← coordPlaneRotation_smul, euclideanNormSq_coordPlaneRotation]
  have hgi : ∀ q : MvPolynomial (Fin m) ℝ, Integrable fun x => eval x q * g x := by
    intro q
    refine (integrable_eval_mul_cliffordHermiteWindow_sq hσ.ne'
      (q * aeval (fun i => C (√2 / σ) * X i) (hermiteRadialProfilePoly N n) * C (√2 / σ))).congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [g, eval_mul, eval_aeval_C_mul_X, eval_hermiteRadialProfilePoly, eval_C]
    ring
  have hre : ∀ (q : MvPolynomial (Fin m) ℝ) (i j : Fin m) (l : ℕ),
      Integrable fun x => eval x q * g x * (coordPlaneComplex i j x ^ l).re := fun q i j l =>
    (hgi (q * (coordPlanePowPoly i j l).1)).congr (Filter.Eventually.of_forall fun x => by
      simp only [eval_mul, (eval_coordPlanePowPoly i j l x).1]; ring)
  have him : ∀ (q : MvPolynomial (Fin m) ℝ) (i j : Fin m) (l : ℕ),
      Integrable fun x => eval x q * g x * (coordPlaneComplex i j x ^ l).im := fun q i j l =>
    (hgi (q * (coordPlanePowPoly i j l).2)).congr (Filter.Eventually.of_forall fun x => by
      simp only [eval_mul, (eval_coordPlanePowPoly i j l x).2]; ring)
  have h10 : i₁ ≠ i₀ := h01.symm
  have r1 := (integral_mul_coordPlaneComplex_pow_eq_zero ha0 (t := 1) (l := 4)
    (cexp_ofReal_one_mul_I_pow_ne_one (by norm_num)) (G := fun x => eval x 1 * g x) (fun x => by simp only [map_one, hg])
    (hre 1 a i₀ 4) (him 1 a i₀ 4)).1
  have r2 := (integral_mul_coordPlaneComplex_pow_eq_zero ha0 (t := 1) (l := 2)
    (cexp_ofReal_one_mul_I_pow_ne_one (by norm_num)) (G := fun x => eval x (X a ^ 2 + X i₀ ^ 2) * g x)
    (fun x => by simp only [eval_add, eval_pow, eval_X, hg, coordPlaneRotation_sq_add_sq])
    (hre _ a i₀ 2) (him _ a i₀ 2)).1
  have r3 := (integral_mul_coordPlaneComplex_pow_eq_zero h10 (t := 1) (l := 2)
    (cexp_ofReal_one_mul_I_pow_ne_one (by norm_num)) (G := fun x => eval x (X a ^ 2) * g x)
    (fun x => by simp only [eval_pow, eval_X, hg, coordPlaneRotation_apply_of_ne h10 1 x ha1 ha0])
    (hre _ i₁ i₀ 2) (him _ i₁ i₀ 2)).1
  have e : ∀ x, planeVarWitness i₀ i₁ a x * cliffordHermiteWindow σ x ^ 2 *
      hermiteRadialProfile N n (euclideanNormSq ((√2 / σ) • x)) * (√2 / σ) * x a =
      eval x 1 * g x * (coordPlaneComplex a i₀ x ^ 4).re +
        eval x (X a ^ 2 + X i₀ ^ 2) * g x * (coordPlaneComplex a i₀ x ^ 2).re -
          3 * (eval x (X a ^ 2) * g x * (coordPlaneComplex i₁ i₀ x ^ 2).re) := by
    intro x
    simp only [map_one, eval_add, eval_pow, eval_X]
    simp only [g, planeVarWitness, coordPlaneComplex, pow_succ, pow_zero, one_mul, Complex.mul_re,
      Complex.mul_im]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_sub, integral_add (hre 1 a i₀ 4) (hre _ a i₀ 2),
    integral_const_mul, r1, r2, r3]
  · simp
  · exact (hre 1 a i₀ 4).add (hre _ a i₀ 2)
  · exact (hre _ i₁ i₀ 2).const_mul 3

/-- **The generalized coefficients of the witness at `0` vanish** for the family `zˡ` of the plane
`(i₀, i₁)` and `L = x_a (2x_a² − 3x_{i₀}² − 3x_{i₁}²)`, `a` off that plane: even orders and the components
`k ≠ a` of odd orders by the reflection in the `a`th coordinate hyperplane; the component `k = a` by
rotation averaging in the plane `(i₁, i₀)` for `l ≥ 1`, and by `integral_planeVarWitness_eq_zero` for
`l = 0`. -/
theorem genCliffordHermiteCoeff_planeVarWitness_eq_zero {σ : ℝ} (hσ : 0 < σ) {i₀ i₁ a : Fin m}
    (h01 : i₀ ≠ i₁) (ha0 : a ≠ i₀) (ha1 : a ≠ i₁) (l j : ℕ) :
    genCliffordHermiteCoeff σ (planeVarPolynomial i₀ i₁ ^ l) l (planeVarWitness i₀ i₁ a) j 0 = 0 := by
  have hZa : ∀ y, cliffordPolynomialRealize m (planeVarPolynomial i₀ i₁ ^ l) (coordReflection a y) =
      cliffordPolynomialRealize m (planeVarPolynomial i₀ i₁ ^ l) y :=
    cliffordPolynomialRealize_planeVarPolynomial_pow_coordReflection ha0 ha1 l
  have hV : ∀ (i : Fin m) (y : EuclideanPoint m),
      cliffordHermiteWindow σ (coordReflection i y) = cliffordHermiteWindow σ y := fun i y => by
    rw [cliffordHermiteWindow, euclideanNormSq_coordReflection, cliffordHermiteWindow]
  have hN : ∀ (i : Fin m) (y : EuclideanPoint m),
      euclideanNormSq ((√2 / σ) • coordReflection i y) = euclideanNormSq ((√2 / σ) • y) := fun i y => by
    rw [← coordReflection_smul, euclideanNormSq_coordReflection]
  have hL : ∀ y, planeVarWitness i₀ i₁ a (coordReflection a y) = -planeVarWitness i₀ i₁ a y := fun y => by
    simp only [planeVarWitness, coordReflection_apply, ite_true, ha0.symm, ha1.symm, ite_false]
    ring
  set q : MvPolynomial (Fin m) ℝ := X a * (C 2 * X a ^ 2 - C 3 * X i₀ ^ 2 - C 3 * X i₁ ^ 2)
  have hq : ∀ y, eval y q = planeVarWitness i₀ i₁ a y := fun y => by
    simp [q, planeVarWitness]
  rw [genCliffordHermiteCoeff]
  simp only [sub_zero]
  rcases Nat.even_or_odd j with hj | hj
  · rw [cliffordIntegral_eq_zero_of_comp_eq_neg (coordReflection a) (measurePreserving_coordReflection a),
      smul_zero]
    intro y
    rw [hV, cliffordHermiteRadial_eq_of_even hj l (hN a y), hZa, hL, neg_mul, neg_smul]
  · have hsplit : (fun x : EuclideanPoint m => (planeVarWitness i₀ i₁ a x * cliffordHermiteWindow σ x ^ 2) •
        (cliffordHermiteRadial m l j ((√2 / σ) • x) *
          cliffordPolynomialRealize m (planeVarPolynomial i₀ i₁ ^ l) x)) = fun x => ∑ k,
          (planeVarWitness i₀ i₁ a x * cliffordHermiteWindow σ x ^ 2 *
            hermiteRadialProfile (m + 2 * l) j (euclideanNormSq ((√2 / σ) • x)) * (√2 / σ) * x k) •
              (𝐞 k * cliffordPolynomialRealize m (planeVarPolynomial i₀ i₁ ^ l) x) := by
      funext x
      rw [cliffordHermiteRadial_eq_profile_smul, Nat.odd_iff.1 hj, pow_one, map_smul, ι_eq_sum_smul_generator x,
        Finset.smul_sum, Finset.smul_sum, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show (𝐞 k : EuclideanCliffordAlgebra m) =
        CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector k) from rfl]
      simp only [smul_mul_assoc, smul_smul]
      congr 1
      ring
    rw [hsplit, cliffordIntegral_finsetSum _ fun k _ =>
        (integrable_planeVar_component hσ (i₀ := i₀) (i₁ := i₁) q k (m + 2 * l) j l).congr (Filter.Eventually.of_forall fun x => by
          simp only [hq]),
      Finset.sum_eq_zero, smul_zero]
    intro k _
    by_cases hk : k = a
    · subst hk
      set G : EuclideanPoint m → ℝ := fun x => planeVarWitness i₀ i₁ k x * cliffordHermiteWindow σ x ^ 2 *
        hermiteRadialProfile (m + 2 * l) j (euclideanNormSq ((√2 / σ) • x)) * (√2 / σ) * x k with hG_def
      have hsp : ∀ x, G x • (𝐞 k * cliffordPolynomialRealize m (planeVarPolynomial i₀ i₁ ^ l) x) =
          (G x * (coordPlaneComplex i₁ i₀ x ^ l).re) • 𝐞 k +
            (G x * (coordPlaneComplex i₁ i₀ x ^ l).im) • (𝐞 k * (𝐞 i₀ * 𝐞 i₁)) := fun x => by
        rw [cliffordPolynomialRealize_planeVarPolynomial_pow h01, mul_add, mul_smul_comm, mul_smul_comm,
          mul_one, smul_add, smul_smul, smul_smul]
      have hGi : ∀ p : MvPolynomial (Fin m) ℝ, Integrable fun x => G x * eval x p := fun p =>
        (integrable_eval_mul_cliffordHermiteWindow_sq hσ.ne' (q * aeval (fun i => C (√2 / σ) * X i)
          (hermiteRadialProfilePoly (m + 2 * l) j) * C (√2 / σ) * X k * p)).congr
          (Filter.Eventually.of_forall fun x => by
            simp only [G, eval_mul, hq, eval_aeval_C_mul_X, eval_hermiteRadialProfilePoly, eval_C, eval_X]
            ring)
      have hre : Integrable fun x => G x * (coordPlaneComplex i₁ i₀ x ^ l).re :=
        (hGi (coordPlanePowPoly i₁ i₀ l).1).congr (Filter.Eventually.of_forall fun x => by
          simp only [(eval_coordPlanePowPoly i₁ i₀ l x).1])
      have him : Integrable fun x => G x * (coordPlaneComplex i₁ i₀ x ^ l).im :=
        (hGi (coordPlanePowPoly i₁ i₀ l).2).congr (Filter.Eventually.of_forall fun x => by
          simp only [(eval_coordPlanePowPoly i₁ i₀ l x).2])
      have h0 : (∫ x, G x * (coordPlaneComplex i₁ i₀ x ^ l).re) = 0 ∧
          ∫ x, G x * (coordPlaneComplex i₁ i₀ x ^ l).im = 0 := by
        rcases l with _ | l
        · simp only [pow_zero, Complex.one_re, Complex.one_im, mul_one, mul_zero, integral_zero, and_true]
          exact integral_planeVarWitness_eq_zero hσ h01 ha0 ha1 _ _
        · refine integral_mul_coordPlaneComplex_pow_eq_zero h01.symm (cexp_ofReal_one_mul_I_pow_ne_one (Nat.succ_ne_zero l))
            (fun x => ?_) hre him
          have hW : planeVarWitness i₀ i₁ k (coordPlaneRotation h01.symm 1 x) = planeVarWitness i₀ i₁ k x := by
            simp only [planeVarWitness, coordPlaneRotation_apply_of_ne h01.symm 1 x ha1 ha0]
            linear_combination (-3 * x k) * coordPlaneRotation_sq_add_sq h01.symm 1 x
          simp only [G, hW, cliffordHermiteWindow, ← coordPlaneRotation_smul, euclideanNormSq_coordPlaneRotation,
            coordPlaneRotation_apply_of_ne h01.symm 1 x ha1 ha0]
      change cliffordIntegral (fun x => G x • (𝐞 k * cliffordPolynomialRealize m (planeVarPolynomial i₀ i₁ ^ l) x)) = 0
      simp only [hsp, cliffordIntegral, map_add, map_smul]
      rw [integral_add (hre.smul_const _) (him.smul_const _), integral_smul_const, integral_smul_const,
        h0.1, h0.2]
      simp
    · refine cliffordIntegral_eq_zero_of_comp_eq_neg (coordReflection a)
        (measurePreserving_coordReflection a) fun y => ?_
      rw [hV, hN, hZa, hL, coordReflection_apply, ite_eq_right hk]
      simp only [neg_mul, neg_smul]

/-- **The decomposition of the localized signal of [BDeSS03, §7] is false**, for `m ≥ 3` and every
`σ > 0`, with the double series read as iterated `tsum`s in the coordinates of `ℝ_{0,m}`: for the
family `P_l = zˡ` and the signal `L(x) = x₃ (2x₃² − 3x₁² − 3x₂²)`, every coefficient `L_{j,l}^σ(0)`
vanishes, while `L(e₃) V^σ(e₃) = 2V^σ(e₃) ≠ 0`. -/
theorem not_forall_genCliffordHermiteLocalizedExpansion_printed (hm : 3 ≤ m) {σ : ℝ} (hσ : 0 < σ) :
    ¬ ∀ P : ℕ → CliffordPolynomial m, (∀ l, P l ∈ homogeneousCliffordSubmodule m l) →
      (∀ l, PolynomialMonogenic (P l)) → (∀ l, P l ≠ 0) →
      ∀ L : EuclideanPoint m → ℝ, Continuous L → ∀ p x : EuclideanPoint m,
        euclideanCliffordCoordinateEquiv m
            ((L x * cliffordHermiteWindow σ (x - p)) • (1 : EuclideanCliffordAlgebra m)) =
          ∑' j, ∑' l, euclideanCliffordCoordinateEquiv m (genCliffordHermiteCoeff σ (P l) l L j p *
            cliffordConj (genCliffordHermiteFunction σ (P l) l j (x - p))) := by
  intro h
  set i₀ : Fin m := ⟨0, by omega⟩
  set i₁ : Fin m := ⟨1, by omega⟩
  set a : Fin m := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have ha0 : a ≠ i₀ := by simp [a, i₀, Fin.ext_iff]
  have ha1 : a ≠ i₁ := by simp [a, i₁, Fin.ext_iff]
  set x : EuclideanPoint m := Pi.single a 1
  have h0 := h (fun l => planeVarPolynomial i₀ i₁ ^ l) (fun l => planeVarPolynomial_pow_mem l)
    (fun l => polynomialMonogenic_planeVarPolynomial_pow h01 l) (fun l => planeVarPolynomial_pow_ne_zero h01 l)
    (planeVarWitness i₀ i₁ a) (by unfold planeVarWitness; fun_prop) 0 x
  simp only [genCliffordHermiteCoeff_planeVarWitness_eq_zero hσ h01 ha0 ha1, zero_mul, map_zero,
    tsum_zero] at h0
  have hc := eq_zero_of_coords_smul_one_eq_zero h0
  have h1 : planeVarWitness i₀ i₁ a x = 2 := by
    simp [planeVarWitness, x, ha0.symm, ha1.symm]
  rw [h1] at hc
  exact (mul_pos two_pos (cliffordHermiteWindow_pos σ _)).ne' hc

/-! ## The corrected statement for §6 -/

/-- The generalized objects for `P_0 = 1` are those of §6. -/
theorem genCliffordHermiteFunction_one (σ : ℝ) (n : ℕ) (x : EuclideanPoint m) :
    genCliffordHermiteFunction σ (CliffordPolynomial.ofClifford 1) 0 n x =
      cliffordHermiteTransformFunction σ n x := by
  simp [genCliffordHermiteFunction, genCliffordHermitePoly, cliffordHermiteTransformFunction,
    CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul]

/-- The generalized coefficients for `P_0 = 1` are the Clifford–Hermite coefficients of §6. -/
theorem genCliffordHermiteCoeff_one (σ : ℝ) (L : EuclideanPoint m → ℝ) (n : ℕ) (p : EuclideanPoint m) :
    genCliffordHermiteCoeff σ (CliffordPolynomial.ofClifford 1) 0 L n p = cliffordHermiteCoeff σ L n p := by
  simp [genCliffordHermiteCoeff, cliffordHermiteCoeff, genCliffordHermiteFactor,
    CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul]

/-- **The coefficients of a finite expansion** ([BDeSS03, §6], the corrected (6)): if the localized
signal is a finite sum `V^σ(x − p) L(x) = ∑_{j ∈ I} a_j K̄_j^σ(x − p)`, then `a_n = L_n^σ(p)` for every
`n ∈ I`. -/
theorem eq_cliffordHermiteCoeff_of_eq_sum (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ) {L : EuclideanPoint m → ℝ}
    {p : EuclideanPoint m} (I : Finset ℕ) (a : ℕ → EuclideanCliffordAlgebra m)
    (h : ∀ x, (cliffordHermiteWindow σ (x - p) * L x) • (1 : EuclideanCliffordAlgebra m) =
      ∑ j ∈ I, a j * cliffordConj (cliffordHermiteTransformFunction σ j (x - p)))
    {n : ℕ} (hn : n ∈ I) :
    a n = cliffordHermiteCoeff σ L n p := by
  classical
  set P : ℕ → CliffordPolynomial m := fun l => if l = 0 then CliffordPolynomial.ofClifford 1 else 0
  have hP : ∀ l, P l ∈ homogeneousCliffordSubmodule m l := fun l => by
    by_cases hl : l = 0
    · subst hl; simpa [P] using CliffordPolynomial.ofClifford_mem_degree_zero (1 : EuclideanCliffordAlgebra m)
    · simp [P, hl]
  have hPm : ∀ l, PolynomialMonogenic (P l) := fun l => by
    by_cases hl : l = 0
    · subst hl
      change PolynomialMonogenic (if (0 : ℕ) = 0 then CliffordPolynomial.ofClifford 1 else 0)
      rw [ite_eq_left rfl]
      exact polynomialDirac_ofClifford (1 : EuclideanCliffordAlgebra m)
    · simp [P, hl, PolynomialMonogenic]
  have hI : ∀ x, (cliffordHermiteWindow σ (x - p) * L x) • (1 : EuclideanCliffordAlgebra m) =
      ∑ i ∈ I.image (fun j => (j, 0)), a i.1 * cliffordConj (genCliffordHermiteFunction σ (P i.2) i.2 i.1 (x - p)) := by
    intro x
    rw [Finset.sum_image (fun j _ k _ hjk => (Prod.ext_iff.1 hjk).1), h x]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [P, ite_true, genCliffordHermiteFunction_one]
  have hA : sphereInner (sphereRestrict m (P (n, 0).2)) (sphereRestrict m (P (n, 0).2)) =
      (sphereMeasure m).real Set.univ • (1 : EuclideanCliffordAlgebra m) := by
    have hs : sphereRestrict m (P (n, 0).2) = fun _ => 1 := by
      funext ω
      simp [P, sphereRestrict_apply, CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul]
    rw [hs, sphereInner_const, cliffordConj_one, one_mul]
  have := eq_genCliffordHermiteCoeff_of_eq_sum hm hσ hP hPm (I.image fun j => (j, 0)) (fun i => a i.1) hI
    (Finset.mem_image_of_mem _ hn) hA
  simpa [P, genCliffordHermiteCoeff_one] using this

end CliffordAnalysis

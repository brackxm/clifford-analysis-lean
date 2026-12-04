/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordHermiteWaveletProperties
public import CliffordAnalysis.Polynomial.GegenbauerHermiteExpansion
public import ClassicalAnalysis.Gaussian.HermiteGaussian
public import CliffordAnalysis.FunctionTheory.MetricAngularDirac

/-!
# The radial `g`-Clifford–Hermite polynomials

[BDeSS06f, §4.1–§4.2]: for a metric tensor `G = (g_{jk})` (symmetric, positive definite), in the
model of `CliffordAnalysis/Euclidean/MetricClifford.lean` (`eₖ = ι(B std_k)`, `BᵀB = G`,
`B = metricFactor G`, `x = ι(Bx)`, `‖x‖² = xᵀGx = |Bx|²`):

* `metricCliffordHermite G ℓ` — **the Rodrigues formula (4.1)**
  `H_ℓ(x) = (−1)^ℓ e^{‖x‖²/2} ∂_g^ℓ e^{−‖x‖²/2}`, `∂_g = ∑ₖ eᵏ∂ₓₖ` (`metricDirac`);
* `iterate_metricDirac_comp` — **the transfer** `∂_g^ℓ(F ∘ B) = (∂^ℓF) ∘ B` for smooth `F`, and
  `metricCliffordHermite_eq` — `H_ℓ = H_ℓ^{eucl} ∘ B`, the radial Clifford–Hermite polynomials of
  [BS00] at `Bx`;
* `metricCliffordHermite_succ` — **the recurrence (4.2)** `H_{ℓ+1} = (x − ∂_g)H_ℓ`;
  `metricCliffordHermite_le_four` — `H₀, …, H₄`;
* `metricCliffordHermite_eq_aeval`, `metricCliffordHermite_eq_profile_smul` — a polynomial of degree
  `ℓ` in `x`, `h(‖x‖²) x^{ℓ mod 2}`: scalar for even, vector valued for odd `ℓ`;
* `cliffordIntegral_comp_metricFactor` — `∫ F(Bx) dx = (det G)^{−1/2} ∫ F`;
* `cliffordIntegral_metricGaussian_smul_pow_mul_metricCliffordHermite`,
  `cliffordIntegral_metricGaussian_smul_conj_mul_metricCliffordHermite` — **the orthogonality
  (Theorem 4.2)** in `L²(ℝᵐ, e^{−‖x‖²/2})`;
* `metricDirac_metricVector_pow` — `∂_g[xˡ] = −ℓ x^{ℓ−1}` (`ℓ` even), `−(ℓ − 1 + m) x^{ℓ−1}`
  (`ℓ` odd),
  and `sum_smoothPartial_metricVector_pow_mul` — the same for `[xˡ]∂_g = ∑ₖ ∂ₓₖ[xˡ] eᵏ`;
* `metricCliffordHermiteWavelet G t` — **the `g`-Clifford–Hermite wavelets**
  `ψ_t = H_t e^{−‖x‖²/2} = (−1)ᵗ ∂_gᵗ e^{−‖x‖²/2}`, with zero momentum and vanishing moments.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## The norm and the transfer of the Dirac operator -/

/-- `x = ι(Bx)`. -/
theorem metricVector_eq_ι (x : EuclideanPoint m) :
    metricVector G x = ιₘ (metricFactor G *ᵥ x) := rfl

/-- `x² = −‖x‖²`. -/
theorem metricVector_mul_self' (hG : G.PosDef) (x : EuclideanPoint m) :
    metricVector G x * metricVector G x = (-metricSq G x) • (1 : EuclideanCliffordAlgebra m) := by
  rw [metricVector_eq_ι, ι_mul_ι_self, CliffordAnalysis.euclideanNormSq_metricFactor_mulVec hG]

theorem cliffordSmooth_comp_metricFactor {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hF : CliffordSmooth F) : CliffordSmooth fun y => F (metricFactor G *ᵥ y) := by
  unfold CliffordSmooth at hF ⊢
  exact hF.comp (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (metricFactor G))).contDiff

/-- `∂_g(F ∘ B) = (∂F) ∘ B` for smooth `F`. -/
theorem metricDirac_comp_of_cliffordSmooth (hG : G.PosDef)
    {F : EuclideanPoint m → EuclideanCliffordAlgebra m} (hF : CliffordSmooth F) :
    metricDirac G (fun y => F (metricFactor G *ᵥ y)) =
      fun y => smoothDirac F (metricFactor G *ᵥ y) :=
  funext fun _ => metricDirac_comp_metricFactor hG (hF.differentiable_cliffordCoordinates _)

/-- **The transfer** `∂_g^ℓ(F ∘ B) = (∂^ℓF) ∘ B` for smooth `F`. -/
theorem iterate_metricDirac_comp (hG : G.PosDef) {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hF : CliffordSmooth F) (ℓ : ℕ) :
    (metricDirac G)^[ℓ] (fun y => F (metricFactor G *ᵥ y)) =
      fun y => (smoothDirac^[ℓ] F) (metricFactor G *ᵥ y) := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      metricDirac_comp_of_cliffordSmooth hG (CliffordAnalysis.cliffordSmooth_smoothDirac_iterate hF ℓ)]

/-! ## The polynomials -/

variable (G) in
/-- **The Gaussian** `e^{−‖x‖²/2}` of the metric. -/
def metricGaussian (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  Real.exp (-metricSq G x / 2) • 1

theorem metricGaussian_eq_comp (hG : G.PosDef) :
    metricGaussian G = fun y => (fun z : EuclideanPoint m =>
      Real.exp (-euclideanNormSq z / 2) • (1 : EuclideanCliffordAlgebra m)) (metricFactor G *ᵥ y) :=
  funext fun y => by simp only [metricGaussian, CliffordAnalysis.euclideanNormSq_metricFactor_mulVec hG]

variable (G) in
/-- **The radial `g`-Clifford–Hermite polynomials** by the Rodrigues formula (4.1),
`H_ℓ(x) = (−1)^ℓ e^{‖x‖²/2} ∂_g^ℓ e^{−‖x‖²/2}`. -/
def metricCliffordHermite (ℓ : ℕ) (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  ((-1) ^ ℓ * Real.exp (metricSq G x / 2)) • (metricDirac G)^[ℓ] (metricGaussian G) x

/-- **`H_ℓ = H_ℓ^{eucl} ∘ B`**: the radial Clifford–Hermite polynomial of [BS00] at `Bx`. -/
theorem metricCliffordHermite_eq (hG : G.PosDef) (ℓ : ℕ) (x : EuclideanPoint m) :
    metricCliffordHermite G ℓ x = cliffordHermiteRadial m 0 ℓ (metricFactor G *ᵥ x) := by
  rw [metricCliffordHermite, metricGaussian_eq_comp hG,
    iterate_metricDirac_comp hG cliffordSmooth_gaussian_smul_one_m,
    cliffordHermiteRadial_zero_eq_rodrigues, CliffordAnalysis.euclideanNormSq_metricFactor_mulVec hG]

theorem metricCliffordHermite_eq_fun (hG : G.PosDef) (ℓ : ℕ) :
    metricCliffordHermite G ℓ = fun x => cliffordHermiteRadial m 0 ℓ (metricFactor G *ᵥ x) :=
  funext (metricCliffordHermite_eq hG ℓ)

theorem cliffordSmooth_cliffordHermiteRadial (ℓ : ℕ) :
    CliffordSmooth (cliffordHermiteRadial m 0 ℓ) := by
  rw [show cliffordHermiteRadial m 0 ℓ = cliffordPolynomialRealize m
      (cliffordHermite ℓ (CliffordPolynomial.ofClifford 1)) from
    funext (cliffordHermiteRadial_zero ℓ)]
  exact cliffordPolynomialRealize_smooth _

theorem cliffordSmooth_metricCliffordHermite (hG : G.PosDef) (ℓ : ℕ) :
    CliffordSmooth (metricCliffordHermite G ℓ) := by
  rw [metricCliffordHermite_eq_fun hG]
  exact cliffordSmooth_comp_metricFactor (cliffordSmooth_cliffordHermiteRadial ℓ)

/-- **The recurrence relation (4.2)** `H_{ℓ+1}(x) = (x − ∂_g)[H_ℓ(x)]`. -/
theorem metricCliffordHermite_succ (hG : G.PosDef) (ℓ : ℕ) (x : EuclideanPoint m) :
    metricCliffordHermite G (ℓ + 1) x =
      metricVector G x * metricCliffordHermite G ℓ x -
        metricDirac G (metricCliffordHermite G ℓ) x := by
  rw [metricCliffordHermite_eq_fun hG ℓ,
    metricDirac_comp_of_cliffordSmooth hG (cliffordSmooth_cliffordHermiteRadial ℓ),
    metricCliffordHermite_eq hG, cliffordHermiteRadial_succ, metricVector_eq_ι]

/-- **The first polynomials**: `H₀ = 1`, `H₁ = x`, `H₂ = x² + m = −‖x‖² + m`,
`H₃ = x³ + (m + 2)x = x(−‖x‖² + m + 2)`,
`H₄ = x⁴ + 2(m + 2)x² + m(m + 2) = ‖x‖⁴ − 2(m + 2)‖x‖² + m(m + 2)`. -/
theorem metricCliffordHermite_le_four (hG : G.PosDef) (x : EuclideanPoint m) :
    metricCliffordHermite G 0 x = 1 ∧
      metricCliffordHermite G 1 x = metricVector G x ∧
      metricCliffordHermite G 2 x = metricVector G x ^ 2 + (m : ℝ) • 1 ∧
      metricCliffordHermite G 2 x = (-metricSq G x + m) • 1 ∧
      metricCliffordHermite G 3 x = metricVector G x ^ 3 + ((m : ℝ) + 2) • metricVector G x ∧
      metricCliffordHermite G 3 x = metricVector G x * ((-metricSq G x + m + 2) • 1) ∧
      metricCliffordHermite G 4 x = metricVector G x ^ 4 +
        (2 * ((m : ℝ) + 2)) • metricVector G x ^ 2 + ((m : ℝ) * (m + 2)) • 1 ∧
      metricCliffordHermite G 4 x =
        (metricSq G x ^ 2 - 2 * ((m : ℝ) + 2) * metricSq G x + m * (m + 2)) • 1 := by
  obtain ⟨e0, e1, e2, e2', e3, e3', e4⟩ :=
    cliffordHermiteRadial_le_four (m := m) (metricFactor G *ᵥ x)
  simp only [metricCliffordHermite_eq hG, ← metricVector_eq_ι, CliffordAnalysis.euclideanNormSq_metricFactor_mulVec hG]
    at e0 e1 e2 e2' e3 e3' e4 ⊢
  refine ⟨e0, e1, e2, e2', e3, e3', e4, ?_⟩
  have hsq : metricVector G x ^ 2 = (-metricSq G x) • (1 : EuclideanCliffordAlgebra m) := by
    rw [sq, metricVector_mul_self' hG]
  have h4 : metricVector G x ^ 4 = (metricSq G x ^ 2) • (1 : EuclideanCliffordAlgebra m) := by
    rw [show metricVector G x ^ 4 = (metricVector G x ^ 2) ^ 2 by rw [← pow_mul], hsq, smul_pow,
      one_pow,
      neg_sq]
  rw [e4, h4, hsq, smul_smul, ← add_smul, ← add_smul]
  congr 1
  ring

/-- **`H_ℓ` is a polynomial of degree `ℓ` in `x`**: `H_ℓ(x) = h_ℓ(x)`, `h_ℓ` monic of degree `ℓ`. -/
theorem metricCliffordHermite_eq_aeval (hG : G.PosDef) (ℓ : ℕ) (x : EuclideanPoint m) :
    metricCliffordHermite G ℓ x = Polynomial.aeval (metricVector G x) (hermiteRadial m ℓ) ∧
      (hermiteRadial m ℓ).Monic ∧ (hermiteRadial m ℓ).natDegree = ℓ := by
  have hc : (hermiteRadial m ℓ).coeff ℓ = 1 := by
    simpa using coeff_hermiteRadial_self m ℓ
  have hle := natDegree_hermiteRadial_le m ℓ
  have hdeg : (hermiteRadial m ℓ).natDegree = ℓ := by
    refine le_antisymm hle (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [hc]; exact one_ne_zero
  refine ⟨?_, ?_, hdeg⟩
  · rw [metricCliffordHermite_eq hG, cliffordHermiteRadial, metricVector_eq_ι]
    simp
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hc]

/-- **`H_ℓ(x) = h(‖x‖²) x^{ℓ mod 2}`**: `H_{2ℓ}` is scalar valued, a polynomial in `x² = −‖x‖²`,
`H_{2ℓ+1}` vector valued, `x` times such a polynomial. -/
theorem metricCliffordHermite_eq_profile_smul (hG : G.PosDef) (ℓ : ℕ) (x : EuclideanPoint m) :
    metricCliffordHermite G ℓ x =
      hermiteRadialProfile m ℓ (metricSq G x) • metricVector G x ^ (ℓ % 2) := by
  rw [metricCliffordHermite_eq hG, cliffordHermiteRadial_eq_profile_smul,
    CliffordAnalysis.euclideanNormSq_metricFactor_mulVec hG, metricVector_eq_ι]
  simp

/-- **`H_ℓ(−x) = (−1)^ℓ H_ℓ(x)`** and **`H_ℓ† = (−1)^ℓ H_ℓ`**. -/
theorem metricCliffordHermite_neg (hG : G.PosDef) (ℓ : ℕ) (x : EuclideanPoint m) :
    metricCliffordHermite G ℓ (-x) = ((-1 : ℝ) ^ ℓ) • metricCliffordHermite G ℓ x ∧
      cliffordConj (metricCliffordHermite G ℓ x) =
        ((-1 : ℝ) ^ ℓ) • metricCliffordHermite G ℓ x := by
  have h1 : metricCliffordHermite G ℓ (-x) = ((-1 : ℝ) ^ ℓ) • metricCliffordHermite G ℓ x := by
    rw [metricCliffordHermite_eq hG, metricCliffordHermite_eq hG, mulVec_neg,
      cliffordHermiteRadial_neg]
  refine ⟨h1, ?_⟩
  rw [metricCliffordHermite_eq hG, cliffordConj_cliffordHermiteRadial, ← mulVec_neg,
    ← metricCliffordHermite_eq hG, h1, metricCliffordHermite_eq hG]

/-- The polynomials commute: `H_ℓ(x) H_t(x) = H_t(x) H_ℓ(x)`. -/
theorem metricCliffordHermite_commute (hG : G.PosDef) (ℓ t : ℕ) (x : EuclideanPoint m) :
    Commute (metricCliffordHermite G ℓ x) (metricCliffordHermite G t x) := by
  rw [metricCliffordHermite_eq_profile_smul hG, metricCliffordHermite_eq_profile_smul hG]
  exact ((Commute.pow_pow_self _ _ _).smul_left _).smul_right _

/-! ## Integration -/

/-- **The linear change of variables** `∫ F(Bx) dx = (det G)^{−1/2} ∫ F(y) dy`. -/
theorem cliffordIntegral_comp_metricFactor (hG : G.PosDef)
    (F : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    cliffordIntegral (fun x => F (metricFactor G *ᵥ x)) = (√G.det)⁻¹ • cliffordIntegral F := by
  rw [cliffordIntegral, cliffordIntegral,
    integral_comp_mulVec (det_metricFactor_ne_zero hG)
      (fun y => euclideanCliffordCoordinateEquiv m (F y)),
    abs_det_metricFactor hG, map_smul]

/-- **The orthogonality to the lower powers**: `∫ xˡ H_t(x) e^{−‖x‖²/2} dx = 0` for `ℓ < t`. -/
theorem cliffordIntegral_metricGaussian_smul_pow_mul_metricCliffordHermite (hG : G.PosDef)
    {ℓ t : ℕ} (h : ℓ < t) :
    cliffordIntegral (fun x : EuclideanPoint m => Real.exp (-metricSq G x / 2) •
      (metricVector G x ^ ℓ * metricCliffordHermite G t x)) = 0 := by
  have := cliffordIntegral_comp_metricFactor hG (fun y => Real.exp (-euclideanNormSq y / 2) •
    (ιₘ y ^ ℓ * cliffordHermiteRadial m 0 t y))
  simp only [CliffordAnalysis.euclideanNormSq_metricFactor_mulVec hG, ← metricVector_eq_ι, ← metricCliffordHermite_eq hG,
    cliffordIntegral_gaussian_smul_ι_pow_mul_cliffordHermiteRadial h, smul_zero] at this
  exact this

/-- **Theorem 4.2, the orthogonality**: `∫ H_ℓ(x)† H_t(x) e^{−‖x‖²/2} dx = 0` for `ℓ ≠ t`. -/
theorem cliffordIntegral_metricGaussian_smul_conj_mul_metricCliffordHermite (hm : 0 < m)
    (hG : G.PosDef) {ℓ t : ℕ} (h : ℓ ≠ t) :
    cliffordIntegral (fun x : EuclideanPoint m => Real.exp (-metricSq G x / 2) •
      (cliffordConj (metricCliffordHermite G ℓ x) * metricCliffordHermite G t x)) = 0 := by
  have key : ∀ {a b : ℕ}, a < b → cliffordIntegral (fun x : EuclideanPoint m =>
      Real.exp (-metricSq G x / 2) • (metricCliffordHermite G a x * metricCliffordHermite G b x)) =
        0 := fun {a b} hab => by
    have := cliffordIntegral_comp_metricFactor hG (fun y => Real.exp (-euclideanNormSq y / 2) •
      (cliffordHermiteRadial m 0 a y * cliffordHermiteRadial m 0 b y))
    simp only [CliffordAnalysis.euclideanNormSq_metricFactor_mulVec hG, ← metricCliffordHermite_eq hG,
      cliffordIntegral_gaussian_smul_cliffordHermiteRadial_mul hm hab, smul_zero] at this
    exact this
  have hpt : (fun x : EuclideanPoint m => Real.exp (-metricSq G x / 2) •
      (cliffordConj (metricCliffordHermite G ℓ x) * metricCliffordHermite G t x)) =
      fun x => ((-1 : ℝ) ^ ℓ) • (Real.exp (-metricSq G x / 2) •
        (metricCliffordHermite G ℓ x * metricCliffordHermite G t x)) := funext fun x => by
    rw [(metricCliffordHermite_neg hG ℓ x).2, smul_mul_assoc, smul_comm]
  rw [hpt, cliffordIntegral_real_smul]
  rcases lt_or_gt_of_ne h with hlt | hlt
  · rw [key hlt, smul_zero]
  · have hc : (fun x : EuclideanPoint m => Real.exp (-metricSq G x / 2) •
        (metricCliffordHermite G ℓ x * metricCliffordHermite G t x)) =
        fun x => Real.exp (-metricSq G x / 2) •
          (metricCliffordHermite G t x * metricCliffordHermite G ℓ x) :=
      funext fun x => by rw [(metricCliffordHermite_commute hG ℓ t x).eq]
    rw [hc, key hlt, smul_zero]

/-! ## The Dirac operator on the powers of `x` -/

/-- `B_{ℓ}`: `ℓ` for `ℓ` even, `ℓ − 1 + m` for `ℓ` odd. -/
theorem positionPowerDiracConstant_zero_succ (t : ℕ) :
    positionPowerDiracConstant m 0 (t + 1) =
      if Even (t + 1) then ((t + 1 : ℕ) : ℝ) else ((t + 1 : ℕ) : ℝ) - 1 + m := by
  rw [positionPowerDiracConstant]
  split_ifs <;> push_cast <;> ring

theorem cliffordPolynomialRealize_positionPower_one (j : ℕ) (z : EuclideanPoint m) :
    cliffordPolynomialRealize m (polynomialPositionPower j (CliffordPolynomial.ofClifford 1)) z =
      ιₘ z ^ j := by
  rw [cliffordPolynomialRealize_polynomialPositionPower, CliffordPolynomial.ofClifford,
    cliffordPolynomialRealize_tmul]
  simp

theorem cliffordSmooth_ι_pow (j : ℕ) : CliffordSmooth fun z : EuclideanPoint m => ιₘ z ^ j := by
  have h := cliffordPolynomialRealize_smooth
    (polynomialPositionPower j (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m)))
  rwa [show (cliffordPolynomialRealize m) (polynomialPositionPower j
    (CliffordPolynomial.ofClifford 1)) = fun z => ιₘ z ^ j from
      funext (cliffordPolynomialRealize_positionPower_one j)] at h

theorem smoothDirac_ι_pow (t : ℕ) (y : EuclideanPoint m) :
    smoothDirac (fun z => ιₘ z ^ (t + 1)) y =
      -(positionPowerDiracConstant m 0 (t + 1) • ιₘ y ^ t) := by
  have hreal : ∀ j, (fun z => ιₘ z ^ j) = cliffordPolynomialRealize m
      (polynomialPositionPower j (CliffordPolynomial.ofClifford 1)) := fun j => funext fun z => by
    rw [cliffordPolynomialRealize_positionPower_one]
  rw [hreal, smoothDirac_cliffordPolynomialRealize,
    polynomialDirac_polynomialPositionPower_succ (CliffordPolynomial.ofClifford_mem_degree_zero 1)
      (polynomialDirac_ofClifford 1), map_neg, map_smul, Pi.neg_apply, Pi.smul_apply,
    cliffordPolynomialRealize_positionPower_one]

/-- **`∂_g[x^{t+1}] = −B_{t+1} xᵗ`**, `B_ℓ = ℓ` for `ℓ` even, `ℓ − 1 + m` for `ℓ` odd. -/
theorem metricDirac_metricVector_pow (hG : G.PosDef) (t : ℕ) (x : EuclideanPoint m) :
    metricDirac G (fun y => metricVector G y ^ (t + 1)) x =
      -(positionPowerDiracConstant m 0 (t + 1) • metricVector G x ^ t) := by
  have h := congrFun (metricDirac_comp_of_cliffordSmooth hG (F := fun z => ιₘ z ^ (t + 1))
    (cliffordSmooth_ι_pow (t + 1))) x
  simp only [← metricVector_eq_ι] at h
  rw [h, smoothDirac_ι_pow, metricVector_eq_ι]

theorem cliffordSmooth_metricVector_pow (ℓ : ℕ) :
    CliffordSmooth fun y : EuclideanPoint m => metricVector G y ^ ℓ :=
  cliffordSmooth_comp_metricFactor (F := fun z => ιₘ z ^ ℓ) (cliffordSmooth_ι_pow ℓ)

/-- **`[x^{t+1}]∂_g = ∑ₖ ∂ₓₖ[x^{t+1}] eᵏ = −B_{t+1} xᵗ`**, by Hermitian conjugation. -/
theorem sum_smoothPartial_metricVector_pow_mul (hG : G.PosDef) (t : ℕ) (x : EuclideanPoint m) :
    ∑ k, smoothPartial k (fun y => metricVector G y ^ (t + 1)) x * metricDualBasis G k =
      -(positionPowerDiracConstant m 0 (t + 1) • metricVector G x ^ t) := by
  set f := fun y : EuclideanPoint m => metricVector G y ^ (t + 1)
  have hf : CliffordSmooth f := cliffordSmooth_metricVector_pow (t + 1)
  have hconj : ∀ y, cliffordConj (metricVector G y) = -metricVector G y := fun y => by
    rw [metricVector_eq_ι, cliffordConj_ι]
  have hcf : (fun y => cliffordConj (f y)) = ((-1 : ℝ) ^ (t + 1)) • f := funext fun y => by
    simp only [f, Pi.smul_apply, cliffordConj_pow, hconj, neg_pow (metricVector G y),
      Algebra.smul_def, map_pow, map_neg, map_one]
  have hpart : ∀ k, cliffordConj (smoothPartial k f x) =
      ((-1 : ℝ) ^ (t + 1)) • smoothPartial k f x := fun k => by
    have h := congrFun (smoothPartial_comp_linearMap_of_cliffordContDiff k
      (hf.cliffordContDiff 1) cliffordConj) x
    rw [← h, hcf, smoothPartial_real_smul, Pi.smul_apply]
  have hconjDual : ∀ k, cliffordConj (metricDualBasis G k) = -metricDualBasis G k := fun k => by
    rw [metricDualBasis, hconj]
  have hD := metricDirac_metricVector_pow hG t x
  have key : cliffordConj (∑ k, smoothPartial k f x * metricDualBasis G k) =
      cliffordConj (-(positionPowerDiracConstant m 0 (t + 1) • metricVector G x ^ t)) := by
    rw [map_sum]
    simp only [cliffordConj_mul, hconjDual, hpart, neg_mul, mul_smul_comm,
      Finset.sum_neg_distrib, ← Finset.smul_sum]
    rw [show ∑ k, metricDualBasis G k * smoothPartial k f x = metricDirac G f x from rfl, hD,
      map_neg, map_smul, cliffordConj_pow, hconj, neg_pow (metricVector G x),
      show ((-1 : EuclideanCliffordAlgebra m) ^ t * metricVector G x ^ t) =
        ((-1 : ℝ) ^ t) • metricVector G x ^ t by rw [Algebra.smul_def]; simp, pow_succ]
    module
  have := congrArg cliffordConj key
  simpa only [cliffordConj_cliffordConj] using this

/-! ## The wavelets -/

variable (G) in
/-- **The `g`-Clifford–Hermite wavelets** `ψ_t(x) = H_t(x) e^{−‖x‖²/2}`. -/
def metricCliffordHermiteWavelet (t : ℕ) (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  Real.exp (-metricSq G x / 2) • metricCliffordHermite G t x

/-- `ψ_t = ψ_t^{eucl} ∘ B`. -/
theorem metricCliffordHermiteWavelet_eq (hG : G.PosDef) (t : ℕ) (x : EuclideanPoint m) :
    metricCliffordHermiteWavelet G t x = cliffordHermiteWavelet m t (metricFactor G *ᵥ x) := by
  rw [metricCliffordHermiteWavelet, metricCliffordHermite_eq hG, cliffordHermiteWavelet,
    CliffordAnalysis.euclideanNormSq_metricFactor_mulVec hG]

/-- **`ψ_t = (−1)ᵗ ∂_gᵗ e^{−‖x‖²/2}`**. -/
theorem metricCliffordHermiteWavelet_eq_iterate (t : ℕ) (x : EuclideanPoint m) :
    metricCliffordHermiteWavelet G t x =
      ((-1 : ℝ) ^ t) • (metricDirac G)^[t] (metricGaussian G) x := by
  rw [metricCliffordHermiteWavelet, metricCliffordHermite, smul_smul,
    show Real.exp (-metricSq G x / 2) * ((-1) ^ t * Real.exp (metricSq G x / 2)) = (-1) ^ t by
      rw [mul_left_comm, ← Real.exp_add, show -metricSq G x / 2 + metricSq G x / 2 = 0 by ring,
        Real.exp_zero, mul_one]]

/-- **Zero momentum**: `∫ H_t(x) e^{−‖x‖²/2} dx = 0` for `t > 0`. -/
theorem cliffordIntegral_metricCliffordHermiteWavelet (hG : G.PosDef) {t : ℕ} (ht : 0 < t) :
    cliffordIntegral (metricCliffordHermiteWavelet G t) = 0 := by
  have := cliffordIntegral_metricGaussian_smul_pow_mul_metricCliffordHermite hG ht
  simp only [pow_zero, one_mul] at this
  exact this

/-- **The vanishing moments** `∫ xˡ ψ_t(x) dx = 0`, `ℓ = 0, 1, …, t − 1`. -/
theorem cliffordIntegral_pow_mul_metricCliffordHermiteWavelet (hG : G.PosDef) {ℓ t : ℕ}
    (h : ℓ < t) :
    cliffordIntegral (fun x => metricVector G x ^ ℓ * metricCliffordHermiteWavelet G t x) = 0 := by
  have := cliffordIntegral_metricGaussian_smul_pow_mul_metricCliffordHermite hG h
  simp only [metricCliffordHermiteWavelet, mul_smul_comm]
  exact this

/-! ## The Hermite polynomials on the real line -/

/-- **`H_ℓ(−t) = (−1)^ℓ H_ℓ(t)`** for the Hermite polynomials `H_ℓ` on the real line. -/
theorem aeval_neg_hermite (n : ℕ) (t : ℝ) :
    Polynomial.aeval (-t) (Polynomial.hermite n) =
      (-1) ^ n * Polynomial.aeval t (Polynomial.hermite n) := by
  simp only [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases Nat.even_or_odd (n + k) with h | h
  · have hk : (-1 : ℝ) ^ k = (-1) ^ n := by
      have h1 : (-1 : ℝ) ^ (n + k) = 1 := h.neg_one_pow
      have h2 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      calc (-1 : ℝ) ^ k = (-1) ^ n * ((-1) ^ n * (-1) ^ k) := by rw [← mul_assoc, ← sq, h2, one_mul]
        _ = (-1) ^ n := by rw [← pow_add, h1, mul_one]
    rw [neg_pow, hk, zsmul_eq_mul, zsmul_eq_mul]
    ring
  · rw [Polynomial.coeff_hermite_of_odd_add h]
    simp

end CliffordAnalysis

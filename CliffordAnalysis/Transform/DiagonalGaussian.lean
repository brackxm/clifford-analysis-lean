/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.LiftedCliffordHermite

/-!
# The diagonal Gaussian `exp(−½ ∑ wᵢ xᵢ²)` and its Clifford–Hermite calculus

For a weight vector `w : Fin n → ℝ` the **diagonal Gaussian** `γ_w(x) = exp(−½ ∑ wᵢ xᵢ²)` (`diagGaussian`) is the
weight of [BDeSS03c]: `w = a` on the first block of `ℝ^{p+q}` and `b` on the second gives
`exp(−½a|x|²) exp(−½b|y|²)`.  With the weighted position operator `W_w = ∑ wᵢ eᵢ xᵢ` (`diagPosition`):

* `smoothDirac_diagGaussian_smul_realize` — `∂(γ_w P) = γ_w (∂P − W_w P)` for every Clifford polynomial `P`;
* `iterate_neg_smoothDirac_diagGaussian_smul` — **the Rodrigues formula** `(−∂)ˢ(γ_w P) = γ_w (W_w − ∂)ˢ P`;
* `integrable_eval_mul_diagGaussian` — for `wᵢ > 0` a polynomial times `γ_w` is integrable;
* `diagInner` — the weighted pairing `⟨P, Q⟩_w = ∫ γ_w P̄ Q`, Clifford-valued, conjugate symmetric and
  real-bilinear;
* `diagInner_blockDirac_sub` — **the block adjointness**: for a block `S` of coordinates,
  `⟨(∂_S − W_{w,S}) P, Q⟩_w = ⟨P, ∂_S Q⟩_w`, `W_{w,S} = ∑_{i∈S} wᵢ eᵢ xᵢ`; one integration by parts per coordinate;
* `analyticAt_diagGaussian` — `γ_w` is real analytic.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff
open MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The weight -/

/-- The quadratic form `∑ wᵢ xᵢ²`. -/
def diagQuad (w : Fin n → ℝ) (x : EuclideanPoint n) : ℝ := ∑ i, w i * x i ^ 2

/-- **The diagonal Gaussian** `γ_w(x) = exp(−½ ∑ wᵢ xᵢ²)`. -/
def diagGaussian (w : Fin n → ℝ) (x : EuclideanPoint n) : ℝ := Real.exp (-diagQuad w x / 2)

theorem diagGaussian_pos (w : Fin n → ℝ) (x : EuclideanPoint n) : 0 < diagGaussian w x := Real.exp_pos _

/-- For the constant weight `1` the diagonal Gaussian is `e^{−|x|²/2}`. -/
theorem diagGaussian_one (x : EuclideanPoint n) : diagGaussian (fun _ => 1) x = gaussian x := by
  simp [diagGaussian, diagQuad, gaussian, euclideanNormSq]

/-- For a constant weight `a` the diagonal Gaussian is `e^{−a|x|²/2}`. -/
theorem diagGaussian_const (a : ℝ) (x : EuclideanPoint n) :
    diagGaussian (fun _ => a) x = Real.exp (-(a * euclideanNormSq x) / 2) := by
  simp [diagGaussian, diagQuad, euclideanNormSq, Finset.mul_sum]

theorem diagGaussian_eq_prod (w : Fin n → ℝ) (x : EuclideanPoint n) :
    diagGaussian w x = ∏ i, Real.exp (-(w i * x i ^ 2) / 2) := by
  rw [diagGaussian, diagQuad, ← Real.exp_sum]
  congr 1
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem contDiff_diagQuad (w : Fin n → ℝ) {k : WithTop ℕ∞} : ContDiff ℝ k (diagQuad w) := by
  unfold diagQuad
  exact ContDiff.sum fun i _ => contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i).pow 2)

theorem contDiff_diagGaussian (w : Fin n → ℝ) : ContDiff ℝ ∞ (diagGaussian w) := by
  unfold diagGaussian
  exact Real.contDiff_exp.comp (((contDiff_diagQuad w).neg).div_const 2)

theorem analyticAt_diagGaussian (w : Fin n → ℝ) (y : EuclideanPoint n) :
    AnalyticAt ℝ (diagGaussian w) y := by
  unfold diagGaussian diagQuad
  refine analyticAt_rexp.comp (((Finset.analyticAt_fun_sum _ fun i _ => ?_).neg).div analyticAt_const two_ne_zero)
  exact analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).analyticAt y |>.pow 2)

/-- `∂ᵢ ∑ wⱼ xⱼ² = 2wᵢxᵢ` along the coordinate line. -/
theorem hasDerivAt_diagQuad_update (w : Fin n → ℝ) (x : EuclideanPoint n) (i : Fin n) :
    HasDerivAt (fun t : ℝ => diagQuad w (Function.update x i t)) (2 * w i * x i) (x i) := by
  classical
  have hfun : (fun t : ℝ => diagQuad w (Function.update x i t)) =
      fun t => w i * t ^ 2 + ∑ j ∈ Finset.univ \ {i}, w j * x j ^ 2 := by
    funext t
    rw [diagQuad]
    have hupd : (fun j => w j * Function.update x i t j ^ 2) =
        Function.update (fun j => w j * x j ^ 2) i (w i * t ^ 2) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [show (∑ j, w j * Function.update x i t j ^ 2) = ∑ j, Function.update (fun j => w j * x j ^ 2) i
      (w i * t ^ 2) j from congrArg (fun g => ∑ j, g j) hupd, Finset.sum_update_of_mem (Finset.mem_univ i)]
  rw [hfun]
  exact (HasDerivAt.add_const (∑ j ∈ Finset.univ \ {i}, w j * x j ^ 2)
    ((hasDerivAt_pow 2 (x i)).const_mul (w i))).congr_deriv (by ring)

/-- `∂ᵢ γ_w = −wᵢ xᵢ γ_w` along the coordinate line. -/
theorem hasDerivAt_diagGaussian_update (w : Fin n → ℝ) (x : EuclideanPoint n) (i : Fin n) :
    HasDerivAt (fun t : ℝ => diagGaussian w (Function.update x i t)) (-(w i * x i) * diagGaussian w x) (x i) := by
  have h := (((hasDerivAt_diagQuad_update w x i).neg).div_const 2).exp
  convert h using 1
  · funext t; rfl
  · simp only [Pi.neg_apply, Function.update_eq_self, diagGaussian]
    ring

theorem cliffordCoordinates_diagGaussian_smul_one (w : Fin n → ℝ) :
    cliffordCoordinates (fun y : EuclideanPoint n => diagGaussian w y • (1 : EuclideanCliffordAlgebra n)) =
      fun y => diagGaussian w y • euclideanCliffordCoordinateEquiv n 1 := by
  funext y
  simp [cliffordCoordinates_apply, map_smul]

theorem differentiableAt_cliffordCoordinates_diagGaussian (w : Fin n → ℝ) (x : EuclideanPoint n) :
    DifferentiableAt ℝ (cliffordCoordinates
      (fun y : EuclideanPoint n => diagGaussian w y • (1 : EuclideanCliffordAlgebra n))) x := by
  rw [cliffordCoordinates_diagGaussian_smul_one]
  exact (((contDiff_diagGaussian w).differentiable (by simp)) x).smul_const _

/-- **The product rule at the diagonal Gaussian**: `∂ᵢ (γ_w f) = −wᵢxᵢ γ_w f + γ_w ∂ᵢ f`. -/
theorem smoothPartial_diagGaussian_smul (w : Fin n → ℝ) (i : Fin n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothPartial i (fun y => diagGaussian w y • f y) x =
      (-(w i * x i) * diagGaussian w x) • f x + diagGaussian w x • smoothPartial i f x := by
  have hmul : (fun y => diagGaussian w y • f y) =
      fun y => (diagGaussian w y • (1 : EuclideanCliffordAlgebra n)) * f y := by
    funext y; rw [smul_mul_assoc, one_mul]
  have hG : smoothPartial i
      (fun y : EuclideanPoint n => diagGaussian w y • (1 : EuclideanCliffordAlgebra n)) x =
        (-(w i * x i) * diagGaussian w x) • (1 : EuclideanCliffordAlgebra n) := by
    have h := smoothPartial_sum_smul_apply (ι := Unit) i x (fun _ => diagGaussian w)
      (fun _ => -(w i * x i) * diagGaussian w x) (fun _ => (1 : EuclideanCliffordAlgebra n))
      (fun _ => hasDerivAt_diagGaussian_update w x i)
    simpa using h
  rw [hmul, smoothPartial_mul_apply i (differentiableAt_cliffordCoordinates_diagGaussian w x) hf, hG,
    smul_mul_assoc, one_mul, smul_mul_assoc, one_mul]

/-! ## The weighted position operator -/

/-- The weighted position operator of a block `S`, `W_{w,S} = ∑_{i∈S} wᵢ eᵢ xᵢ`. -/
def diagBlockPosition (w : Fin n → ℝ) (S : Finset (Fin n)) : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  ∑ i ∈ S, w i • polynomialPositionTermLinearMap i

/-- The weighted position operator `W_w = ∑ wᵢ eᵢ xᵢ`. -/
def diagPosition (w : Fin n → ℝ) : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  diagBlockPosition w Finset.univ

/-- The vector `∑_{i∈S} wᵢ xᵢ eᵢ`. -/
def diagBlockVec (w : Fin n → ℝ) (S : Finset (Fin n)) (x : EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  ∑ i ∈ S, (w i * x i) • euclideanCliffordGenerator i

theorem cliffordPolynomialRealize_polynomialPositionTermLinearMap (i : Fin n) (F : CliffordPolynomial n)
    (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (polynomialPositionTermLinearMap i F) x =
      euclideanCliffordGenerator i * (x i • cliffordPolynomialRealize n F x) := by
  have h : polynomialPositionTermLinearMap i F =
      euclideanCliffordGenerator i • polynomialCoordinateMultiplication i F := by
    simp [polynomialPositionTermLinearMap, leftCliffordMulRealLinear]
  rw [h, cliffordPolynomialRealize_clifford_smul, Pi.smul_apply, smul_eq_mul,
    cliffordPolynomialRealize_polynomialCoordinateMultiplication]

theorem cliffordPolynomialRealize_diagBlockPosition (w : Fin n → ℝ) (S : Finset (Fin n)) (F : CliffordPolynomial n)
    (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (diagBlockPosition w S F) x =
      diagBlockVec w S x * cliffordPolynomialRealize n F x := by
  rw [diagBlockPosition, LinearMap.sum_apply, map_sum, Finset.sum_apply, diagBlockVec, Finset.sum_mul]
  simp only [LinearMap.smul_apply, map_smul, Pi.smul_apply, cliffordPolynomialRealize_polynomialPositionTermLinearMap]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_smul, smul_mul_assoc]

/-- For the constant weight `a` on a block, `W_{a,S} = a X_S`. -/
theorem diagBlockPosition_const_eq (w : Fin n → ℝ) (S : Finset (Fin n)) {a : ℝ} (hw : ∀ i ∈ S, w i = a) :
    diagBlockPosition w S = a • blockPosition S := by
  rw [diagBlockPosition, blockPosition, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [hw i hi]

/-- `∂(γ_w f) = γ_w (∂f − W_w f)` wherever `f` is differentiable. -/
theorem smoothDirac_diagGaussian_smul (w : Fin n → ℝ) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothDirac (fun y => diagGaussian w y • f y) x =
      diagGaussian w x • (smoothDirac f x - diagBlockVec w Finset.univ x * f x) := by
  simp only [smoothDirac, smoothPartial_diagGaussian_smul w _ hf, smul_add, Finset.sum_add_distrib, diagBlockVec,
    Finset.sum_mul, smul_sub, Finset.smul_sum, euclideanCliffordGenerator]
  rw [sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
  congr 1
  all_goals refine Finset.sum_congr rfl fun i _ => ?_
  · exact smul_comm _ _ _
  · rw [smul_eq_mul, mul_smul_comm, smul_mul_assoc, smul_smul, ← neg_smul]
    congr 1
    ring

/-- **`∂(γ_w P) = γ_w (∂P − W_w P)`** for a Clifford polynomial `P`. -/
theorem smoothDirac_diagGaussian_smul_realize (w : Fin n → ℝ) (P : CliffordPolynomial n) :
    smoothDirac (fun y => diagGaussian w y • cliffordPolynomialRealize n P y) =
      fun y => diagGaussian w y • cliffordPolynomialRealize n (polynomialDirac P - diagPosition w P) y := by
  funext x
  rw [smoothDirac_diagGaussian_smul w ((cliffordPolynomialRealize_smooth P).differentiable_cliffordCoordinates x),
    smoothDirac_cliffordPolynomialRealize, map_sub, Pi.sub_apply, diagPosition,
    cliffordPolynomialRealize_diagBlockPosition]

/-- The weighted Clifford–Hermite step `W_w − ∂`. -/
def diagHermiteStep (w : Fin n → ℝ) : Module.End ℝ (CliffordPolynomial n) :=
  diagPosition w - polynomialDiracLinearMap

theorem diagHermiteStep_apply (w : Fin n → ℝ) (P : CliffordPolynomial n) :
    diagHermiteStep w P = diagPosition w P - polynomialDirac P := by
  simp [diagHermiteStep, polynomialDiracLinearMap_apply]

/-- **The Rodrigues formula** `(−∂)ˢ(γ_w P) = γ_w (W_w − ∂)ˢ P`. -/
theorem iterate_neg_smoothDirac_diagGaussian_smul (w : Fin n → ℝ) (P : CliffordPolynomial n) (s : ℕ) :
    (fun h => -smoothDirac h)^[s] (fun y => diagGaussian w y • cliffordPolynomialRealize n P y) =
      fun y => diagGaussian w y • cliffordPolynomialRealize n ((diagHermiteStep w ^ s) P) y := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, smoothDirac_diagGaussian_smul_realize, pow_succ', mul_apply_eq_comp,
      diagHermiteStep_apply]
    funext y
    simp only [Pi.neg_apply, map_sub, Pi.sub_apply, smul_sub, neg_sub]

/-! ## Integrability -/

/-- `tᵏ e^{−ct²/2}` is integrable on `ℝ` for `c > 0`. -/
theorem integrable_pow_mul_exp_neg_mul_sq_div_two {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable fun t : ℝ => t ^ k * Real.exp (-(c * t ^ 2) / 2) := by
  have hk : (-1 : ℝ) < k := by
    have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    linarith
  refine (integrable_rpow_mul_exp_neg_mul_sq (b := c / 2) (by positivity) hk).congr
    (Filter.Eventually.of_forall fun t => ?_)
  simp only [Real.rpow_natCast]
  congr 2
  ring

theorem integrable_prod_pow_mul_diagGaussian {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (α : Fin n → ℕ) :
    Integrable fun x : EuclideanPoint n => (∏ i, x i ^ α i) * diagGaussian w x := by
  have h := Integrable.fintype_prod (μ := fun _ : Fin n => (volume : Measure ℝ))
    (f := fun i (t : ℝ) => t ^ α i * Real.exp (-(w i * t ^ 2) / 2))
    (fun i => integrable_pow_mul_exp_neg_mul_sq_div_two (hw i) (α i))
  rw [← volume_pi] at h
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [diagGaussian_eq_prod, ← Finset.prod_mul_distrib]

/-- **A polynomial times the diagonal Gaussian is integrable on `ℝⁿ`**, `wᵢ > 0`. -/
theorem integrable_eval_mul_diagGaussian {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (p : MvPolynomial (Fin n) ℝ) :
    Integrable fun x : EuclideanPoint n => MvPolynomial.eval x p * diagGaussian w x := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
      refine ((integrable_prod_pow_mul_diagGaussian hw u).const_mul a).congr
        (Filter.Eventually.of_forall fun x => ?_)
      simp only [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero (x i))]
      ring
  | add p q hp hq =>
      refine (hp.add hq).congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply, map_add, add_mul]

/-- The coordinate integrand `γ_w · r · P̄ c Q` of the weighted pairing. -/
def diagTerm (w : Fin n → ℝ) (r : MvPolynomial (Fin n) ℝ) (P : CliffordPolynomial n)
    (c : EuclideanCliffordAlgebra n) (Q : CliffordPolynomial n) :
    EuclideanPoint n → EuclideanCliffordCoordinates n :=
  fun x => euclideanCliffordCoordinateEquiv n (diagGaussian w x • (MvPolynomial.eval x r •
    (cliffordConj (cliffordPolynomialRealize n P x) * c * cliffordPolynomialRealize n Q x)))

theorem integrable_diagTerm {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (r : MvPolynomial (Fin n) ℝ)
    (P : CliffordPolynomial n) (c : EuclideanCliffordAlgebra n) (Q : CliffordPolynomial n) :
    Integrable (diagTerm w r P c Q) := by
  set p := cliffordPolynomialCoordinate n P
  set q := cliffordPolynomialCoordinate n Q
  set b := euclideanCliffordBasis n
  have hexp : diagTerm w r P c Q = fun x => ∑ s, ∑ t,
      (MvPolynomial.eval x (r * p s * q t) * diagGaussian w x) •
        euclideanCliffordCoordinateEquiv n (cliffordConj (b s) * c * b t) := by
    funext x
    simp only [diagTerm, cliffordPolynomialRealize_eq_sum, map_sum, map_smul, Finset.sum_mul,
      Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul, map_mul, p, q, b]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    congr 1
    ring
  rw [hexp]
  exact integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ =>
    (integrable_eval_mul_diagGaussian hw _).smul_const _

/-! ## The weighted pairing -/

/-- **The weighted pairing** `⟨P, Q⟩_w = ∫ γ_w P̄ Q`, Clifford-valued. -/
def diagInner (w : Fin n → ℝ) (P Q : CliffordPolynomial n) : EuclideanCliffordAlgebra n :=
  cliffordIntegral fun x => diagGaussian w x •
    (cliffordConj (cliffordPolynomialRealize n P x) * cliffordPolynomialRealize n Q x)

theorem diagInner_eq (w : Fin n → ℝ) (P Q : CliffordPolynomial n) :
    diagInner w P Q = (euclideanCliffordCoordinateEquiv n).symm (∫ x, diagTerm w 1 P 1 Q x) := by
  simp [diagInner, cliffordIntegral, diagTerm]

/-- **Conjugate symmetry**: `⟨P, Q⟩_w‾ = ⟨Q, P⟩_w`. -/
theorem cliffordConj_diagInner (w : Fin n → ℝ) (P Q : CliffordPolynomial n) :
    cliffordConj (diagInner w P Q) = diagInner w Q P := by
  rw [diagInner, cliffordConj_cliffordIntegral, diagInner]
  congr 1
  funext x
  rw [map_smul, cliffordConj_mul, cliffordConj_cliffordConj]

variable {w : Fin n → ℝ}

theorem diagInner_add_right (hw : ∀ i, 0 < w i) (P Q₁ Q₂ : CliffordPolynomial n) :
    diagInner w P (Q₁ + Q₂) = diagInner w P Q₁ + diagInner w P Q₂ := by
  simp only [diagInner_eq, ← map_add]
  rw [← integral_add (integrable_diagTerm hw _ _ _ _) (integrable_diagTerm hw _ _ _ _)]
  congr 2
  funext x
  simp [diagTerm, map_add, mul_add, smul_add]

theorem diagInner_smul_right (P Q : CliffordPolynomial n) (c : ℝ) :
    diagInner w P (c • Q) = c • diagInner w P Q := by
  simp only [diagInner_eq, ← map_smul]
  rw [← integral_smul]
  congr 2
  funext x
  simp only [diagTerm, map_smul, Pi.smul_apply, mul_smul_comm, smul_comm c]

theorem diagInner_neg_right (P Q : CliffordPolynomial n) : diagInner w P (-Q) = -diagInner w P Q := by
  rw [← neg_one_smul ℝ Q, diagInner_smul_right, neg_one_smul]

theorem diagInner_sub_right (hw : ∀ i, 0 < w i) (P Q₁ Q₂ : CliffordPolynomial n) :
    diagInner w P (Q₁ - Q₂) = diagInner w P Q₁ - diagInner w P Q₂ := by
  rw [sub_eq_add_neg, diagInner_add_right hw, diagInner_neg_right, ← sub_eq_add_neg]

theorem diagInner_zero_right (P : CliffordPolynomial n) : diagInner w P 0 = 0 := by
  simpa using diagInner_smul_right (w := w) P 0 0

theorem diagInner_smul_left (P Q : CliffordPolynomial n) (c : ℝ) :
    diagInner w (c • P) Q = c • diagInner w P Q := by
  rw [← cliffordConj_diagInner w Q, diagInner_smul_right, map_smul, cliffordConj_diagInner]

theorem diagInner_add_left (hw : ∀ i, 0 < w i) (P₁ P₂ Q : CliffordPolynomial n) :
    diagInner w (P₁ + P₂) Q = diagInner w P₁ Q + diagInner w P₂ Q := by
  rw [← cliffordConj_diagInner w Q, diagInner_add_right hw, map_add, cliffordConj_diagInner,
    cliffordConj_diagInner]

theorem diagInner_neg_left (P Q : CliffordPolynomial n) : diagInner w (-P) Q = -diagInner w P Q := by
  rw [← neg_one_smul ℝ P, diagInner_smul_left, neg_one_smul]

theorem diagInner_sub_left (hw : ∀ i, 0 < w i) (P₁ P₂ Q : CliffordPolynomial n) :
    diagInner w (P₁ - P₂) Q = diagInner w P₁ Q - diagInner w P₂ Q := by
  rw [sub_eq_add_neg, diagInner_add_left hw, diagInner_neg_left, ← sub_eq_add_neg]

theorem diagInner_zero_left (Q : CliffordPolynomial n) : diagInner w 0 Q = 0 := by
  simpa using diagInner_smul_left (w := w) 0 Q 0

theorem diagInner_sum_right (hw : ∀ i, 0 < w i) {ι : Type*} (t : Finset ι) (P : CliffordPolynomial n)
    (Q : ι → CliffordPolynomial n) : diagInner w P (∑ i ∈ t, Q i) = ∑ i ∈ t, diagInner w P (Q i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [diagInner_zero_right]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, diagInner_add_right hw, ih]

theorem diagInner_sum_left (hw : ∀ i, 0 < w i) {ι : Type*} (t : Finset ι) (P : ι → CliffordPolynomial n)
    (Q : CliffordPolynomial n) : diagInner w (∑ i ∈ t, P i) Q = ∑ i ∈ t, diagInner w (P i) Q := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [diagInner_zero_left]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, diagInner_add_left hw, ih]

/-! ## Integration by parts -/

/-- **Integration by parts against the diagonal Gaussian**, in the `i`-th coordinate:
`∫ γ_w (∂ᵢP)‾ eᵢ Q = −∫ γ_w P̄ eᵢ (∂ᵢQ − wᵢxᵢ Q)`. -/
theorem integral_diagTerm_partial (hw : ∀ i, 0 < w i) (i : Fin n) (P Q : CliffordPolynomial n) :
    ∫ x, diagTerm w 1 (polynomialPartialDerivative i P) (euclideanCliffordGenerator i) Q x =
      -((∫ x, diagTerm w 1 P (euclideanCliffordGenerator i) (polynomialPartialDerivative i Q) x) -
        w i • ∫ x, diagTerm w (MvPolynomial.X i) P (euclideanCliffordGenerator i) Q x) := by
  set RP := cliffordPolynomialRealize n P
  set RQ := cliffordPolynomialRealize n Q
  set f : EuclideanPoint n → EuclideanCliffordCoordinates n := cliffordCoordinates RP
  set g : EuclideanPoint n → EuclideanCliffordCoordinates n :=
    cliffordCoordinates fun x => diagGaussian w x • RQ x
  have hP := cliffordPolynomialRealize_smooth P
  have hQ := cliffordPolynomialRealize_smooth Q
  have hfd : Differentiable ℝ f := hP.differentiable_cliffordCoordinates
  have hgeq : g = fun x => diagGaussian w x • cliffordCoordinates RQ x := by
    funext x
    simp [g, map_smul]
  have hgd : Differentiable ℝ g := by
    rw [hgeq]
    exact ((contDiff_diagGaussian w).differentiable (by simp)).smul hQ.differentiable_cliffordCoordinates
  have hf' : ∀ x, fderiv ℝ f x (standardBasisVector i) =
      euclideanCliffordCoordinateEquiv n
        (cliffordPolynomialRealize n (polynomialPartialDerivative i P) x) := by
    intro x
    rw [← cliffordCoordinates_smoothPartial_apply i RP x (hfd x), smoothPartial_cliffordPolynomialRealize]
    rfl
  have hg' : ∀ x, fderiv ℝ g x (standardBasisVector i) =
      euclideanCliffordCoordinateEquiv n ((-(w i * x i) * diagGaussian w x) • RQ x +
        diagGaussian w x • cliffordPolynomialRealize n (polynomialPartialDerivative i Q) x) := by
    intro x
    rw [← cliffordCoordinates_smoothPartial_apply i _ x (hgd x), cliffordCoordinates_apply,
      smoothPartial_diagGaussian_smul w i (hQ.differentiable_cliffordCoordinates x),
      smoothPartial_cliffordPolynomialRealize]
  have hBfg' : (fun x => conjGeneratorForm i (f x) (fderiv ℝ g x (standardBasisVector i))) =
      fun x => diagTerm w 1 P (euclideanCliffordGenerator i) (polynomialPartialDerivative i Q) x -
        w i • diagTerm w (MvPolynomial.X i) P (euclideanCliffordGenerator i) Q x := by
    funext x
    rw [hg']
    simp only [f, cliffordCoordinates_apply, conjGeneratorForm_apply, diagTerm, RP, RQ, ← map_sub, ← map_smul,
      map_one, MvPolynomial.eval_X, one_smul]
    congr 1
    rw [mul_add, mul_smul_comm, mul_smul_comm, smul_smul, smul_smul]
    rw [neg_mul, neg_smul, ← sub_eq_neg_add]
    congr 1
    congr 1
    ring
  have hBf'g : (fun x => conjGeneratorForm i (fderiv ℝ f x (standardBasisVector i)) (g x)) =
      diagTerm w 1 (polynomialPartialDerivative i P) (euclideanCliffordGenerator i) Q := by
    funext x
    rw [hf']
    simp only [g, cliffordCoordinates_apply, conjGeneratorForm_apply, diagTerm, RQ, map_one,
      one_smul, mul_smul_comm]
  have hBfg : (fun x => conjGeneratorForm i (f x) (g x)) = diagTerm w 1 P (euclideanCliffordGenerator i) Q := by
    funext x
    simp only [f, g, cliffordCoordinates_apply, conjGeneratorForm_apply, diagTerm, RP, RQ,
      map_one, one_smul, mul_smul_comm]
  have hint2 : Integrable (fun x => w i • diagTerm w (MvPolynomial.X i) P (euclideanCliffordGenerator i) Q x) :=
    (integrable_diagTerm hw _ _ _ _).smul (w i)
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := volume)
    (f := f) (g := g) (v := standardBasisVector i) (B := conjGeneratorForm i)
    (by rw [hBf'g]; exact integrable_diagTerm hw _ _ _ _)
    (by rw [hBfg']; exact (integrable_diagTerm hw _ _ _ _).sub hint2)
    (by rw [hBfg]; exact integrable_diagTerm hw _ _ _ _)
    (fun x _ => hfd x) (fun x _ => hgd x)
  calc ∫ x, diagTerm w 1 (polynomialPartialDerivative i P) (euclideanCliffordGenerator i) Q x
      = ∫ x, conjGeneratorForm i (fderiv ℝ f x (standardBasisVector i)) (g x) := by
        simp only [hBf'g]
    _ = -∫ x, conjGeneratorForm i (f x) (fderiv ℝ g x (standardBasisVector i)) := by
        rw [h, neg_neg]
    _ = _ := by
        simp only [hBfg']
        rw [integral_sub (integrable_diagTerm hw _ _ _ _) hint2, integral_smul]

/-- Conjugating `(∂_S − W_{w,S}) P` pointwise, one coordinate at a time. -/
theorem cliffordConj_realize_blockDirac_sub (w : Fin n → ℝ) (S : Finset (Fin n)) (P : CliffordPolynomial n)
    (x : EuclideanPoint n) :
    cliffordConj (cliffordPolynomialRealize n (blockDirac S P - diagBlockPosition w S P) x) =
      ∑ i ∈ S, (-(cliffordConj (cliffordPolynomialRealize n (polynomialPartialDerivative i P) x) *
          euclideanCliffordGenerator i) +
        (w i * x i) • (cliffordConj (cliffordPolynomialRealize n P x) * euclideanCliffordGenerator i)) := by
  rw [map_sub, Pi.sub_apply, cliffordPolynomialRealize_diagBlockPosition, blockDirac_apply, map_sum,
    Finset.sum_apply, diagBlockVec, Finset.sum_mul, ← Finset.sum_sub_distrib, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cliffordPolynomialRealize_clifford_smul, Pi.smul_apply, smul_eq_mul, map_sub, cliffordConj_mul,
    smul_mul_assoc, map_smul, cliffordConj_mul]
  simp only [euclideanCliffordGenerator, cliffordConj_ι, mul_neg, sub_eq_add_neg, smul_neg, neg_neg]

/-- **The block adjointness** `⟨(∂_S − W_{w,S}) P, Q⟩_w = ⟨P, ∂_S Q⟩_w`, `wᵢ > 0`. -/
theorem diagInner_blockDirac_sub (hw : ∀ i, 0 < w i) (S : Finset (Fin n)) (P Q : CliffordPolynomial n) :
    diagInner w (blockDirac S P - diagBlockPosition w S P) Q = diagInner w P (blockDirac S Q) := by
  have hL : diagTerm w 1 (blockDirac S P - diagBlockPosition w S P) 1 Q =
      fun x => ∑ i ∈ S, (-diagTerm w 1 (polynomialPartialDerivative i P) (euclideanCliffordGenerator i) Q x +
        w i • diagTerm w (MvPolynomial.X i) P (euclideanCliffordGenerator i) Q x) := by
    funext x
    simp only [diagTerm, cliffordConj_realize_blockDirac_sub, map_one, MvPolynomial.eval_X, one_smul, mul_one,
      Finset.sum_mul, add_mul, neg_mul, smul_mul_assoc, Finset.smul_sum, smul_add, smul_neg, map_sum, map_add,
      map_neg, map_smul, smul_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    ring
  have hR : diagTerm w 1 P 1 (blockDirac S Q) =
      fun x => ∑ i ∈ S, diagTerm w 1 P (euclideanCliffordGenerator i) (polynomialPartialDerivative i Q) x := by
    funext x
    simp only [diagTerm, blockDirac_apply, map_sum, Finset.sum_apply, cliffordPolynomialRealize_clifford_smul,
      Pi.smul_apply, smul_eq_mul, map_one, one_smul, mul_one, Finset.mul_sum, Finset.smul_sum, mul_assoc]
  rw [diagInner_eq, diagInner_eq, hL, hR]
  congr 1
  dsimp only
  rw [integral_finsetSum (f := fun i x => -diagTerm w 1 (polynomialPartialDerivative i P)
      (euclideanCliffordGenerator i) Q x + w i • diagTerm w (MvPolynomial.X i) P (euclideanCliffordGenerator i) Q x)
      _ fun i _ => ((integrable_diagTerm hw _ _ _ _).neg.add ((integrable_diagTerm hw _ _ _ _).smul (w i))),
    integral_finsetSum (f := fun i x => diagTerm w 1 P (euclideanCliffordGenerator i)
      (polynomialPartialDerivative i Q) x) _ fun i _ => integrable_diagTerm hw _ _ _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hA : Integrable fun x => -diagTerm w 1 (polynomialPartialDerivative i P) (euclideanCliffordGenerator i) Q x :=
    (integrable_diagTerm hw _ _ _ _).neg
  have hB : Integrable fun x => w i • diagTerm w (MvPolynomial.X i) P (euclideanCliffordGenerator i) Q x :=
    (integrable_diagTerm hw _ _ _ _).smul (w i)
  rw [integral_add hA hB, integral_neg, integral_smul, integral_diagTerm_partial hw]
  abel

/-- **The adjointness** `⟨(∂ − W_w) P, Q⟩_w = ⟨P, ∂ Q⟩_w`. -/
theorem diagInner_dirac_sub (hw : ∀ i, 0 < w i) (P Q : CliffordPolynomial n) :
    diagInner w (polynomialDirac P - diagPosition w P) Q = diagInner w P (polynomialDirac Q) := by
  have h := diagInner_blockDirac_sub hw Finset.univ P Q
  rwa [blockDirac_univ, blockDirac_univ] at h

/-- `⟨(W_w − ∂)ˢ P, Q⟩_w = (−1)ˢ ⟨P, ∂ˢ Q⟩_w`. -/
theorem diagInner_diagHermiteStep_pow (hw : ∀ i, 0 < w i) (s : ℕ) (P Q : CliffordPolynomial n) :
    diagInner w ((diagHermiteStep w ^ s) P) Q = (-1 : ℝ) ^ s • diagInner w P ((polynomialDiracLinearMap ^ s) Q) := by
  induction s generalizing Q with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', mul_apply_eq_comp, diagHermiteStep_apply, ← neg_sub, diagInner_neg_left,
      diagInner_dirac_sub hw, ih, pow_succ (-1 : ℝ), pow_succ (polynomialDiracLinearMap (n := n)),
      mul_apply_eq_comp, polynomialDiracLinearMap_apply, mul_neg_one, neg_smul]

end CliffordAnalysis

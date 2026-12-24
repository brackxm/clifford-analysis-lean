/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordHermiteGaussianSquare
public import ClassicalAnalysis.SpecialFunctions.GeneralizedJacobiWeight

/-!
# The Clifford–Gegenbauer polynomials of `D_α = 2(α + 1)x − (1 − |x|²)∂ₓ` and the CK extension of
`(1 − |x|²)^α Pₖ`

[DBPS14, pp. 3–4] puts `D_α = 2(α + 1)x − (1 − |x|²)∂ₓ` and
`C^{(α)}_{n,m}(Pₖ) = D_α D_{α+1} ⋯ D_{α+n−1} Pₖ`; `D_α` is `−` the operator of [DSS92]
(`cliffordGegenbauerStep`), so `C^{(α)}_{n,m}(Pₖ) = (−1)ⁿ C^α_n(Pₖ)` (`cliffordGegenbauerBall`).
Here:

* `realize_neg_cliffordGegenbauerStep` — `D_α f = 2(α + 1) x f − (1 − |x|²) ∂ₓ f`;
* `cliffordGegenbauerBall_eq_aeval` — `C^{(α)}_{n,m}(Pₖ) = C^{(α)}_{n,m,k}(x) Pₖ`, a real polynomial
  of degree at most `n` in the vector variable [DBPS14, p. 3];
* `realize_cliffordGegenbauerBall_two_mul`, `realize_cliffordGegenbauerBall_two_mul_add_one` —
  **[DBPS14, (3)]**: `C^{(α)}_{2n,m,k}(x) = 2^{2n} n! (α + n + 1)_n P_n^{(k+m/2−1, α)}(1 − 2|x|²)`,
  `C^{(α)}_{2n+1,m,k}(x) = 2^{2n+1} n! (α + n + 1)_{n+1} x P_n^{(k+m/2, α)}(1 − 2|x|²)`;
* `ckGenerated_ballGegenbauerWeight_smul` — on the unit ball
  `(−∂ₓ)ⁿ((1 − |x|²)^α Pₖ) = (1 − |x|²)^{α−n} C^{(α−n)}_{n,m}(Pₖ)`;
* `exists_isNormalCKExtension_ballGegenbauerWeight` — **[DBPS14, (5)]**: `(1 − |x|²)^α Pₖ` has a
  CK extension on an `x₀`-normal neighbourhood of the unit ball, and near each `(0, x)` it is
  `∑ₙ x₀ⁿ/n! (1 − |x|²)^{α−n} C^{(α−n)}_{n,m}(Pₖ)(x)`, in coordinates.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Finset Polynomial
open scoped ContDiff Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝔈" => euclideanCliffordCoordinateEquiv m

/-! ## The polynomials `C^{(α)}_{n,m}(Pₖ)` -/

/-- **`D_α f = 2(α + 1) x f − (1 − |x|²) ∂ₓ f`** [DBPS14, p. 3], realized: the paper's `D_α` is
`−cliffordGegenbauerStep α`. -/
theorem realize_neg_cliffordGegenbauerStep (α : ℝ) (f : CliffordPolynomial m)
    (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (-cliffordGegenbauerStep α f) x =
      (2 * (α + 1)) • (ιₘ x * cliffordPolynomialRealize m f x) -
        (1 - euclideanNormSq x) • cliffordPolynomialRealize m (polynomialDirac f) x := by
  rw [cliffordGegenbauerStep_apply]
  simp only [map_neg, map_add, map_smul, Pi.neg_apply, Pi.add_apply, Pi.smul_apply,
    cliffordPolynomialRealize_polynomialPosition, smoothPosition]
  rw [← mul_assoc, ι_mul_ι_self x, smul_mul_assoc, one_mul]
  module

/-- **The Clifford–Gegenbauer polynomials** `C^{(α)}_{n,m}(f) = D_α D_{α+1} ⋯ D_{α+n−1} f` of
[DBPS14, p. 3], `D_α = −cliffordGegenbauerStep α`: `(−1)ⁿ C^α_n(f)`. -/
def cliffordGegenbauerBall (α : ℝ) (s : ℕ) (f : CliffordPolynomial m) : CliffordPolynomial m :=
  ((-1 : ℝ) ^ s) • cliffordGegenbauer α s f

@[simp]
theorem cliffordGegenbauerBall_zero (α : ℝ) (f : CliffordPolynomial m) :
    cliffordGegenbauerBall α 0 f = f := by
  simp [cliffordGegenbauerBall]

/-- `C^{(α)}_{n+1,m}(f) = D_α C^{(α+1)}_{n,m}(f)`. -/
theorem cliffordGegenbauerBall_succ (α : ℝ) (s : ℕ) (f : CliffordPolynomial m) :
    cliffordGegenbauerBall α (s + 1) f =
      -cliffordGegenbauerStep α (cliffordGegenbauerBall (α + 1) s f) := by
  rw [cliffordGegenbauerBall, cliffordGegenbauerBall, cliffordGegenbauer_succ, map_smul, pow_succ,
    mul_neg_one]
  module

/-- **[DBPS14, p. 3]**: `C^{(α)}_{n,m}(Pₖ) = C^{(α)}_{n,m,k}(x) Pₖ` with `C^{(α)}_{n,m,k}` a real
polynomial of degree at most `n` in the vector variable. -/
theorem cliffordGegenbauerBall_eq_aeval {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousCliffordSubmodule m k) (hmono : PolynomialMonogenic M) (α : ℝ) (s : ℕ) :
    ∃ g : ℝ[X], g.natDegree ≤ s ∧ cliffordGegenbauerBall α s M = vecPolyAct g M := by
  refine ⟨C ((-1 : ℝ) ^ s) * gegenbauerRadial α (m + 2 * k) s,
    (natDegree_C_mul_le _ _).trans (natDegree_gegenbauerRadial_le _ _ _), ?_⟩
  rw [cliffordGegenbauerBall, cliffordGegenbauer_eq_aeval_gegenbauerRadial hM hmono, vecPolyAct_C_mul]
  rfl

private theorem realize_gegenbauerEvenSum {k : ℕ} (α : ℝ) (p : ℕ) (M : CliffordPolynomial m)
    (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (gegenbauerEvenSum α k p M) x =
      (∑ i ∈ range (p + 1), gegenbauerEvenCoeff α (m + 2 * k) p i * (-euclideanNormSq x) ^ i) •
        cliffordPolynomialRealize m M x := by
  rw [gegenbauerEvenSum, map_sum, Finset.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Pi.smul_apply, cliffordPolynomialRealize_polynomialPositionPower, pow_mul, sq,
    ι_mul_ι_self x, _root_.smul_pow, one_pow, smul_mul_assoc, one_mul, smul_smul]

private theorem realize_gegenbauerOddSum {k : ℕ} (α : ℝ) (p : ℕ) (M : CliffordPolynomial m)
    (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (gegenbauerOddSum α k p M) x =
      (∑ i ∈ range (p + 1), gegenbauerOddCoeff α (m + 2 * k) p i * (-euclideanNormSq x) ^ i) •
        (ιₘ x * cliffordPolynomialRealize m M x) := by
  rw [gegenbauerOddSum, map_sum, Finset.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Pi.smul_apply, cliffordPolynomialRealize_polynomialPositionPower, pow_succ, pow_mul,
    sq, ι_mul_ι_self x, _root_.smul_pow, one_pow, smul_mul_assoc, one_mul, smul_mul_assoc, smul_smul]

/-- **[DBPS14, (3)], even polynomials**:
`C^{(α)}_{2n,m}(Pₖ) = 2^{2n} n! (α + n + 1)_n P_n^{(k+m/2−1, α)}(1 − 2|x|²) Pₖ`. -/
theorem realize_cliffordGegenbauerBall_two_mul {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousMonogenicSubmodule m k) (α : ℝ) (n : ℕ) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (cliffordGegenbauerBall α (2 * n) M) x =
      (2 ^ (2 * n) * n.factorial * (ascPochhammer ℝ n).eval (α + n + 1) *
        (jacobiP n (k + m / 2 - 1) α).eval (1 - 2 * euclideanNormSq x)) •
        cliffordPolynomialRealize m M x := by
  obtain ⟨hMh, hMm⟩ := (mem_homogeneousMonogenicSubmodule M).1 hM
  rw [cliffordGegenbauerBall, (cliffordGegenbauer_eq_gegenbauerSum hMh hMm n α).1, map_smul,
    Pi.smul_apply, realize_gegenbauerEvenSum, sum_gegenbauerEvenCoeff_eq_jacobiP, smul_smul,
    pow_mul, neg_one_sq, one_pow, one_mul,
    show ((m + 2 * k : ℕ) : ℝ) / 2 - 1 = (k : ℝ) + m / 2 - 1 by push_cast; ring,
    show (1 : ℝ) + 2 * -euclideanNormSq x = 1 - 2 * euclideanNormSq x by ring]
  congr 1
  ring

/-- **[DBPS14, (3)], odd polynomials**:
`C^{(α)}_{2n+1,m}(Pₖ) = 2^{2n+1} n! (α + n + 1)_{n+1} x P_n^{(k+m/2, α)}(1 − 2|x|²) Pₖ`. -/
theorem realize_cliffordGegenbauerBall_two_mul_add_one {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousMonogenicSubmodule m k) (α : ℝ) (n : ℕ) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (cliffordGegenbauerBall α (2 * n + 1) M) x =
      (2 ^ (2 * n + 1) * n.factorial * (ascPochhammer ℝ (n + 1)).eval (α + n + 1) *
        (jacobiP n (k + m / 2) α).eval (1 - 2 * euclideanNormSq x)) •
        (ιₘ x * cliffordPolynomialRealize m M x) := by
  obtain ⟨hMh, hMm⟩ := (mem_homogeneousMonogenicSubmodule M).1 hM
  rw [cliffordGegenbauerBall, (cliffordGegenbauer_eq_gegenbauerSum hMh hMm n α).2, map_smul,
    Pi.smul_apply, realize_gegenbauerOddSum, sum_gegenbauerOddCoeff_eq_jacobiP, smul_smul,
    show ((-1 : ℝ)) ^ (2 * n + 1) = -1 by rw [pow_succ, pow_mul]; simp, neg_one_mul, neg_neg,
    show ((m + 2 * k : ℕ) : ℝ) / 2 = (k : ℝ) + m / 2 by push_cast; ring,
    show (1 : ℝ) + 2 * -euclideanNormSq x = 1 - 2 * euclideanNormSq x by ring]
  congr 1
  ring

/-! ## The weight `(1 − |x|²)^γ` on the unit ball -/

/-- The weight `(1 − |x|²)^γ`. -/
def ballGegenbauerWeight (γ : ℝ) (x : EuclideanPoint m) : ℝ := (1 - euclideanNormSq x) ^ γ

/-- The open unit ball `|x| < 1`, as `|x|² < 1`. -/
def unitBallSq (m : ℕ) : Set (EuclideanPoint m) := {x | euclideanNormSq x < 1}

theorem isOpen_unitBallSq : IsOpen (unitBallSq m) := by
  have : Continuous fun x : EuclideanPoint m => euclideanNormSq x := by
    unfold euclideanNormSq; fun_prop
  exact isOpen_lt this continuous_const

theorem ballGegenbauerWeight_eq_mul (γ : ℝ) {x : EuclideanPoint m} (hx : x ∈ unitBallSq m) :
    ballGegenbauerWeight γ x = (1 - euclideanNormSq x) * ballGegenbauerWeight (γ - 1) x := by
  rw [ballGegenbauerWeight, ballGegenbauerWeight]
  conv_lhs => rw [show γ = 1 + (γ - 1) by ring]
  rw [Real.rpow_add (by simpa [unitBallSq] using hx), Real.rpow_one]

theorem hasDerivAt_ballGegenbauerWeight_update (γ : ℝ) {x : EuclideanPoint m}
    (hx : x ∈ unitBallSq m) (i : Fin m) :
    HasDerivAt (fun t => ballGegenbauerWeight γ (Function.update x i t))
      (-2 * γ * x i * ballGegenbauerWeight (γ - 1) x) (x i) := by
  have hx' : (1 : ℝ) - euclideanNormSq x ≠ 0 := by
    have : euclideanNormSq x < 1 := hx
    linarith
  have h := ((hasDerivAt_euclideanNormSq_update x i).const_sub 1).rpow_const (p := γ)
    (Or.inl (by rw [Function.update_eq_self]; exact hx'))
  exact h.congr_deriv (by rw [Function.update_eq_self, ballGegenbauerWeight]; ring)

private theorem analyticAt_ballGegenbauerWeight (γ : ℝ) {y : EuclideanPoint m}
    (hy : y ∈ unitBallSq m) : AnalyticAt ℝ (ballGegenbauerWeight (m := m) γ) y := by
  have hpos : 0 < 1 - euclideanNormSq y := by
    have : euclideanNormSq y < 1 := hy
    linarith
  have hN : AnalyticAt ℝ (fun x : EuclideanPoint m => 1 - euclideanNormSq x) y := by
    unfold euclideanNormSq
    refine analyticAt_const.sub ?_
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    exact ((ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).analyticAt y).pow 2
  have hev : ∀ᶠ x in 𝓝 y, 0 < 1 - euclideanNormSq x :=
    hN.continuousAt.eventually (lt_mem_nhds hpos)
  have h1 : AnalyticAt ℝ (fun x : EuclideanPoint m =>
      Real.exp (Real.log (1 - euclideanNormSq x) * γ)) y :=
    analyticAt_rexp.comp ((AnalyticAt.comp (f := fun x : EuclideanPoint m => 1 - euclideanNormSq x)
      (analyticAt_log hpos) hN).mul (analyticAt_const (v := γ)))
  refine h1.congr ?_
  filter_upwards [hev] with x hx
  simp only [ballGegenbauerWeight]
  exact (Real.rpow_def_of_pos hx γ).symm

/-- `∂ᵢ((1 − |x|²)^γ f) = −2γ xᵢ (1 − |x|²)^{γ−1} f + (1 − |x|²)^γ ∂ᵢ f` on the unit ball. -/
private theorem smoothPartial_ballGegenbauerWeight_smul (γ : ℝ) (i : Fin m)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hx : x ∈ unitBallSq m) (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothPartial i (fun y => ballGegenbauerWeight γ y • f y) x =
      (-2 * γ * x i * ballGegenbauerWeight (γ - 1) x) • f x +
        ballGegenbauerWeight γ x • smoothPartial i f x := by
  have hmul : (fun y => ballGegenbauerWeight γ y • f y) =
      fun y => (ballGegenbauerWeight γ y • (1 : EuclideanCliffordAlgebra m)) * f y := by
    funext y; rw [smul_mul_assoc, one_mul]
  have hd : DifferentiableAt ℝ (cliffordCoordinates
      (fun y : EuclideanPoint m => ballGegenbauerWeight γ y • (1 : EuclideanCliffordAlgebra m))) x := by
    have : cliffordCoordinates (fun y : EuclideanPoint m => ballGegenbauerWeight γ y •
        (1 : EuclideanCliffordAlgebra m)) = fun y => ballGegenbauerWeight γ y • 𝔈 1 := by
      funext y; simp [cliffordCoordinates_apply, map_smul]
    rw [this]
    exact ((analyticAt_ballGegenbauerWeight γ hx).differentiableAt).smul_const _
  have hG : smoothPartial i
      (fun y : EuclideanPoint m => ballGegenbauerWeight γ y • (1 : EuclideanCliffordAlgebra m)) x =
        (-2 * γ * x i * ballGegenbauerWeight (γ - 1) x) • (1 : EuclideanCliffordAlgebra m) := by
    have h := smoothPartial_sum_smul_apply (ι := Unit) i x (fun _ => ballGegenbauerWeight γ)
      (fun _ => -2 * γ * x i * ballGegenbauerWeight (γ - 1) x)
      (fun _ => (1 : EuclideanCliffordAlgebra m))
      (fun _ => hasDerivAt_ballGegenbauerWeight_update γ hx i)
    simpa using h
  rw [hmul, smoothPartial_mul_apply i hd hf, hG, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul]

/-- `∂((1 − |x|²)^γ f) = (1 − |x|²)^{γ−1} (−2γ x f + (1 − |x|²) ∂f)` on the unit ball. -/
private theorem smoothDirac_ballGegenbauerWeight_smul (γ : ℝ)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hx : x ∈ unitBallSq m) (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothDirac (fun y => ballGegenbauerWeight γ y • f y) x =
      ballGegenbauerWeight (γ - 1) x • ((-2 * γ) • (ιₘ x * f x) +
        (1 - euclideanNormSq x) • smoothDirac f x) := by
  simp only [smoothDirac, smoothPartial_ballGegenbauerWeight_smul γ _ hx hf, smul_add,
    Finset.sum_add_distrib]
  rw [ι_eq_sum_smul_generator x, Finset.sum_mul, Finset.smul_sum, Finset.smul_sum,
    Finset.smul_sum, Finset.smul_sum, ballGegenbauerWeight_eq_mul γ hx]
  congr 1
  all_goals
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_eq_mul, mul_smul_comm, smul_mul_assoc]
    module

/-- **`−∂((1 − |x|²)^γ f) = (1 − |x|²)^{γ−1} (2γ x f − (1 − |x|²) ∂f)`** on the unit ball. -/
theorem neg_smoothDirac_ballGegenbauerWeight_smul (γ : ℝ)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hx : x ∈ unitBallSq m) (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    -smoothDirac (fun y => ballGegenbauerWeight γ y • f y) x =
      ballGegenbauerWeight (γ - 1) x • ((2 * γ) • (ιₘ x * f x) -
        (1 - euclideanNormSq x) • smoothDirac f x) := by
  rw [smoothDirac_ballGegenbauerWeight_smul γ hx hf]
  module

/-- **The generated functions on the ball**: `(−∂ₓ)ⁿ((1 − |x|²)^α Pₖ) = (1 − |x|²)^{α−n}
C^{(α−n)}_{n,m}(Pₖ)` on `|x| < 1`. -/
theorem ckGenerated_ballGegenbauerWeight_smul (α : ℝ) (M : CliffordPolynomial m) (n : ℕ) :
    EqOn (ckGenerated (fun y => ballGegenbauerWeight α y • cliffordPolynomialRealize m M y) n)
      (fun y => ballGegenbauerWeight (α - n) y •
        cliffordPolynomialRealize m (cliffordGegenbauerBall (α - n) n M) y) (unitBallSq m) := by
  induction n with
  | zero => intro y _; simp [ckGenerated_zero]
  | succ n ih =>
    intro y hy
    rw [ckGenerated_succ]
    simp only
    rw [smoothDirac_eqOn_of_eqOn isOpen_unitBallSq ih hy,
      neg_smoothDirac_ballGegenbauerWeight_smul _ hy
        ((cliffordPolynomialRealize_smooth _).differentiable_cliffordCoordinates y),
      cliffordGegenbauerBall_succ, realize_neg_cliffordGegenbauerStep,
      smoothDirac_cliffordPolynomialRealize]
    have e : α - ((n + 1 : ℕ) : ℝ) + 1 = α - n := by push_cast; ring
    have e' : α - (n : ℝ) - 1 = α - ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e, e']

/-- **[DBPS14, (5)]**: `(1 − |x|²)^α Pₖ` has a CK extension `F` on an `x₀`-normal neighbourhood `U`
of the unit ball, and near each `(0, x)`, `|x| < 1`,
`F(x₀, x) = ∑ₙ x₀ⁿ/n! (1 − |x|²)^{α−n} C^{(α−n)}_{n,m}(Pₖ)(x)`, in coordinates; `m ≥ 1`. -/
theorem exists_isNormalCKExtension_ballGegenbauerWeight (hm : m ≠ 0) (α : ℝ)
    (M : CliffordPolynomial m) :
    ∃ U F, IsNormalCKExtension F
        (fun x => ballGegenbauerWeight α x • cliffordPolynomialRealize m M x) (unitBallSq m) U ∧
      ∀ x ∈ unitBallSq m, ∃ r > 0, ∀ t : ℝ, |t| < r →
        HasSum (fun n : ℕ => (t ^ n / n.factorial) • 𝔈 (ballGegenbauerWeight (α - n) x •
            cliffordPolynomialRealize m (cliffordGegenbauerBall (α - n) n M) x))
          (𝔈 (F (t, x))) := by
  have han : ∀ y ∈ unitBallSq m, HasMultiPowerSeriesAt
      (fun x => ballGegenbauerWeight α x • cliffordPolynomialRealize m M x) y := fun y hy =>
    hasMultiPowerSeriesAt_of_analyticAt (by
      simp only [map_smul]
      exact (analyticAt_ballGegenbauerWeight α hy).smul (analyticAt_cliffordCoordinates_realize M y))
  obtain ⟨U, hU, F, hF, hF0, hS⟩ := exists_ckExtension_hasSum_ckGenerated hm isOpen_unitBallSq han
  refine ⟨U, F, ⟨hU, hF, hF0⟩, fun x hx => ?_⟩
  obtain ⟨r, hr, h⟩ := hS x hx
  refine ⟨r, hr, fun t ht => ?_⟩
  simpa only [ckGenerated_ballGegenbauerWeight_smul α M _ hx] using h t ht

end CliffordAnalysis

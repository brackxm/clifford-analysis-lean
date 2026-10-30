/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Spherical.Moments
public import CliffordAnalysis.Spherical.RadialIntegrability
public import Mathlib.Algebra.MvPolynomial.Monad

/-!
# The mean-value property at any centre and over balls

`Spherical/Moments.lean` proves `∫_{S^{n−1}} h(rω) dσ(ω) = σ(S^{n−1}) h(0)` for harmonic
polynomials, on spheres centred at the origin.  This file moves the centre and integrates over
the radius.

* **Any centre.**  The translate `h(x + c)` of a polynomial is the substitution
  `Xᵢ ↦ Xᵢ + cᵢ` (`scalarTranslate`, via `MvPolynomial.bind₁`); partial derivatives, hence the
  Laplacian, commute with it, so the translate of a harmonic polynomial is harmonic, and the
  origin case gives `∫_{S^{n−1}} h(c + rω) dσ(ω) = σ(S^{n−1}) h(c)`.  Clifford-valued harmonic
  and monogenic polynomials follow coordinatewise.
* **Balls.**  For the Euclidean ball `B(c, r) = {x : |x − c| < r}` (`euclideanBall`; the norm of
  `EuclideanPoint n` is the sup norm), translation invariance of Lebesgue measure and the polar
  integration formula of `Spherical/Polar.lean`, cut off at `ρ = r`, give
  `∫_{B(c, r)} f = ∫₀^r ρ^{n−1} ∫_{S^{n−1}} f(c + ρω) dσ(ω) dρ` for continuous `f`.  For
  harmonic `h` every sphere contributes `σ(S^{n−1}) h(c)`, and the constant `1` gives the
  volume, so `∫_{B(c, r)} h = vol B(c, r) · h(c)`.

## Main results

* `scalarTranslate`, `eval_scalarTranslate`, `scalarLaplacian_scalarTranslate`,
  `ScalarHarmonic.scalarTranslate` — translation of real polynomials commutes with the
  Laplacian.
* `integral_eval_add_smul_of_scalarHarmonic`,
  `sphereIntegral_realize_add_smul_of_polynomialHarmonic`,
  `sphereIntegral_realize_add_smul_of_polynomialMonogenic` — **the mean-value property on
  spheres of any centre and radius**; no hypothesis on `n`.
* `setIntegral_euclideanBall` — polar coordinates on a ball, `0 < n`;
  `volume_real_euclideanBall` — `vol B(c, r) = σ(S^{n−1}) r^n / n` for `0 < n`, `0 ≤ r`.
* `setIntegral_euclideanBall_eval_of_scalarHarmonic`,
  `cliffordIntegral_indicator_euclideanBall_of_polynomialHarmonic`,
  `cliffordIntegral_indicator_euclideanBall_of_polynomialMonogenic` — **the mean-value property
  on balls**, `∫_{B(c, r)} P = vol B(c, r) · P(c)`; no hypothesis on `n` or `r` (for `r ≤ 0` the
  ball is empty, and `ℝ⁰` is a point).
* `cliffordPolynomialRealize_eq_smul_cliffordIntegral_of_polynomialMonogenic` — the form of
  [BDS82, 9.7, p. 54]: `P(c) = (r^n V_n)⁻¹ ∫_{B(c, r)} P` for `r > 0`, `V_n = σ(S^{n−1})/n`.

## Sources

[BDS82, 9.7, p. 54] states the mean-value theorem `f(a) = (R^{m+1} V_{m+1})⁻¹ ∫_{B(a, R)} f`
for `f` left monogenic in an open `Ω ⊆ ℝ^{m+1}` and `B̄(a, R) ⊆ Ω`, with `V_{m+1} = ω_{m+1}/(m+1)`
the volume of the unit ball; here `Ω = ℝⁿ`, `n = m + 1`, and `f` is a monogenic polynomial.
Checked on the page image; no error found.  The harmonic cases are classical.

## What is not here

Harmonic and monogenic functions that are not polynomials.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory Set

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## Translation of polynomials -/

/-- The translate `p(x + c)` of a real polynomial, as the substitution `Xᵢ ↦ Xᵢ + cᵢ`. -/
def scalarTranslate (c : EuclideanPoint n) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.bind₁ fun i => MvPolynomial.X i + MvPolynomial.C (c i)

/-- The translate evaluates as the translated evaluation: `(τ_c p)(x) = p(x + c)`. -/
theorem eval_scalarTranslate (c x : EuclideanPoint n) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval x (scalarTranslate c p) = MvPolynomial.eval (x + c) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [scalarTranslate]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp [scalarTranslate, hp] at hp ⊢

/-- **Partial derivatives commute with translation**: `∂ᵢ (τ_c p) = τ_c (∂ᵢ p)`. -/
theorem pderiv_scalarTranslate (c : EuclideanPoint n) (i : Fin n)
    (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.pderiv i (scalarTranslate c p) = scalarTranslate c (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [scalarTranslate]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
      rw [map_mul, Derivation.leibniz, Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, hp]
      by_cases h : i = j
      · subst h
        simp [scalarTranslate]
      · simp [scalarTranslate, Ne.symm h]

/-- **The Laplacian commutes with translation**: `Δ (τ_c p) = τ_c (Δ p)`. -/
theorem scalarLaplacian_scalarTranslate (c : EuclideanPoint n) (p : MvPolynomial (Fin n) ℝ) :
    scalarLaplacian (scalarTranslate c p) = scalarTranslate c (scalarLaplacian p) := by
  simp only [scalarLaplacian_apply, map_sum, pderiv_scalarTranslate]

/-- The translate of a harmonic polynomial is harmonic. -/
theorem ScalarHarmonic.scalarTranslate {p : MvPolynomial (Fin n) ℝ} (hp : ScalarHarmonic p)
    (c : EuclideanPoint n) : ScalarHarmonic (scalarTranslate c p) := by
  rw [ScalarHarmonic, scalarLaplacian_scalarTranslate, show scalarLaplacian p = 0 from hp,
    map_zero]

/-! ## The mean-value property on spheres -/

/-- **The mean-value property on spheres.**  For a real harmonic polynomial `h`, every centre
`c ∈ ℝⁿ` and every radius `r ∈ ℝ`, `∫_{S^{n−1}} h(c + rω) dσ(ω) = σ(S^{n−1}) h(c)`: the origin
case `integral_eval_smul_of_scalarHarmonic` applied to the harmonic translate `h(· + c)`.  No
hypothesis on `n`. -/
theorem integral_eval_add_smul_of_scalarHarmonic {p : MvPolynomial (Fin n) ℝ}
    (hp : ScalarHarmonic p) (c : EuclideanPoint n) (r : ℝ) :
    ∫ ω, MvPolynomial.eval (c + r • euclideanSpaceEquiv n ω) p ∂sphereMeasure n =
      (sphereMeasure n).real univ * MvPolynomial.eval c p := by
  have h := integral_eval_smul_of_scalarHarmonic (hp.scalarTranslate c) r
  simp only [eval_scalarTranslate, zero_add] at h
  simpa only [add_comm c] using h

/-- **The mean-value property on spheres, Clifford-valued.**  For a harmonic
`P : CliffordPolynomial n`, every centre `c` and radius `r`,
`∫_{S^{n−1}} P(c + rω) dσ(ω) = σ(S^{n−1}) P(c)`, coordinatewise from
`integral_eval_add_smul_of_scalarHarmonic`. -/
theorem sphereIntegral_realize_add_smul_of_polynomialHarmonic {P : CliffordPolynomial n}
    (hP : PolynomialHarmonic P) (c : EuclideanPoint n) (r : ℝ) :
    sphereIntegral (fun ω : unitSphere n =>
        cliffordPolynomialRealize n P (c + r • euclideanSpaceEquiv n ω)) =
      (sphereMeasure n).real univ • cliffordPolynomialRealize n P c := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [euclideanCliffordCoordinateEquiv_sphereIntegral, map_smul]
  funext s
  have hint : Integrable (sphereCoordinates fun ω : unitSphere n =>
      cliffordPolynomialRealize n P (c + r • euclideanSpaceEquiv n ω)) (sphereMeasure n) :=
    integrable_sphereCoordinates ((cliffordPolynomialRealize_smooth P).continuous.comp
      (continuous_const.add
        (((euclideanSpaceEquiv n).continuous.comp continuous_subtype_val).const_smul r)))
  have hs := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s).integral_comp_comm hint
  simp only [ContinuousLinearMap.proj_apply] at hs
  rw [← hs]
  simp only [sphereCoordinates_apply,
    euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize, Pi.smul_apply, smul_eq_mul]
  exact integral_eval_add_smul_of_scalarHarmonic
    (hP.scalarHarmonic_cliffordPolynomialCoordinate s) c r

/-- **The mean-value property on spheres for monogenic polynomials**: a monogenic `P` is
harmonic, so `∫_{S^{n−1}} P(c + rω) dσ(ω) = σ(S^{n−1}) P(c)`. -/
theorem sphereIntegral_realize_add_smul_of_polynomialMonogenic {P : CliffordPolynomial n}
    (hP : PolynomialMonogenic P) (c : EuclideanPoint n) (r : ℝ) :
    sphereIntegral (fun ω : unitSphere n =>
        cliffordPolynomialRealize n P (c + r • euclideanSpaceEquiv n ω)) =
      (sphereMeasure n).real univ • cliffordPolynomialRealize n P c :=
  sphereIntegral_realize_add_smul_of_polynomialHarmonic
    (PolynomialMonogenic.polynomialHarmonic P hP) c r

/-! ## Balls in polar coordinates -/

/-- The open Euclidean ball `B(c, r) = {x : |x − c| < r}` of `EuclideanPoint n`, for the
Euclidean norm (not the sup norm of `EuclideanPoint n`). -/
def euclideanBall (c : EuclideanPoint n) (r : ℝ) : Set (EuclideanPoint n) :=
  {x | euclideanNorm (x - c) < r}

/-- Euclidean balls are measurable. -/
theorem measurableSet_euclideanBall (c : EuclideanPoint n) (r : ℝ) :
    MeasurableSet (euclideanBall c r) :=
  measurableSet_lt ((continuous_euclideanNorm.comp (continuous_id.sub continuous_const)).measurable)
    measurable_const

/-- The Euclidean ball lies in the sup-norm ball of the same radius: `|xᵢ − cᵢ| ≤ |x − c|`. -/
theorem euclideanBall_subset_closedBall (c : EuclideanPoint n) (r : ℝ) :
    euclideanBall c r ⊆ Metric.closedBall c |r| := by
  intro x hx
  simp only [euclideanBall, mem_ofPred_eq] at hx
  rw [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg (abs_nonneg r)]
  intro i
  rw [Real.norm_eq_abs]
  refine le_trans ?_ (hx.le.trans (le_abs_self r))
  exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => (x - c) j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

/-- Continuous functions are integrable on Euclidean balls. -/
theorem integrableOn_euclideanBall {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanPoint n → F} (hf : Continuous f) (c : EuclideanPoint n) (r : ℝ) :
    IntegrableOn f (euclideanBall c r) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    (euclideanBall_subset_closedBall c r)

/-- `|ρω| = ρ` for `ω` on the sphere and `ρ ≥ 0`. -/
theorem euclideanNorm_smul_euclideanSpaceEquiv {ρ : ℝ} (hρ : 0 ≤ ρ) (ω : unitSphere n) :
    euclideanNorm (ρ • euclideanSpaceEquiv n ω) = ρ := by
  rw [← map_smul, euclideanNorm_euclideanSpaceEquiv, norm_smul, mem_unitSphere_iff.1 ω.2,
    mul_one, Real.norm_of_nonneg hρ]

/-- **Polar coordinates on a ball.**  For `0 < n`, `f` integrable on the ball `B(c, r)`,
`∫_{B(c, r)} f = ∫₀^r ρ^{n−1} ∫_{S^{n−1}} f(c + ρω) dσ(ω) dρ`: translate to the origin and cut
off the polar integration formula `integral_eq_integral_Ioi_integral_unitSphere` at `ρ = r`. -/
theorem setIntegral_euclideanBall_of_integrableOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hn : 0 < n) {f : EuclideanPoint n → F} {c : EuclideanPoint n} {r : ℝ}
    (hf : IntegrableOn f (euclideanBall c r)) :
    ∫ x in euclideanBall c r, f x =
      ∫ ρ in Ioo (0 : ℝ) r, ρ ^ (n - 1) • ∫ ω, f (c + ρ • euclideanSpaceEquiv n ω)
        ∂sphereMeasure n := by
  set g := (euclideanBall (0 : EuclideanPoint n) r).indicator fun x => f (c + x)
  have hg : ∀ x, (euclideanBall c r).indicator f (c + x) = g x := fun x => by
    simp only [g, indicator, euclideanBall, mem_ofPred_eq, add_sub_cancel_left, sub_zero]
  have hgi : Integrable g := by
    have := (hf.integrable_indicator (measurableSet_euclideanBall c r)).comp_add_left c
    simpa only [hg] using this
  rw [← integral_indicator (measurableSet_euclideanBall c r),
    ← integral_add_left_eq_self (G := EuclideanPoint n) (μ := volume)
      ((euclideanBall c r).indicator f) c, funext hg, integral_eq_integral_Ioi_integral_unitSphere hn hgi,
    ← Ioi_inter_Iio, ← setIntegral_indicator measurableSet_Iio]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) => ?_
  have hω : ∀ ω : unitSphere n, g (ρ • euclideanSpaceEquiv n ω) =
      if ρ < r then f (c + ρ • euclideanSpaceEquiv n ω) else 0 := fun ω => by
    simp only [g, indicator, euclideanBall, mem_ofPred_eq, sub_zero,
      euclideanNorm_smul_euclideanSpaceEquiv hρ.le]
  simp only [hω]
  by_cases hρr : ρ < r
  · simp [hρr]
  · simp [hρr]

/-- **Polar coordinates on a ball** for continuous `f`
(`setIntegral_euclideanBall_of_integrableOn`). -/
theorem setIntegral_euclideanBall {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hn : 0 < n) {f : EuclideanPoint n → F} (hf : Continuous f) (c : EuclideanPoint n) (r : ℝ) :
    ∫ x in euclideanBall c r, f x =
      ∫ ρ in Ioo (0 : ℝ) r, ρ ^ (n - 1) • ∫ ω, f (c + ρ • euclideanSpaceEquiv n ω)
        ∂sphereMeasure n :=
  setIntegral_euclideanBall_of_integrableOn hn (integrableOn_euclideanBall hf c r)

/-- **The volume of a Euclidean ball** in polar form: `vol B(c, r) = σ(S^{n−1}) r^n / n` for
`0 < n` and `0 ≤ r`. -/
theorem volume_real_euclideanBall (hn : 0 < n) (c : EuclideanPoint n) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (euclideanBall c r) = (sphereMeasure n).real univ * r ^ n / n := by
  have h := setIntegral_euclideanBall hn (f := fun _ => (1 : ℝ)) continuous_const c r
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  simp only [integral_const, smul_eq_mul, mul_one] at h
  rw [h, integral_mul_const, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr,
    integral_pow, Nat.sub_add_cancel hn]
  simp only [ne_eq, hn.ne', not_false_eq_true, zero_pow, sub_zero]
  push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hn.ne')]
  ring

/-! ## The mean-value property on balls -/

/-- **The mean-value property on balls.**  For a real harmonic polynomial `h`, a centre `c`
and a radius `r`, `∫_{B(c, r)} h = vol B(c, r) · h(c)`: in polar coordinates
(`setIntegral_euclideanBall`) every sphere contributes `σ(S^{n−1}) h(c)`
(`integral_eval_add_smul_of_scalarHarmonic`), and the constant `1` gives the volume.  No
hypothesis on `n` or `r`: for `r ≤ 0` the ball is empty, and `ℝ⁰` is a point. -/
theorem setIntegral_euclideanBall_eval_of_scalarHarmonic
    {p : MvPolynomial (Fin n) ℝ} (hp : ScalarHarmonic p) (c : EuclideanPoint n) (r : ℝ) :
    ∫ x in euclideanBall c r, MvPolynomial.eval x p =
      volume.real (euclideanBall c r) * MvPolynomial.eval c p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `ℝ⁰` is a point: the integrand is the constant `h(c)`
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_congr_fun (measurableSet_euclideanBall c r) fun x _ => by
      rw [Subsingleton.elim x c]
  have h1 := setIntegral_euclideanBall hn (f := fun _ => (1 : ℝ)) continuous_const c r
  rw [setIntegral_const, smul_eq_mul, mul_one] at h1
  simp only [integral_const, smul_eq_mul, mul_one] at h1
  rw [setIntegral_euclideanBall hn (MvPolynomial.continuous_eval p), h1, ← integral_mul_const]
  simp only [smul_eq_mul, integral_eval_add_smul_of_scalarHarmonic hp]
  refine setIntegral_congr_fun measurableSet_Ioo fun ρ _ => ?_
  ring

/-- **The mean-value property on balls, Clifford-valued.**  For a harmonic
`P : CliffordPolynomial n`, a centre `c` and a radius `r`,
`∫_{B(c, r)} P = vol B(c, r) · P(c)`, the Clifford-valued integral `cliffordIntegral` of
`P` cut off to the ball; coordinatewise from
`setIntegral_euclideanBall_eval_of_scalarHarmonic`. -/
theorem cliffordIntegral_indicator_euclideanBall_of_polynomialHarmonic
    {P : CliffordPolynomial n} (hP : PolynomialHarmonic P) (c : EuclideanPoint n) (r : ℝ) :
    cliffordIntegral ((euclideanBall c r).indicator (cliffordPolynomialRealize n P)) =
      volume.real (euclideanBall c r) • cliffordPolynomialRealize n P c := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [cliffordIntegral, LinearEquiv.apply_symm_apply, map_smul]
  funext s
  have hcoord : ∀ x, euclideanCliffordCoordinateEquiv n
      ((euclideanBall c r).indicator (cliffordPolynomialRealize n P) x) =
        (euclideanBall c r).indicator
          (fun x => euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n P x)) x :=
    fun x => by simp only [indicator]; split_ifs <;> simp
  simp only [hcoord]
  rw [integral_indicator (measurableSet_euclideanBall c r)]
  have hint : IntegrableOn (fun x => euclideanCliffordCoordinateEquiv n
      (cliffordPolynomialRealize n P x)) (euclideanBall c r) :=
    integrableOn_euclideanBall (cliffordPolynomialRealize_smooth P).continuous c r
  have hs := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s).integral_comp_comm hint
  simp only [ContinuousLinearMap.proj_apply] at hs
  rw [← hs]
  simp only [euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize, Pi.smul_apply,
    smul_eq_mul]
  exact setIntegral_euclideanBall_eval_of_scalarHarmonic
    (hP.scalarHarmonic_cliffordPolynomialCoordinate s) c r

/-- **The mean-value property on balls for monogenic polynomials**: for a monogenic `P`, `∫_{B(c, r)} P = vol B(c, r) · P(c)`. -/
theorem cliffordIntegral_indicator_euclideanBall_of_polynomialMonogenic
    {P : CliffordPolynomial n} (hP : PolynomialMonogenic P) (c : EuclideanPoint n) (r : ℝ) :
    cliffordIntegral ((euclideanBall c r).indicator (cliffordPolynomialRealize n P)) =
      volume.real (euclideanBall c r) • cliffordPolynomialRealize n P c :=
  cliffordIntegral_indicator_euclideanBall_of_polynomialHarmonic
    (PolynomialMonogenic.polynomialHarmonic P hP) c r

/-- **The mean-value theorem of [BDS82, 9.7, p. 54]**, for monogenic polynomials: for `0 < n`
and `r > 0`, `P(c) = (r^n V_n)⁻¹ ∫_{B(c, r)} P`, with `V_n = σ(S^{n−1})/n` the volume of the
unit ball (`volume_real_euclideanBall`). -/
theorem cliffordPolynomialRealize_eq_smul_cliffordIntegral_of_polynomialMonogenic (hn : 0 < n)
    {P : CliffordPolynomial n} (hP : PolynomialMonogenic P) (c : EuclideanPoint n) {r : ℝ}
    (hr : 0 < r) :
    cliffordPolynomialRealize n P c =
      (r ^ n * ((sphereMeasure n).real univ / n))⁻¹ •
        cliffordIntegral ((euclideanBall c r).indicator (cliffordPolynomialRealize n P)) := by
  have hσ := sphereMeasure_real_univ_pos hn
  have hV : r ^ n * ((sphereMeasure n).real univ / n) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  rw [cliffordIntegral_indicator_euclideanBall_of_polynomialMonogenic hP,
    volume_real_euclideanBall hn c hr.le, smul_smul,
    show (sphereMeasure n).real univ * r ^ n / n = r ^ n * ((sphereMeasure n).real univ / n) by
      ring, inv_mul_cancel₀ hV, one_smul]

end CliffordAnalysis

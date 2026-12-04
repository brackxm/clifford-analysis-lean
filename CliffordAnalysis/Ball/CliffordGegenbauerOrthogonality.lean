/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.CliffordGegenbauer
public import CliffordAnalysis.Spherical.Orthogonality
public import ClassicalAnalysis.Sphere.RadialIntegrability
public import ClassicalAnalysis.Gegenbauer.Orthogonality
public import CliffordAnalysis.Polynomial.DiracTermination

/-!
# Orthogonality and norms of the Clifford–Gegenbauer polynomials in `L²(B(1); (1 − |x|²)^α)`

[DSS92, III.1.1.2, p. 285] puts on Clifford-valued functions on the unit ball `B(1)` the inner
product

`⟨f, g⟩_α = ∫_{B(1)} f̄(x) g(x) (1 + x²)^α dx`,  `α > −1`,

with `(1 + x²)^α = (1 − |x|²)^α` in the source's convention `x² = −|x|²` (`ballInner`, Clifford-valued
and computed coordinatewise; `gegenbauerInner` on realized Clifford polynomials).  For the
Clifford–Gegenbauer polynomials `C^α_s(M)` of `Polynomial/CliffordGegenbauer.lean` this file
proves, for `0 < n` and `α > −1`:

* **Polar factorization** (`gegenbauerInner_eq_smul_sphereInner`): for homogeneous `P`, `Q` of
  degrees `k`, `l`, `⟨P, Q⟩_α = (1/2) B((n + k + l)/2, α + 1) · ∫_{S^{n−1}} P̄ Q dσ`, the Beta
  factor from `∫₀¹ r^{m−1} (1 − r²)^α dr` by `t = r²` (`integral_pow_mul_ballWeight`,
  `ballRadialFactor`); this is the computation of [DSS92, III.1.1.2, Proposition 1] and
  (1.26), p. 301.
* **The ball against the Gaussian** (`gegenbauerInner_eq_smul_hermiteInner`):
  `⟨P, Q⟩_α = Γ(α + 1) / (2^{m/2} Γ(m/2 + α + 1)) · ⟨P, Q⟩_{e^{−|x|²/2}}`, `m = n + k + l`, since
  both are multiples of the same sphere pairing.
* **Adjointness** (`gegenbauerInner_cliffordGegenbauerStep`): `⟨D_α P, Q⟩_α = ⟨P, ∂Q⟩_{α+1}` for
  **all** Clifford polynomials `P`, `Q` ([DSS92, III.1.1.3, Proposition 1, p. 286]).  The source
  proves it by Stokes' theorem on `B(1)`, the boundary term vanishing with `(1 − |x|²)^{α+1}`.
  Here no divergence theorem is used: on homogeneous pieces both sides are multiples of Gaussian
  pairings, and the identity is the Gaussian adjointness `⟨(∂ − x) P, Q⟩ = ⟨P, ∂Q⟩`
  (`hermiteInner_dirac_sub_position`), the Gaussian `|x|²`-moment
  `⟨|x|² R, Q⟩ = (n + r + b) ⟨R, Q⟩` (`hermiteInner_polynomialRadiusSq_left`) and two
  `Γ`-recurrences of the ratio (`ballGaussianRatio_eq_mul`, `mul_ballGaussianRatio_add_two`).
* **Orthogonality** (`gegenbauerInner_cliffordGegenbauer_eq_zero`,
  [DSS92, III.1.1.4, Theorem 3, p. 290]): for homogeneous monogenic `M`, `N` of degrees `k`, `l`,
  `⟨C^α_s(M), C^α_t(N)⟩_α = 0` whenever `s ≠ t` or `k ≠ l` — by moving `D_α` across,
  `⟨C^α_s(P), Q⟩_α = ⟨P, ∂^s Q⟩_{α+s}`, and the Dirac derivative
  `∂ C^α_{s+1}(M) = K_α(s + 1) C^{α+1}_s(M)`; the case `s = t`, `k ≠ l` is the Gaussian
  orthogonality `hermiteInner_eq_zero_of_ne` of spherical monogenics, carried to the ball.
  The source reduces `k ≠ l` to its Proposition 1 on p. 285 (`⟨x^s P_k, x^t P_l⟩_α = 0`,
  `gegenbauerInner_polynomialPositionPower_eq_zero_of_ne` here).
* **The norms** (`gegenbauerInner_cliffordGegenbauer_self`,
  `gegenbauerInner_cliffordGegenbauer_two_mul_self`,
  `gegenbauerInner_cliffordGegenbauer_two_mul_add_one_self`; [DSS92, III.1.1.5, Theorem 2,
  pp. 300–301]): `⟨C^α_s M, C^α_s M⟩_α = ∏_{u<s} K_{α+u}(s − u) · ⟨M, M⟩_{α+s}` with
  `⟨M, M⟩_β = Γ(N/2) Γ(β + 1) / (2 Γ(N/2 + β + 1)) · ∫ M̄ M dσ`, `N = n + 2k`, and in closed form

  `γ^α_{2p} = 2^p p! ρ(N, p) ρ(2α + 2p + 2, p) ρ(2α + 2p + N, p) ⟨M, M⟩_{α+2p}`
  `        = 2^{4p} p! (N/2)_p (α + p + 1)_p (α + p + N/2)_p ⟨M, M⟩_{α+2p}`,

  `γ^α_{2p+1} = (2α + 2p + 2)(2p + N) γ^{α+1}_{2p}`; in the source's `Γ` form
  (`gegenbauerInner_cliffordGegenbauer_two_mul_self_eq_gamma`,
  `gegenbauerInner_cliffordGegenbauer_two_mul_add_one_self_eq_gamma`)

  `γ^α_{2p} = 2^{4p} p! Γ(α + 2p + 1)² Γ(N/2 + p) / (2 Γ(α + p + 1) Γ(α + p + N/2) (α + 2p + N/2))
  · ∫ M̄ M dσ` (for `α + p + N/2 > 0`, automatic for `p ≥ 1`) and
  `γ^α_{2p+1} = 2^{4p+2} p! Γ(α + 2p + 2)² Γ(N/2 + p + 1) /
  (2 Γ(α + p + 1) Γ(α + p + 1 + N/2) (α + 2p + 1 + N/2)) · ∫ M̄ M dσ`; the scalar parts are positive
  for `M ≠ 0` (`cliffordScalarCoord_gegenbauerInner_cliffordGegenbauer_self_pos`).
* **Normalization** (`gegenbauerInner_one_one`, `integral_ballWeight_zero_eq_volume`):
  `⟨1, 1⟩_α = π^{n/2} Γ(α + 1) / Γ(n/2 + α + 1)`, and at `α = 0` the polar route reproduces
  mathlib's volume of the unit ball; `Examples/CliffordGegenbauer.lean` checks `n = 1` against the
  one-variable `∫_{−1}^{1} (1 − t²)^α dt` of `ClassicalAnalysis/Gegenbauer/Orthogonality.lean`.

## Comparison with the source

The source's `(1 + x²)^α` is `(1 − |x|²)^α` (`ballWeight`); on the unit sphere the weight
`(1 − |x|²)^α` extends by `0` (and by `1` at `α = 0`), which changes no integral.  Its
Remark on p. 290 normalizes `∫ P̄_k P_k dΣ = 1`, but (1.26), p. 301, evaluates `γ^α_{0,m,k}` as
`(1/2) A_m B(m/2 + k, α + 1)` with the area `A_m = 2π^{m/2}/Γ(m/2)` in its place — inconsistent
with that normalization by the factor `A_m`, the tacit normalization `∫ P̄_k P_k dΣ = A_m` already
met in the Clifford–Hermite norms (`Spherical/HermiteNorm.lean`).  Here the sphere integral stays,
and with `∫ M̄ M dσ = A_n` the constants are the source's.  Theorem 3's proof for `k = l` is the
one here; for `k ≠ l` the source's Proposition 1 on p. 285 computes with polar coordinates and the
orthogonality of spherical monogenics, as `gegenbauerInner_eq_smul_sphereInner` does.  Its norm
recursion (1.25) is stated "for `n > 1`" and holds from index `1`, as its own iteration uses.

## What is not here

Completeness — [DSS92, III.1.1.5, Theorem 1, p. 299], that the `C^α_s(M_k)` span a dense
subspace of `L²(B(1); (1 − |x|²)^α)` and so form a Hilbert sum of it — is proved in
`Ball/CliffordGegenbauerCompleteness.lean`.  The algebraic `D_α` of (1.6) is the definition;
its smooth form `(1 − |x|²)^{−α} ∂((1 − |x|²)^{α+1} f)` and Rodrigues' formula (1.9) on the open
ball are `Ball/CliffordGegenbauerRodrigues.lean`, and neither is needed here.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory Set

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-! ## The weight and the radial factor -/

/-- The radial profile of the ball weight: `(1 − r²)^α` for `r ≤ 1` and `0` beyond, so that
`ballWeight α |x|` is `(1 − |x|²)^α` on the closed unit ball — the source's `(1 + x²)^α` — and
`0` outside it. -/
def ballWeight (α r : ℝ) : ℝ := if r ≤ 1 then (1 - r ^ 2) ^ α else 0

theorem ballWeight_of_le {α r : ℝ} (h : r ≤ 1) : ballWeight α r = (1 - r ^ 2) ^ α := by
  simp [ballWeight, h]

theorem ballWeight_of_lt {α r : ℝ} (h : 1 < r) : ballWeight α r = 0 := by
  simp [ballWeight, not_le.2 h]

/-- **The radial moments of the ball weight** are Beta integrals: for `α > −1`,
`∫₀^∞ r^j (1 − r²)^α_{+} dr = Γ((j + 1)/2) Γ(α + 1) / (2 Γ((j + 1)/2 + α + 1))`, by `t = r²`
and `integral_rpow_mul_one_sub_rpow`. -/
theorem integral_pow_mul_ballWeight {α : ℝ} (hα : -1 < α) (j : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ j * ballWeight α r =
      Real.Gamma (((j : ℝ) + 1) / 2) * Real.Gamma (α + 1) /
        (2 * Real.Gamma (((j : ℝ) + 1) / 2 + α + 1)) := by
  set a : ℝ := ((j : ℝ) - 1) / 2 with ha
  set G : ℝ → ℝ := fun y => if y ≤ 1 then (1 / 2) * (y ^ a * (1 - y) ^ α) else 0 with hG
  have hsub : ∫ r in Ioi (0 : ℝ), r ^ j * ballWeight α r =
      ∫ r in Ioi (0 : ℝ), (2 * r ^ ((2 : ℝ) - 1)) • G (r ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : (0 : ℝ) < r := hr
    have h2 : r ^ (2 : ℝ) = r ^ 2 := by rw [Real.rpow_two]
    have h1 : r ^ ((2 : ℝ) - 1) = r := by norm_num
    simp only [smul_eq_mul, hG, h2, h1]
    by_cases hr1 : r ≤ 1
    · have hr2 : r ^ 2 ≤ 1 := by nlinarith
      rw [ballWeight_of_le hr1]
      simp only [hr2, ↓reduceIte]
      have hpow : (r ^ 2) ^ a = r ^ ((j : ℝ) - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
        congr 1
        rw [ha]; push_cast; ring
      rw [hpow]
      have hj : r ^ j = r * r ^ ((j : ℝ) - 1) := by
        rw [← Real.rpow_natCast, show (j : ℝ) = 1 + ((j : ℝ) - 1) by ring, Real.rpow_add hr0,
          Real.rpow_one]
        congr 2; ring
      rw [hj]
      ring
    · have hr1' : 1 < r := not_le.1 hr1
      have hr2 : ¬ r ^ 2 ≤ 1 := not_le.2 (by nlinarith)
      rw [ballWeight_of_lt hr1']
      simp only [hr2, ↓reduceIte]
      ring
  rw [hsub, integral_comp_rpow_Ioi_of_pos (g := G) (by norm_num : (0 : ℝ) < 2)]
  have hIoc : ∫ y in Ioi (0 : ℝ), G y = ∫ y in Ioc (0 : ℝ) 1, G y := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self fun y hy => ?_)
    have hy1 : 1 < y := by
      by_contra h
      exact hy.2 ⟨hy.1, not_lt.1 h⟩
    simp only [hG, not_le.2 hy1, ↓reduceIte]
  rw [hIoc, ← intervalIntegral.integral_of_le zero_le_one]
  have hcongr : ∫ y in (0 : ℝ)..1, G y = ∫ y in (0 : ℝ)..1, (1 / 2) * (y ^ a * (1 - y) ^ α) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le zero_le_one] at hy
    simp only [hG, hy.2, ↓reduceIte]
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  rw [hcongr, intervalIntegral.integral_const_mul,
    integral_rpow_mul_one_sub_rpow (by rw [ha]; linarith) hα]
  have e1 : a + 1 = ((j : ℝ) + 1) / 2 := by rw [ha]; ring
  have e2 : a + α + 2 = ((j : ℝ) + 1) / 2 + α + 1 := by rw [ha]; ring
  rw [e1, e2]
  ring

/-- The radial factor of the ball: `(1/2) B(m/2, α + 1) = Γ(m/2) Γ(α + 1) / (2 Γ(m/2 + α + 1))`,
the value of `∫₀¹ r^{m−1} (1 − r²)^α dr`. -/
def ballRadialFactor (α : ℝ) (m : ℕ) : ℝ :=
  Real.Gamma ((m : ℝ) / 2) * Real.Gamma (α + 1) / (2 * Real.Gamma ((m : ℝ) / 2 + α + 1))

/-- The radial factor is positive for `0 < m` and `α > −1`. -/
theorem ballRadialFactor_pos {α : ℝ} (hα : -1 < α) {m : ℕ} (hm : 0 < m) :
    0 < ballRadialFactor α m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := Real.Gamma_pos_of_pos (show (0 : ℝ) < (m : ℝ) / 2 by positivity)
  have h2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < α + 1 by linarith)
  have h3 := Real.Gamma_pos_of_pos (show (0 : ℝ) < (m : ℝ) / 2 + α + 1 by
    have : (0 : ℝ) < (m : ℝ) / 2 := by positivity
    linarith)
  unfold ballRadialFactor
  positivity

/-! ## Integrability on the ball -/

/-- The closed Euclidean ball `{|x| ≤ R}` of `EuclideanPoint n` is compact. -/
theorem isCompact_euclideanNorm_le (R : ℝ) :
    IsCompact {x : EuclideanPoint n | euclideanNorm x ≤ R} := by
  have h := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).image
    (euclideanSpaceEquiv n).continuous
  convert h using 1
  ext x
  constructor
  · intro hx
    refine ⟨(euclideanSpaceEquiv n).symm x, ?_, by simp⟩
    simpa [norm_euclideanSpaceEquiv_symm] using hx
  · rintro ⟨y, hy, rfl⟩
    simpa [euclideanNorm_euclideanSpaceEquiv] using hy

/-- The radial profile `r^{n−1} (1 − r²)^α_{+}` is integrable on `(0, 2)` for `α > −1`. -/
theorem integrableOn_pow_smul_ballWeight {α : ℝ} (hα : -1 < α) (j : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ j • ballWeight α r) (Ioo 0 2) := by
  have h1 : IntegrableOn (fun r : ℝ => r ^ j • ballWeight α r) (Ioc 0 1) := by
    have hii := (intervalIntegrable_one_sub_sq_rpow_zero_one hα).mul_continuousOn
      (continuous_pow j).continuousOn
    have hIoc := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hii
    refine hIoc.congr_fun (fun r hr => ?_) measurableSet_Ioc
    simp only [smul_eq_mul, ballWeight_of_le hr.2]
    ring
  have h2 : IntegrableOn (fun r : ℝ => r ^ j • ballWeight α r) (Ioo 1 2) := by
    refine (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioo 1 2)).congr_fun
      (fun r hr => ?_) measurableSet_Ioo
    simp [ballWeight_of_lt hr.1]
  refine (h1.union h2).mono_set fun r hr => ?_
  rcases le_or_gt r 1 with h | h
  · exact Or.inl ⟨hr.1, h⟩
  · exact Or.inr ⟨h, hr.2⟩

/-- The integrand of the ball pairing of two realized Clifford polynomials, in coordinates. -/
def ballTerm (α : ℝ) (P Q : CliffordPolynomial n) : EuclideanPoint n → EuclideanCliffordCoordinates n :=
  fun x => euclideanCliffordCoordinateEquiv n (ballWeight α (euclideanNorm x) •
    (cliffordConj (cliffordPolynomialRealize n P x) * cliffordPolynomialRealize n Q x))

/-- **Every ball pairing integrand is integrable**, for `0 < n` and `α > −1`: the weight is
integrable on the ball of radius `2` (its radial profile is), the polynomial part is continuous
on the compact closed ball, and both vanish outside the unit ball. -/
theorem integrable_ballTerm (hn : 0 < n) {α : ℝ} (hα : -1 < α) (P Q : CliffordPolynomial n) :
    Integrable (ballTerm α P Q) := by
  set G : EuclideanPoint n → EuclideanCliffordCoordinates n := fun x =>
    euclideanCliffordCoordinateEquiv n
      (cliffordConj (cliffordPolynomialRealize n P x) * cliffordPolynomialRealize n Q x)
  have hG : Continuous G := by
    have hmul : Continuous (cliffordCoordinateMul (n := n)) :=
      LinearMap.continuous_of_finiteDimensional _
    have hP := (cliffordPolynomialRealize_smooth P).continuous
    have hQ := (cliffordPolynomialRealize_smooth Q).continuous
    have h : G = fun x => cliffordCoordinateMul
        (cliffordConjCoordinates n (euclideanCliffordCoordinateEquiv n
          (cliffordPolynomialRealize n P x)))
        (euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n Q x)) := by
      funext x; simp [G, cliffordConjCoordinates_apply]
    have hP' : Continuous fun x => cliffordConjCoordinates n (euclideanCliffordCoordinateEquiv n
        (cliffordPolynomialRealize n P x)) := (cliffordConjCoordinates n).continuous.comp hP
    have hmP := hmul.comp hP'
    rw [h]
    exact hmP.clm_apply hQ
  have hterm : ballTerm α P Q = fun x => ballWeight α (euclideanNorm x) • G x := by
    funext x
    exact LinearEquiv.map_smul _ _ _
  set B : Set (EuclideanPoint n) := {x | euclideanNorm x < 2}
  have hsupp : Function.support (ballTerm α P Q) ⊆ B := by
    intro x hx
    by_contra hxB
    apply hx
    have hxB' : ¬ euclideanNorm x < 2 := hxB
    have : 1 < euclideanNorm x := by linarith [not_lt.1 hxB']
    simp [hterm, ballWeight_of_lt this]
  rw [← integrableOn_iff_integrable_of_support_subset hsupp]
  have hw : IntegrableOn (fun x : EuclideanPoint n => ballWeight α (euclideanNorm x)) B :=
    (integrableOn_radial_ball_iff hn).2 (integrableOn_pow_smul_ballWeight hα (n - 1))
  rw [hterm]
  exact hw.smul_continuousOn_of_subset hG.continuousOn
    (isOpen_lt continuous_euclideanNorm continuous_const).measurableSet
    (isCompact_euclideanNorm_le 2) fun x (hx : euclideanNorm x < 2) =>
      (show euclideanNorm x ≤ 2 from hx.le)

/-! ## The inner product on the ball -/

/-- **The weighted inner product on the unit ball** of [DSS92, III.1.1.2, p. 285]:
`⟨f, g⟩_α = ∫_{B(1)} f̄ g (1 − |x|²)^α dx`, Clifford-valued, computed coordinatewise
(the source's `(1 + x²)^α`). -/
def ballInner (α : ℝ) (f g : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanCliffordAlgebra n :=
  cliffordIntegral fun x => ballWeight α (euclideanNorm x) • (cliffordConj (f x) * g x)

/-- The ball inner product of two realized Clifford polynomials. -/
def gegenbauerInner (α : ℝ) (P Q : CliffordPolynomial n) : EuclideanCliffordAlgebra n :=
  ballInner α (cliffordPolynomialRealize n P) (cliffordPolynomialRealize n Q)

/-- The pairing of polynomials is the integral of a ball term. -/
theorem gegenbauerInner_eq (α : ℝ) (P Q : CliffordPolynomial n) :
    gegenbauerInner α P Q =
      (euclideanCliffordCoordinateEquiv n).symm (∫ x, ballTerm α P Q x) := rfl

/-- **The inner product is conjugate-symmetric**: `⟨f, g⟩_α‾ = ⟨g, f⟩_α`. -/
theorem cliffordConj_ballInner (α : ℝ) (f g : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    cliffordConj (ballInner α f g) = ballInner α g f := by
  rw [ballInner, cliffordConj_cliffordIntegral, ballInner]
  congr 1
  funext x
  rw [map_smul, cliffordConj_mul, cliffordConj_cliffordConj]

theorem cliffordConj_gegenbauerInner (α : ℝ) (P Q : CliffordPolynomial n) :
    cliffordConj (gegenbauerInner α P Q) = gegenbauerInner α Q P :=
  cliffordConj_ballInner _ _ _

section Bilinear

variable (hn : 0 < n) {α : ℝ} (hα : -1 < α)
include hn hα

/-- The pairing is additive in its second argument. -/
theorem gegenbauerInner_add_right (P Q₁ Q₂ : CliffordPolynomial n) :
    gegenbauerInner α P (Q₁ + Q₂) = gegenbauerInner α P Q₁ + gegenbauerInner α P Q₂ := by
  simp only [gegenbauerInner_eq, ← map_add]
  rw [← integral_add (integrable_ballTerm hn hα _ _) (integrable_ballTerm hn hα _ _)]
  congr 2
  funext x
  simp [ballTerm, map_add, mul_add, smul_add]

omit hn hα in
/-- The pairing is real-homogeneous in its second argument. -/
theorem gegenbauerInner_smul_right (P Q : CliffordPolynomial n) (c : ℝ) :
    gegenbauerInner α P (c • Q) = c • gegenbauerInner α P Q := by
  simp only [gegenbauerInner_eq, ← map_smul]
  rw [← integral_smul]
  congr 2
  funext x
  simp only [ballTerm, map_smul, Pi.smul_apply, mul_smul_comm, smul_comm c]

omit hn hα in
theorem gegenbauerInner_zero_right (P : CliffordPolynomial n) : gegenbauerInner α P 0 = 0 := by
  simpa using gegenbauerInner_smul_right P 0 0

omit hn hα in
theorem gegenbauerInner_zero_left (Q : CliffordPolynomial n) : gegenbauerInner α 0 Q = 0 := by
  rw [← cliffordConj_gegenbauerInner, gegenbauerInner_zero_right, map_zero]

omit hn hα in
theorem gegenbauerInner_smul_left (P Q : CliffordPolynomial n) (c : ℝ) :
    gegenbauerInner α (c • P) Q = c • gegenbauerInner α P Q := by
  rw [← cliffordConj_gegenbauerInner α Q, gegenbauerInner_smul_right, map_smul,
    cliffordConj_gegenbauerInner]

theorem gegenbauerInner_add_left (P₁ P₂ Q : CliffordPolynomial n) :
    gegenbauerInner α (P₁ + P₂) Q = gegenbauerInner α P₁ Q + gegenbauerInner α P₂ Q := by
  rw [← cliffordConj_gegenbauerInner α Q, gegenbauerInner_add_right hn hα, map_add,
    cliffordConj_gegenbauerInner, cliffordConj_gegenbauerInner]

theorem gegenbauerInner_sum_left {ι : Type*} (s : Finset ι) (P : ι → CliffordPolynomial n)
    (Q : CliffordPolynomial n) :
    gegenbauerInner α (∑ i ∈ s, P i) Q = ∑ i ∈ s, gegenbauerInner α (P i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gegenbauerInner_zero_left]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, gegenbauerInner_add_left hn hα, ih]

theorem gegenbauerInner_sum_right {ι : Type*} (s : Finset ι) (P : CliffordPolynomial n)
    (Q : ι → CliffordPolynomial n) :
    gegenbauerInner α P (∑ i ∈ s, Q i) = ∑ i ∈ s, gegenbauerInner α P (Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gegenbauerInner_zero_right]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, gegenbauerInner_add_right hn hα, ih]

end Bilinear

/-! ## Polar factorization -/

/-- **Polar factorization of the ball pairing**: for `0 < n`, `α > −1` and Clifford polynomials
`P`, `Q` homogeneous of degrees `k`, `l`,

`∫_{B(1)} P̄ Q (1 − |x|²)^α dx = (1/2) B((n + k + l)/2, α + 1) · ∫_{S^{n−1}} P̄ Q dσ`.

`P̄ Q` is homogeneous of degree `k + l`, so this is `integral_radial_smul_homogeneous` with the
ball weight, and `integral_pow_mul_ballWeight` evaluates the radial factor
([DSS92, III.1.1.2, Proposition 1, p. 285, and (1.26), p. 301]). -/
theorem gegenbauerInner_eq_smul_sphereInner (hn : 0 < n) {α : ℝ} (hα : -1 < α) {k l : ℕ}
    {P Q : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hQ : Q ∈ homogeneousCliffordSubmodule n l) :
    gegenbauerInner α P Q =
      ballRadialFactor α (n + k + l) • sphereInner (sphereRestrict n P) (sphereRestrict n Q) := by
  set f : EuclideanPoint n → EuclideanCliffordCoordinates n := fun x =>
    euclideanCliffordCoordinateEquiv n
      (cliffordConj (cliffordPolynomialRealize n P x) * cliffordPolynomialRealize n Q x)
  have hf : ∀ ω : unitSphere n, ∀ r : ℝ, 0 < r →
      f (r • euclideanSpaceEquiv n ω) = r ^ (k + l) • f (euclideanSpaceEquiv n ω) := by
    intro ω r _
    simp only [f, cliffordPolynomialRealize_smul_of_mem_homogeneous hP,
      cliffordPolynomialRealize_smul_of_mem_homogeneous hQ, map_smul, smul_mul_smul_comm,
      pow_add]
  have h := integral_radial_smul_homogeneous hn (ballWeight α) f (k + l) hf
  have hr : ∫ r in Ioi (0 : ℝ), r ^ (n - 1 + (k + l)) * ballWeight α r =
      ballRadialFactor α (n + k + l) := by
    rw [integral_pow_mul_ballWeight hα, ballRadialFactor]
    have : (((n - 1 + (k + l) : ℕ) : ℝ) + 1) = ((n + k + l : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hn]; push_cast; ring
    rw [this]
  rw [hr] at h
  rw [gegenbauerInner_eq]
  have hterm : ballTerm α P Q = fun x => ballWeight α (euclideanNorm x) • f x := by
    funext x
    exact LinearEquiv.map_smul _ _ _
  rw [hterm, h, map_smul, sphereInner, sphereIntegral]
  rfl

/-- The ratio of the ball and Gaussian radial factors,
`Γ(α + 1) / (2^{m/2} Γ(m/2 + α + 1))`. -/
def ballGaussianRatio (α : ℝ) (m : ℕ) : ℝ :=
  Real.Gamma (α + 1) / (2 ^ ((m : ℝ) / 2) * Real.Gamma ((m : ℝ) / 2 + α + 1))

/-- `(1/2) B(m/2, α + 1)` is the ratio times the Gaussian factor `2^{m/2−1} Γ(m/2)`. -/
theorem ballRadialFactor_eq_mul {α : ℝ} {m : ℕ} :
    ballRadialFactor α m = ballGaussianRatio α m * gaussianRadialFactor m := by
  rw [ballRadialFactor, ballGaussianRatio, gaussianRadialFactor, Real.rpow_sub (by norm_num),
    Real.rpow_one]
  have h2 : (0 : ℝ) < 2 ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  field_simp

/-- **The ball pairing is a multiple of the Gaussian pairing** on homogeneous polynomials: for
`0 < n`, `α > −1`, `P`, `Q` homogeneous of degrees `k`, `l` and `m = n + k + l`,
`⟨P, Q⟩_α = Γ(α + 1) / (2^{m/2} Γ(m/2 + α + 1)) · ⟨P, Q⟩_{e^{−|x|²/2}}`. -/
theorem gegenbauerInner_eq_smul_hermiteInner (hn : 0 < n) {α : ℝ} (hα : -1 < α) {k l : ℕ}
    {P Q : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hQ : Q ∈ homogeneousCliffordSubmodule n l) :
    gegenbauerInner α P Q = ballGaussianRatio α (n + k + l) • hermiteInner P Q := by
  rw [gegenbauerInner_eq_smul_sphereInner hn hα hP hQ, hermiteInner_eq_smul_sphereInner hn hP hQ,
    smul_smul, ballRadialFactor_eq_mul]

/-- The first `Γ`-recurrence of the ratio: `ρ_α(m) = (2α + m + 2) ρ_α(m + 2)` for `α > −1`. -/
theorem ballGaussianRatio_eq_mul {α : ℝ} (hα : -1 < α) (m : ℕ) :
    ballGaussianRatio α m = (2 * α + m + 2) * ballGaussianRatio α (m + 2) := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have hpos : (m : ℝ) / 2 + α + 1 ≠ 0 := by
    have : 0 < (m : ℝ) / 2 + α + 1 := by linarith
    exact this.ne'
  have hΓ : Real.Gamma ((m : ℝ) / 2 + α + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h2 : (0 : ℝ) < 2 ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  rw [ballGaussianRatio, ballGaussianRatio]
  have e1 : ((m + 2 : ℕ) : ℝ) / 2 = (m : ℝ) / 2 + 1 := by push_cast; ring
  rw [e1, Real.rpow_add (by norm_num), Real.rpow_one,
    show (m : ℝ) / 2 + 1 + α + 1 = ((m : ℝ) / 2 + α + 1) + 1 by ring, Real.Gamma_add_one hpos]
  have hq : (2 * α + m + 2) ≠ 0 := by
    have : 0 < 2 * α + m + 2 := by linarith
    exact this.ne'
  have e2 : (2 : ℝ) ^ ((m : ℝ) / 2) * 2 * (((m : ℝ) / 2 + α + 1) *
      Real.Gamma ((m : ℝ) / 2 + α + 1)) =
      (2 * α + m + 2) * (2 ^ ((m : ℝ) / 2) * Real.Gamma ((m : ℝ) / 2 + α + 1)) := by ring
  rw [e2, mul_div_assoc', mul_div_mul_left _ _ hq]

/-- The second `Γ`-recurrence of the ratio: `2(α + 1) ρ_α(m + 2) = ρ_{α+1}(m)`. -/
theorem mul_ballGaussianRatio_add_two {α : ℝ} (hα : -1 < α) (m : ℕ) :
    2 * (α + 1) * ballGaussianRatio α (m + 2) = ballGaussianRatio (α + 1) m := by
  have hα1 : α + 1 ≠ 0 := by linarith
  have h2 : (0 : ℝ) < 2 ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have hΓ : Real.Gamma ((m : ℝ) / 2 + α + 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [ballGaussianRatio, ballGaussianRatio]
  have e1 : ((m + 2 : ℕ) : ℝ) / 2 = (m : ℝ) / 2 + 1 := by push_cast; ring
  rw [e1, Real.rpow_add (by norm_num), Real.rpow_one,
    show (m : ℝ) / 2 + 1 + α + 1 = (m : ℝ) / 2 + α + 2 by ring,
    show (m : ℝ) / 2 + (α + 1) + 1 = (m : ℝ) / 2 + α + 2 by ring,
    show α + 1 + 1 = (α + 1) + 1 by ring, Real.Gamma_add_one hα1]
  field_simp

/-! ## The Gaussian `|x|²`-moment -/

/-- `2^{(j+2)/2−1} Γ((j+2)/2) = j · 2^{j/2−1} Γ(j/2)` for `0 < j`. -/
theorem gaussianRadialFactor_add_two {j : ℕ} (hj : 0 < j) :
    gaussianRadialFactor (j + 2) = j * gaussianRadialFactor j := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  rw [gaussianRadialFactor, gaussianRadialFactor]
  have e1 : ((j + 2 : ℕ) : ℝ) / 2 = (j : ℝ) / 2 + 1 := by push_cast; ring
  rw [e1, Real.Gamma_add_one (by positivity), show (j : ℝ) / 2 + 1 - 1 = ((j : ℝ) / 2 - 1) + 1 by
    ring, Real.rpow_add (by norm_num), Real.rpow_one]
  ring

/-- **The Gaussian `|x|²`-moment**: for `0 < n` and `R`, `Q` homogeneous of degrees `r`, `b`,
`⟨|x|² R, Q⟩ = (n + r + b) ⟨R, Q⟩` for the Gaussian pairing.  Both sides are multiples of the same
sphere pairing, `|x|² = 1` on the sphere. -/
theorem hermiteInner_polynomialRadiusSq_left (hn : 0 < n) {r b : ℕ}
    {R Q : CliffordPolynomial n}
    (hR : R ∈ homogeneousCliffordSubmodule n r) (hQ : Q ∈ homogeneousCliffordSubmodule n b) :
    hermiteInner (polynomialRadiusSq R) Q = ((n + r + b : ℕ) : ℝ) • hermiteInner R Q := by
  rw [hermiteInner_eq_smul_sphereInner hn (polynomialRadiusSq_mem_homogeneous hR) hQ,
    hermiteInner_eq_smul_sphereInner hn hR hQ, sphereRestrict_polynomialRadiusSq, smul_smul,
    show n + (r + 2) + b = (n + r + b) + 2 by ring, gaussianRadialFactor_add_two (by omega)]

/-! ## Adjointness of `D_α` and `∂` -/

section Adjoint

variable (hn : 0 < n) {β : ℝ} (hβ : -1 < β) {a b : ℕ} {P Q : CliffordPolynomial n}
  (hP : P ∈ homogeneousCliffordSubmodule n a) (hQ : Q ∈ homogeneousCliffordSubmodule n b)
include hn hβ hP hQ

/-- `⟨∂P, Q⟩_β = ρ_β(n + a + b − 1) ⟨∂P, Q⟩` for `P`, `Q` homogeneous of degrees `a`, `b`
(both sides vanish for `a = 0`). -/
theorem gegenbauerInner_polynomialDirac_left_eq :
    gegenbauerInner β (polynomialDirac P) Q =
      ballGaussianRatio β (n + a + b - 1) • hermiteInner (polynomialDirac P) Q := by
  rcases a with _ | a
  · rw [polynomialDirac_eq_zero_of_mem_homogeneous_zero hP, gegenbauerInner_zero_left,
      hermiteInner_zero_left, smul_zero]
  · have hD : polynomialDirac P ∈ homogeneousCliffordSubmodule n a := by
      simpa using polynomialDirac_mem_homogeneous hP
    rw [gegenbauerInner_eq_smul_hermiteInner hn hβ hD hQ,
      show n + (a + 1) + b - 1 = n + a + b by omega]

/-- `⟨P, ∂Q⟩_β = ρ_β(n + a + b − 1) ⟨P, ∂Q⟩` (both sides vanish for `b = 0`). -/
theorem gegenbauerInner_polynomialDirac_right_eq :
    gegenbauerInner β P (polynomialDirac Q) =
      ballGaussianRatio β (n + a + b - 1) • hermiteInner P (polynomialDirac Q) := by
  rcases b with _ | b
  · rw [polynomialDirac_eq_zero_of_mem_homogeneous_zero hQ, gegenbauerInner_zero_right,
      hermiteInner_zero_right, smul_zero]
  · have hD : polynomialDirac Q ∈ homogeneousCliffordSubmodule n b := by
      simpa using polynomialDirac_mem_homogeneous hQ
    rw [gegenbauerInner_eq_smul_hermiteInner hn hβ hP hD,
      show n + a + (b + 1) - 1 = n + a + b by omega]

/-- `⟨x² ∂P, Q⟩_β = ρ_β(n + a + b + 1) ⟨x² ∂P, Q⟩`. -/
theorem gegenbauerInner_position_position_dirac_eq :
    gegenbauerInner β (polynomialPosition (polynomialPosition (polynomialDirac P))) Q =
      ballGaussianRatio β (n + a + b + 1) •
        hermiteInner (polynomialPosition (polynomialPosition (polynomialDirac P))) Q := by
  rcases a with _ | a
  · have h0 : polynomialPosition (0 : CliffordPolynomial n) = 0 :=
      map_zero polynomialPositionLinearMap
    rw [polynomialDirac_eq_zero_of_mem_homogeneous_zero hP, h0, h0, gegenbauerInner_zero_left,
      hermiteInner_zero_left, smul_zero]
  · have hD : polynomialDirac P ∈ homogeneousCliffordSubmodule n a := by
      simpa using polynomialDirac_mem_homogeneous hP
    rw [gegenbauerInner_eq_smul_hermiteInner hn hβ
      (polynomialPosition_mem_homogeneous (polynomialPosition_mem_homogeneous hD)) hQ,
      show n + (a + 1 + 1) + b = n + (a + 1) + b + 1 by omega]

omit hβ in
/-- `⟨x² ∂P, Q⟩ = −(n + a + b − 1) ⟨∂P, Q⟩` for the Gaussian pairing: `x² = −|x|²` and the
`|x|²`-moment. -/
theorem hermiteInner_position_position_dirac :
    hermiteInner (polynomialPosition (polynomialPosition (polynomialDirac P))) Q =
      -(((n + a + b - 1 : ℕ) : ℝ) • hermiteInner (polynomialDirac P) Q) := by
  rcases a with _ | a
  · have h0 : polynomialPosition (0 : CliffordPolynomial n) = 0 :=
      map_zero polynomialPositionLinearMap
    rw [polynomialDirac_eq_zero_of_mem_homogeneous_zero hP, h0, h0, hermiteInner_zero_left,
      smul_zero, neg_zero]
  · have hD : polynomialDirac P ∈ homogeneousCliffordSubmodule n a := by
      simpa using polynomialDirac_mem_homogeneous hP
    have hxx : polynomialPosition (polynomialPosition (polynomialDirac P)) =
        -polynomialRadiusSq (polynomialDirac P) := by
      rw [polynomialRadiusSq_apply, neg_neg]
    rw [hxx, hermiteInner_neg_left, hermiteInner_polynomialRadiusSq_left hn hD hQ,
      show n + (a + 1) + b - 1 = n + a + b by omega]

/-- **Adjointness on homogeneous pieces**: `⟨D_β P, Q⟩_β = ⟨P, ∂Q⟩_{β+1}` for `P`, `Q`
homogeneous. -/
theorem gegenbauerInner_cliffordGegenbauerStep_of_mem_homogeneous :
    gegenbauerInner β (cliffordGegenbauerStep β P) Q =
      gegenbauerInner (β + 1) P (polynomialDirac Q) := by
  rw [cliffordGegenbauerStep_apply, gegenbauerInner_add_left hn hβ, gegenbauerInner_add_left hn hβ,
    gegenbauerInner_smul_left,
    gegenbauerInner_eq_smul_hermiteInner hn hβ (polynomialPosition_mem_homogeneous hP) hQ,
    gegenbauerInner_polynomialDirac_left_eq hn hβ hP hQ,
    gegenbauerInner_position_position_dirac_eq hn hβ hP hQ,
    hermiteInner_position_position_dirac hn hP hQ,
    gegenbauerInner_polynomialDirac_right_eq hn (by linarith : -1 < β + 1) hP hQ,
    hermiteInner_polynomialPosition_left,
    show n + (a + 1) + b = (n + a + b - 1) + 2 by omega,
    show n + a + b + 1 = (n + a + b - 1) + 2 by omega,
    ← mul_ballGaussianRatio_add_two hβ (n + a + b - 1),
    ballGaussianRatio_eq_mul hβ (n + a + b - 1)]
  module

end Adjoint

/-- **`D_α` is adjoint to `∂`** ([DSS92, III.1.1.3, Proposition 1, p. 286]): for `0 < n`,
`α > −1` and all Clifford polynomials `P`, `Q`,

`⟨D_α P, Q⟩_α = ⟨P, ∂Q⟩_{α+1}`,

i.e. `∫_{B(1)} (D_α P)‾ Q (1 − |x|²)^α = ∫_{B(1)} P̄ ∂Q (1 − |x|²)^{α+1}`.  The source's proof is
Stokes' theorem on the ball; here the homogeneous components reduce it to the Gaussian
adjointness (`gegenbauerInner_cliffordGegenbauerStep_of_mem_homogeneous`). -/
theorem gegenbauerInner_cliffordGegenbauerStep (hn : 0 < n) {α : ℝ} (hα : -1 < α)
    (P Q : CliffordPolynomial n) :
    gegenbauerInner α (cliffordGegenbauerStep α P) Q =
      gegenbauerInner (α + 1) P (polynomialDirac Q) := by
  obtain ⟨N₁, h₁⟩ := exists_sum_cliffordHomogeneousComponent P
  obtain ⟨N₂, h₂⟩ := exists_sum_cliffordHomogeneousComponent Q
  rw [← h₁ (max N₁ N₂) (le_max_left _ _), ← h₂ (max N₁ N₂) (le_max_right _ _), map_sum,
    gegenbauerInner_sum_left hn hα, ← polynomialDiracLinearMap_apply, map_sum,
    gegenbauerInner_sum_left hn (by linarith)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [gegenbauerInner_sum_right hn hα, gegenbauerInner_sum_right hn (by linarith)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [polynomialDiracLinearMap_apply]
  exact gegenbauerInner_cliffordGegenbauerStep_of_mem_homogeneous hn hα
    (cliffordHomogeneousComponent_mem a P) (cliffordHomogeneousComponent_mem b Q)

/-! ## The source's Proposition 1: `x^a M_k ⊥ x^b M_l` for `k ≠ l` -/

/-- **`x^a M_k ⊥ x^b M_l` on the ball for `k ≠ l`** ([DSS92, III.1.1.2, Proposition 1, p. 285]):
for `0 < n`, `α > −1` and homogeneous monogenic `M`, `N` of degrees `k ≠ l`,
`⟨x^a M, x^b N⟩_α = 0` for all `a`, `b` — the Gaussian orthogonality
`hermiteInner_polynomialPositionPower_eq_zero_of_ne` carried to the ball. -/
theorem gegenbauerInner_polynomialPositionPower_eq_zero_of_ne (hn : 0 < n) {α : ℝ} (hα : -1 < α)
    {k l : ℕ} {M N : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hMm : PolynomialMonogenic M)
    (hN : N ∈ homogeneousCliffordSubmodule n l) (hNm : PolynomialMonogenic N) (hkl : k ≠ l)
    (a b : ℕ) :
    gegenbauerInner α (polynomialPositionPower a M) (polynomialPositionPower b N) = 0 := by
  rw [gegenbauerInner_eq_smul_hermiteInner hn hα (polynomialPositionPower_mem_homogeneous a hM)
    (polynomialPositionPower_mem_homogeneous b hN),
    hermiteInner_polynomialPositionPower_eq_zero_of_ne hM hMm hN hNm hkl a b, smul_zero]

/-! ## Moving `D_α` across -/

/-- `⟨C^α_{s+1}(P), Q⟩_α = ⟨C^{α+1}_s(P), ∂Q⟩_{α+1}`. -/
theorem gegenbauerInner_cliffordGegenbauer_succ (hn : 0 < n) {α : ℝ} (hα : -1 < α) (s : ℕ)
    (P Q : CliffordPolynomial n) :
    gegenbauerInner α (cliffordGegenbauer α (s + 1) P) Q =
      gegenbauerInner (α + 1) (cliffordGegenbauer (α + 1) s P) (polynomialDirac Q) := by
  rw [cliffordGegenbauer_succ, gegenbauerInner_cliffordGegenbauerStep hn hα]

/-- **`⟨C^α_s(P), Q⟩_α = ⟨P, ∂^s Q⟩_{α+s}`**, for all Clifford polynomials `P`, `Q`. -/
theorem gegenbauerInner_cliffordGegenbauer (hn : 0 < n) {α : ℝ} (hα : -1 < α) (s : ℕ)
    (P Q : CliffordPolynomial n) :
    gegenbauerInner α (cliffordGegenbauer α s P) Q =
      gegenbauerInner (α + s) P ((polynomialDiracLinearMap ^ s) Q) := by
  induction s generalizing α Q with
  | zero => simp
  | succ s ih =>
      rw [gegenbauerInner_cliffordGegenbauer_succ hn hα, ih (by linarith), pow_succ,
        mul_apply_eq_comp, polynomialDiracLinearMap_apply]
      congr 1
      push_cast
      ring

/-- The product `∏_{u<t} K_{α+u}(t − u)` of the Dirac constants along `C^α_t → C^{α+t}_0`. -/
def gegenbauerDiracProduct (n : ℕ) (α : ℝ) (k t : ℕ) : ℝ :=
  ∏ u ∈ Finset.range t, gegenbauerDiracConstant n (α + u) k (t - u)

/-- `∏_{u<t+1} K_{α+u}(t + 1 − u) = K_α(t + 1) ∏_{u<t} K_{α+1+u}(t − u)`. -/
theorem gegenbauerDiracProduct_succ (α : ℝ) (k t : ℕ) :
    gegenbauerDiracProduct n α k (t + 1) =
      gegenbauerDiracConstant n α k (t + 1) * gegenbauerDiracProduct n (α + 1) k t := by
  rw [gegenbauerDiracProduct, Finset.prod_range_succ', gegenbauerDiracProduct, mul_comm]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun u _ => ?_
    rw [show t + 1 - (u + 1) = t - u by omega]
    congr 1
    push_cast
    ring

section Monogenic

variable {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
  (hMm : PolynomialMonogenic M)
include hM hMm

/-- `∂^t C^α_t(M) = ∏_{u<t} K_{α+u}(t − u) · M`. -/
theorem polynomialDirac_pow_cliffordGegenbauer (α : ℝ) (t : ℕ) :
    (polynomialDiracLinearMap ^ t) (cliffordGegenbauer α t M) =
      gegenbauerDiracProduct n α k t • M := by
  induction t generalizing α with
  | zero => simp [gegenbauerDiracProduct]
  | succ t ih =>
      rw [pow_succ, mul_apply_eq_comp, polynomialDiracLinearMap_apply,
        polynomialDirac_cliffordGegenbauer_succ hM hMm, map_smul, ih, smul_smul,
        gegenbauerDiracProduct_succ]

/-- `∂^j C^α_t(M) = 0` for `j > t`. -/
theorem polynomialDirac_pow_cliffordGegenbauer_of_lt (α : ℝ) {t j : ℕ} (h : t < j) :
    (polynomialDiracLinearMap ^ j) (cliffordGegenbauer α t M) = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 + t := ⟨j - t - 1, by omega⟩
  rw [pow_add, mul_apply_eq_comp, polynomialDirac_pow_cliffordGegenbauer hM hMm, map_smul,
    pow_succ, mul_apply_eq_comp, polynomialDiracLinearMap_apply,
    show polynomialDirac M = 0 from hMm, map_zero, smul_zero]

end Monogenic

/-! ## Orthogonality -/

/-- **Orthogonality of the Clifford–Gegenbauer polynomials** ([DSS92, III.1.1.4, Theorem 3,
p. 290]): for `0 < n`, `α > −1` and homogeneous monogenic `M`, `N` of degrees `k`, `l`,

`∫_{B(1)} C^α_s(M)‾ C^α_t(N) (1 − |x|²)^α dx = 0`  whenever `s ≠ t` or `k ≠ l`. -/
theorem gegenbauerInner_cliffordGegenbauer_eq_zero (hn : 0 < n) {α : ℝ} (hα : -1 < α)
    {k l s t : ℕ} {M N : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hMm : PolynomialMonogenic M)
    (hN : N ∈ homogeneousCliffordSubmodule n l) (hNm : PolynomialMonogenic N)
    (h : s ≠ t ∨ k ≠ l) :
    gegenbauerInner α (cliffordGegenbauer α s M) (cliffordGegenbauer α t N) = 0 := by
  rcases lt_trichotomy s t with hst | rfl | hst
  · rw [← cliffordConj_gegenbauerInner, gegenbauerInner_cliffordGegenbauer hn hα,
      polynomialDirac_pow_cliffordGegenbauer_of_lt hM hMm α hst, gegenbauerInner_zero_right,
      map_zero]
  · have hkl : k ≠ l := h.resolve_left (not_not.mpr rfl)
    have hαs : -1 < α + s := by
      have : (0 : ℝ) ≤ s := s.cast_nonneg
      linarith
    rw [gegenbauerInner_cliffordGegenbauer hn hα, polynomialDirac_pow_cliffordGegenbauer hN hNm,
      gegenbauerInner_smul_right, gegenbauerInner_eq_smul_hermiteInner hn hαs hM hN,
      hermiteInner_eq_zero_of_ne hM hMm hN hNm hkl, smul_zero, smul_zero]
  · rw [gegenbauerInner_cliffordGegenbauer hn hα,
      polynomialDirac_pow_cliffordGegenbauer_of_lt hN hNm α hst, gegenbauerInner_zero_right]

/-! ## The norms -/

/-- `K_α(2p + 1) = (2α + 2p + 2)(2p + N)`, `N = n + 2k`. -/
theorem gegenbauerDiracConstant_two_mul_add_one (α : ℝ) (k p : ℕ) :
    gegenbauerDiracConstant n α k (2 * p + 1) = (2 * α + 2 * p + 2) * (2 * p + (n + 2 * k : ℕ)) := by
  have h : ¬Even (2 * p + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one p)
  simp only [gegenbauerDiracConstant, h, ↓reduceIte]
  push_cast
  ring

/-- `K_α(2p + 2) = (2p + 2)(2α + 2p + 2 + N)`, `N = n + 2k`. -/
theorem gegenbauerDiracConstant_two_mul_add_two (α : ℝ) (k p : ℕ) :
    gegenbauerDiracConstant n α k (2 * p + 2) = (2 * p + 2) * (2 * α + 2 * p + 2 + (n + 2 * k : ℕ)) := by
  have h : Even (2 * p + 2) := ⟨p + 1, by ring⟩
  simp only [gegenbauerDiracConstant, h, ↓reduceIte]
  push_cast
  ring

/-- **The even products in closed form**:
`∏_{u<2p} K_{α+u}(2p − u) = 2^p p! ρ(N, p) ρ(2α + 2p + 2, p) ρ(2α + 2p + N, p)`
`= 2^{4p} p! (N/2)_p (α + p + 1)_p (α + p + N/2)_p`, `N = n + 2k`. -/
theorem gegenbauerDiracProduct_two_mul (α : ℝ) (k p : ℕ) :
    gegenbauerDiracProduct n α k (2 * p) =
      2 ^ p * p.factorial * gegenbauerRise ((n + 2 * k : ℕ) : ℝ) p *
        gegenbauerRise (2 * α + 2 * p + 2) p *
          gegenbauerRise (2 * α + 2 * p + (n + 2 * k : ℕ)) p := by
  induction p generalizing α with
  | zero => simp [gegenbauerDiracProduct]
  | succ p ih =>
      rw [show 2 * (p + 1) = 2 * p + 1 + 1 by ring, gegenbauerDiracProduct_succ,
        gegenbauerDiracProduct_succ, ih, show 2 * p + 1 + 1 = 2 * p + 2 by ring,
        gegenbauerDiracConstant_two_mul_add_two, gegenbauerDiracConstant_two_mul_add_one]
      have e1 : gegenbauerRise ((n + 2 * k : ℕ) : ℝ) (p + 1) =
          gegenbauerRise ((n + 2 * k : ℕ) : ℝ) p * (((n + 2 * k : ℕ) : ℝ) + 2 * p) :=
        gegenbauerRise_succ _ _
      have e2 : gegenbauerRise (2 * α + 2 * ((p + 1 : ℕ) : ℝ) + 2) (p + 1) =
          (2 * α + 2 * p + 4) * gegenbauerRise (2 * (α + 1 + 1) + 2 * p + 2) p := by
        rw [gegenbauerRise_succ_left]; congr 1
        · push_cast; ring
        · congr 1; push_cast; ring
      have e3 : gegenbauerRise (2 * α + 2 * ((p + 1 : ℕ) : ℝ) + ((n + 2 * k : ℕ) : ℝ)) (p + 1) =
          (2 * α + 2 * p + 2 + ((n + 2 * k : ℕ) : ℝ)) *
            gegenbauerRise (2 * (α + 1 + 1) + 2 * p + ((n + 2 * k : ℕ) : ℝ)) p := by
        rw [gegenbauerRise_succ_left]; congr 1
        · push_cast; ring
        · congr 1; push_cast; ring
      rw [e1, e2, e3, Nat.factorial_succ]
      push_cast
      ring

/-- The odd products: `∏_{u<2p+1} K_{α+u}(2p + 1 − u) = (2α + 2p + 2)(2p + N)
∏_{u<2p} K_{α+1+u}(2p − u)`. -/
theorem gegenbauerDiracProduct_two_mul_add_one (α : ℝ) (k p : ℕ) :
    gegenbauerDiracProduct n α k (2 * p + 1) =
      (2 * α + 2 * p + 2) * (2 * p + (n + 2 * k : ℕ)) *
        gegenbauerDiracProduct n (α + 1) k (2 * p) := by
  rw [gegenbauerDiracProduct_succ, gegenbauerDiracConstant_two_mul_add_one]

section Monogenic

variable {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
  (hMm : PolynomialMonogenic M)
include hM hMm

/-- **The norm recursion, iterated**: `⟨C^α_s M, C^α_s M⟩_α = ∏_{u<s} K_{α+u}(s − u) ·
⟨M, M⟩_{α+s}` ([DSS92, III.1.1.5, (1.25), p. 301]). -/
theorem gegenbauerInner_cliffordGegenbauer_self (hn : 0 < n) {α : ℝ} (hα : -1 < α) (s : ℕ) :
    gegenbauerInner α (cliffordGegenbauer α s M) (cliffordGegenbauer α s M) =
      gegenbauerDiracProduct n α k s • gegenbauerInner (α + s) M M := by
  rw [gegenbauerInner_cliffordGegenbauer hn hα, polynomialDirac_pow_cliffordGegenbauer hM hMm,
    gegenbauerInner_smul_right]

/-- **The norms as sphere integrals**: for `0 < n`, `α > −1` and `N = n + 2k`,
`⟨C^α_s M, C^α_s M⟩_α = ∏_{u<s} K_{α+u}(s − u) · Γ(N/2) Γ(α + s + 1) / (2 Γ(N/2 + α + s + 1)) ·
∫_{S^{n−1}} M̄ M dσ`. -/
theorem gegenbauerInner_cliffordGegenbauer_self_eq_smul_sphereInner (hn : 0 < n) {α : ℝ}
    (hα : -1 < α) (s : ℕ) :
    gegenbauerInner α (cliffordGegenbauer α s M) (cliffordGegenbauer α s M) =
      (gegenbauerDiracProduct n α k s * ballRadialFactor (α + s) (n + 2 * k)) •
        sphereInner (sphereRestrict n M) (sphereRestrict n M) := by
  have hαs : -1 < α + s := by
    have : (0 : ℝ) ≤ s := s.cast_nonneg
    linarith
  rw [gegenbauerInner_cliffordGegenbauer_self hM hMm hn hα,
    gegenbauerInner_eq_smul_sphereInner hn hαs hM hM, smul_smul, show n + k + k = n + 2 * k by ring]

/-- **The norms, even index** ([DSS92, III.1.1.5, Theorem 2 (i), p. 300]): for `0 < n`, `α > −1`
and `N = n + 2k`, `⟨C^α_{2p} M, C^α_{2p} M⟩_α =
2^p p! ρ(N, p) ρ(2α + 2p + 2, p) ρ(2α + 2p + N, p) · Γ(N/2) Γ(α + 2p + 1) / (2 Γ(N/2 + α + 2p + 1))
· ∫ M̄ M dσ`, with `ρ(y, p) = 2^p (y/2)_p`. -/
theorem gegenbauerInner_cliffordGegenbauer_two_mul_self (hn : 0 < n) {α : ℝ} (hα : -1 < α)
    (p : ℕ) :
    gegenbauerInner α (cliffordGegenbauer α (2 * p) M) (cliffordGegenbauer α (2 * p) M) =
      (2 ^ p * p.factorial * gegenbauerRise ((n + 2 * k : ℕ) : ℝ) p *
          gegenbauerRise (2 * α + 2 * p + 2) p *
            gegenbauerRise (2 * α + 2 * p + (n + 2 * k : ℕ)) p *
          ballRadialFactor (α + 2 * p) (n + 2 * k)) •
        sphereInner (sphereRestrict n M) (sphereRestrict n M) := by
  rw [gegenbauerInner_cliffordGegenbauer_self_eq_smul_sphereInner hM hMm hn hα,
    gegenbauerDiracProduct_two_mul]
  push_cast
  rfl

/-- **The norms, odd index** ([DSS92, III.1.1.5, Theorem 2 (ii), p. 300]): for `0 < n`, `α > −1`
and `N = n + 2k`, `⟨C^α_{2p+1} M, C^α_{2p+1} M⟩_α = (2α + 2p + 2)(2p + N) ·
2^p p! ρ(N, p) ρ(2α + 2p + 4, p) ρ(2α + 2p + 2 + N, p) · Γ(N/2) Γ(α + 2p + 2) /
(2 Γ(N/2 + α + 2p + 2)) · ∫ M̄ M dσ`. -/
theorem gegenbauerInner_cliffordGegenbauer_two_mul_add_one_self (hn : 0 < n) {α : ℝ}
    (hα : -1 < α) (p : ℕ) :
    gegenbauerInner α (cliffordGegenbauer α (2 * p + 1) M) (cliffordGegenbauer α (2 * p + 1) M) =
      ((2 * α + 2 * p + 2) * (2 * p + (n + 2 * k : ℕ)) *
          (2 ^ p * p.factorial * gegenbauerRise ((n + 2 * k : ℕ) : ℝ) p *
            gegenbauerRise (2 * (α + 1) + 2 * p + 2) p *
              gegenbauerRise (2 * (α + 1) + 2 * p + (n + 2 * k : ℕ)) p) *
          ballRadialFactor (α + (2 * p + 1)) (n + 2 * k)) •
        sphereInner (sphereRestrict n M) (sphereRestrict n M) := by
  rw [gegenbauerInner_cliffordGegenbauer_self_eq_smul_sphereInner hM hMm hn hα,
    gegenbauerDiracProduct_two_mul_add_one, gegenbauerDiracProduct_two_mul]
  push_cast
  rfl

omit hM hMm in
/-- The Dirac constants are positive for `α > −1`, `0 < n` and `t ≥ 1`. -/
theorem gegenbauerDiracConstant_pos (hn : 0 < n) {α : ℝ} (hα : -1 < α) (k t : ℕ) (ht : 0 < t) :
    0 < gegenbauerDiracConstant n α k t := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  unfold gegenbauerDiracConstant
  split_ifs
  · exact mul_pos (by linarith) (by linarith)
  · exact mul_pos (by linarith) (by linarith)

omit hM hMm in
/-- The products of Dirac constants are positive for `α > −1` and `0 < n`. -/
theorem gegenbauerDiracProduct_pos (hn : 0 < n) {α : ℝ} (hα : -1 < α) (k t : ℕ) :
    0 < gegenbauerDiracProduct n α k t := by
  refine Finset.prod_pos fun u hu => gegenbauerDiracConstant_pos hn ?_ k _ ?_
  · have : (0 : ℝ) ≤ u := u.cast_nonneg
    linarith
  · have := Finset.mem_range.1 hu
    omega

/-- **The norms are positive**: for `0 < n`, `α > −1` and `M ≠ 0`, the scalar part of
`⟨C^α_s M, C^α_s M⟩_α` is positive, so every `C^α_s(M)` can be normalized. -/
theorem cliffordScalarCoord_gegenbauerInner_cliffordGegenbauer_self_pos (hn : 0 < n) {α : ℝ}
    (hα : -1 < α) (hM0 : M ≠ 0) (s : ℕ) :
    0 < cliffordScalarCoord n
      (gegenbauerInner α (cliffordGegenbauer α s M) (cliffordGegenbauer α s M)) := by
  have hαs : -1 < α + s := by
    have : (0 : ℝ) ≤ s := s.cast_nonneg
    linarith
  rw [gegenbauerInner_cliffordGegenbauer_self_eq_smul_sphereInner hM hMm hn hα, map_smul,
    smul_eq_mul, ← sphereScalarInner_eq_cliffordScalarCoord_sphereInner
      (continuous_sphereCoordinates_sphereRestrict M)
      (continuous_sphereCoordinates_sphereRestrict M)]
  have hσ : 0 < sphereScalarInner (sphereRestrict n M) (sphereRestrict n M) :=
    sphereScalarInner_self_pos (continuous_sphereCoordinates_sphereRestrict M)
      fun h => hM0 (eq_zero_of_sphereRestrict_eq_zero hn hM h)
  have hP := gegenbauerDiracProduct_pos hn hα k s
  have hB := ballRadialFactor_pos hαs (show 0 < n + 2 * k by omega)
  positivity

end Monogenic

/-! ## The norms in `Γ` form -/

/-- `Γ(y/2) ρ(y, p) = 2^p Γ(y/2 + p)` for `y > 0`. -/
theorem gamma_mul_gegenbauerRise {y : ℝ} (hy : 0 < y) (p : ℕ) :
    Real.Gamma (y / 2) * gegenbauerRise y p = 2 ^ p * Real.Gamma (y / 2 + p) := by
  induction p with
  | zero => simp
  | succ p ih =>
      have hpos : y / 2 + p ≠ 0 := by
        have : (0 : ℝ) ≤ p := p.cast_nonneg
        have : 0 < y / 2 + p := by linarith
        exact this.ne'
      rw [gegenbauerRise_succ, ← mul_assoc, ih, Nat.cast_succ,
        show y / 2 + ((p : ℝ) + 1) = (y / 2 + p) + 1 by ring, Real.Gamma_add_one hpos, pow_succ]
      ring

/-- `ρ(y, p) = 2^p Γ(y/2 + p) / Γ(y/2)` for `y > 0`. -/
theorem gegenbauerRise_eq_gamma_div {y : ℝ} (hy : 0 < y) (p : ℕ) :
    gegenbauerRise y p = 2 ^ p * Real.Gamma (y / 2 + p) / Real.Gamma (y / 2) := by
  have hΓ : Real.Gamma (y / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [eq_div_iff hΓ, mul_comm, gamma_mul_gegenbauerRise hy]

section Monogenic

variable {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
  (hMm : PolynomialMonogenic M)
include hM hMm

/-- **[DSS92, III.1.1.5, Theorem 2 (i), p. 300], in the source's `Γ` form**: for `0 < n`,
`α > −1`, `N = n + 2k` and `α + p + N/2 > 0` (automatic for `p ≥ 1`),

`⟨C^α_{2p} M, C^α_{2p} M⟩_α =
2^{4p} p! Γ(α + 2p + 1)² Γ(N/2 + p) / (2 Γ(α + p + 1) Γ(α + p + N/2) (α + 2p + N/2)) · ∫ M̄ M dσ`.

The source has `π^{m/2}/Γ(m/2) = A_m/2` in place of `(1/2) ∫ M̄ M dσ`. -/
theorem gegenbauerInner_cliffordGegenbauer_two_mul_self_eq_gamma (hn : 0 < n) {α : ℝ}
    (hα : -1 < α) (p : ℕ) (hp : 0 < α + p + ((n + 2 * k : ℕ) : ℝ) / 2) :
    gegenbauerInner α (cliffordGegenbauer α (2 * p) M) (cliffordGegenbauer α (2 * p) M) =
      (2 ^ (4 * p) * p.factorial * Real.Gamma (α + 2 * p + 1) ^ 2 *
          Real.Gamma (((n + 2 * k : ℕ) : ℝ) / 2 + p) /
        (2 * Real.Gamma (α + p + 1) * Real.Gamma (α + p + ((n + 2 * k : ℕ) : ℝ) / 2) *
          (α + 2 * p + ((n + 2 * k : ℕ) : ℝ) / 2))) •
        sphereInner (sphereRestrict n M) (sphereRestrict n M) := by
  rw [gegenbauerInner_cliffordGegenbauer_two_mul_self hM hMm hn hα]
  congr 1
  rw [ballRadialFactor]
  set N : ℝ := ((n + 2 * k : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast (show 0 < n + 2 * k by omega)
  have hp0 : (0 : ℝ) ≤ p := p.cast_nonneg
  have hc : α + 2 * p + N / 2 ≠ 0 := by linarith
  have h4 : Real.Gamma (N / 2 + (α + 2 * p) + 1) = (α + 2 * p + N / 2) *
      Real.Gamma (α + 2 * p + N / 2) := by
    rw [show N / 2 + (α + 2 * p) + 1 = (α + 2 * p + N / 2) + 1 by ring, Real.Gamma_add_one hc]
  have hΓ1 : Real.Gamma (N / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hΓ2 : Real.Gamma (α + p + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓ3 : Real.Gamma (α + p + N / 2) ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  have hΓ4 : Real.Gamma (α + 2 * p + N / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [gegenbauerRise_eq_gamma_div hN0, gegenbauerRise_eq_gamma_div (by linarith),
    gegenbauerRise_eq_gamma_div (by linarith), h4,
    show (2 * α + 2 * p + 2) / 2 = α + p + 1 by ring,
    show α + p + 1 + p = α + 2 * p + 1 by ring,
    show (2 * α + 2 * p + N) / 2 = α + p + N / 2 by ring,
    show α + p + N / 2 + p = α + 2 * p + N / 2 by ring,
    show (2 : ℝ) ^ (4 * p) = 2 ^ p * 2 ^ p * 2 ^ p * 2 ^ p by
      rw [← pow_add, ← pow_add, ← pow_add]; ring_nf]
  set G1 := Real.Gamma (N / 2)
  set G2 := Real.Gamma (N / 2 + p)
  set G3 := Real.Gamma (α + p + 1)
  set G4 := Real.Gamma (α + 2 * p + 1)
  set G5 := Real.Gamma (α + p + N / 2)
  set G6 := Real.Gamma (α + 2 * p + N / 2)
  field_simp

/-- **[DSS92, III.1.1.5, Theorem 2 (ii), p. 300], in the source's `Γ` form**: for `0 < n`,
`α > −1` and `N = n + 2k`,

`⟨C^α_{2p+1} M, C^α_{2p+1} M⟩_α = 2^{4p+2} p! Γ(α + 2p + 2)² Γ(N/2 + p + 1) /
(2 Γ(α + p + 1) Γ(α + p + 1 + N/2) (α + 2p + 1 + N/2)) · ∫ M̄ M dσ`. -/
theorem gegenbauerInner_cliffordGegenbauer_two_mul_add_one_self_eq_gamma (hn : 0 < n) {α : ℝ}
    (hα : -1 < α) (p : ℕ) :
    gegenbauerInner α (cliffordGegenbauer α (2 * p + 1) M) (cliffordGegenbauer α (2 * p + 1) M) =
      (2 ^ (4 * p + 2) * p.factorial * Real.Gamma (α + 2 * p + 2) ^ 2 *
          Real.Gamma (((n + 2 * k : ℕ) : ℝ) / 2 + p + 1) /
        (2 * Real.Gamma (α + p + 1) * Real.Gamma (α + p + 1 + ((n + 2 * k : ℕ) : ℝ) / 2) *
          (α + 2 * p + 1 + ((n + 2 * k : ℕ) : ℝ) / 2))) •
        sphereInner (sphereRestrict n M) (sphereRestrict n M) := by
  rw [gegenbauerInner_cliffordGegenbauer_two_mul_add_one_self hM hMm hn hα]
  congr 1
  rw [ballRadialFactor]
  set N : ℝ := ((n + 2 * k : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast (show 0 < n + 2 * k by omega)
  have hp0 : (0 : ℝ) ≤ p := p.cast_nonneg
  have hc : α + 2 * p + 1 + N / 2 ≠ 0 := by linarith
  have h4 : Real.Gamma (N / 2 + (α + (2 * p + 1)) + 1) = (α + 2 * p + 1 + N / 2) *
      Real.Gamma (α + 2 * p + 1 + N / 2) := by
    rw [show N / 2 + (α + (2 * p + 1)) + 1 = (α + 2 * p + 1 + N / 2) + 1 by ring,
      Real.Gamma_add_one hc]
  have h5 : Real.Gamma (α + 2 * p + 2) = (α + 2 * p + 1) * Real.Gamma (α + 2 * p + 1) := by
    rw [show α + 2 * p + 2 = (α + 2 * p + 1) + 1 by ring, Real.Gamma_add_one (by linarith)]
  have h6 : Real.Gamma (N / 2 + p + 1) = (N / 2 + p) * Real.Gamma (N / 2 + p) := by
    rw [Real.Gamma_add_one (by positivity)]
  have hΓ1 : Real.Gamma (N / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hΓ2 : Real.Gamma (α + 1 + p + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓ2' : Real.Gamma (α + p + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓ3 : Real.Gamma (α + 1 + p + N / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓ4 : Real.Gamma (α + 2 * p + 1 + N / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h7 : Real.Gamma (α + 1 + p + 1) = (α + p + 1) * Real.Gamma (α + p + 1) := by
    rw [show α + 1 + p + 1 = (α + p + 1) + 1 by ring, Real.Gamma_add_one (by linarith)]
  rw [gegenbauerRise_eq_gamma_div hN0, gegenbauerRise_eq_gamma_div (by linarith),
    gegenbauerRise_eq_gamma_div (by linarith), h4,
    show (2 * (α + 1) + 2 * p + 2) / 2 = α + 1 + p + 1 by ring,
    show α + 1 + p + 1 + p = α + 2 * p + 2 by ring,
    show (2 * (α + 1) + 2 * p + N) / 2 = α + 1 + p + N / 2 by ring,
    show α + 1 + p + N / 2 + p = α + 2 * p + 1 + N / 2 by ring,
    show α + (2 * (p : ℝ) + 1) + 1 = α + 2 * p + 2 by ring, h7, h6,
    show α + 1 + p + N / 2 = α + p + 1 + N / 2 by ring,
    show (2 : ℝ) ^ (4 * p + 2) = 2 ^ p * 2 ^ p * 2 ^ p * 2 ^ p * 4 by
      rw [← pow_add, ← pow_add, ← pow_add]; ring_nf]
  set G1 := Real.Gamma (N / 2)
  set G2 := Real.Gamma (N / 2 + p)
  set G3 := Real.Gamma (α + p + 1)
  set G4 := Real.Gamma (α + 2 * p + 2)
  set G5 := Real.Gamma (α + p + 1 + N / 2)
  set G6 := Real.Gamma (α + 2 * p + 1 + N / 2)
  have hΓ5 : G5 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hd : α + p + 1 ≠ 0 := by linarith
  have hd' : N / 2 + p ≠ 0 := by positivity
  field_simp
  ring

end Monogenic

/-! ## `⟨1, 1⟩_α` -/

/-- **`⟨1, 1⟩_α = π^{n/2} Γ(α + 1) / Γ(n/2 + α + 1)`** for `0 < n` and `α > −1`, the weighted
volume of the unit ball; at `α = 0` it is `π^{n/2}/Γ(n/2 + 1)`, the volume of `B(1)`, and at
`n = 1` it is `√π Γ(α + 1)/Γ(α + 3/2) = ∫_{−1}^{1} (1 − t²)^α dt` (`integral_gegenbauerWeight`
with `μ = α + 1/2`). -/
theorem gegenbauerInner_one_one (hn : 0 < n) {α : ℝ} (hα : -1 < α) :
    gegenbauerInner α (CliffordPolynomial.ofClifford 1)
        (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra n)) =
      (Real.sqrt Real.pi ^ n * Real.Gamma (α + 1) / Real.Gamma ((n : ℝ) / 2 + α + 1)) •
        (1 : EuclideanCliffordAlgebra n) := by
  have h1 := CliffordPolynomial.ofClifford_mem_degree_zero (1 : EuclideanCliffordAlgebra n)
  have hS : sphereRestrict n (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra n)) =
      fun _ => 1 := by
    funext u
    simp [sphereRestrict, CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul]
  rw [gegenbauerInner_eq_smul_sphereInner hn hα h1 h1, hS, sphereInner_const, smul_smul,
    cliffordConj_one, one_mul, sphereMeasure_real_univ_eq_two_mul, ballRadialFactor,
    show n + 0 + 0 = n by rfl]
  congr 1
  have hΓ : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp

/-- **The normalization check**: the polar route gives `∫_{B(1)} dx = π^{n/2}/Γ(n/2 + 1)`, the
volume of the unit ball that mathlib computes independently (`EuclideanSpace.volume_closedBall`,
through the `ℓ²` unit ball and `Γ`-integrals).  A wrong radial factor would break it. -/
theorem integral_ballWeight_zero_eq_volume (hn : 0 < n) :
    ∫ x : EuclideanPoint n, ballWeight 0 (euclideanNorm x) =
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [EuclideanSpace.volume_closedBall, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity), Fintype.card_fin, integral_radial hn]
  simp only [smul_eq_mul]
  rw [integral_pow_mul_ballWeight (by norm_num), sphereMeasure_real_univ_eq_two_mul]
  have e : (((n - 1 : ℕ) : ℝ) + 1) / 2 = (n : ℝ) / 2 := by
    rw [Nat.cast_sub hn]; push_cast; ring
  rw [e, show (0 : ℝ) + 1 = 1 by norm_num, Real.Gamma_one,
    show (n : ℝ) / 2 + 0 + 1 = (n : ℝ) / 2 + 1 by ring]
  have hΓ : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hΓ' : Real.Gamma ((n : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp

/-! ## The printed norm of the source -/

/-- **[DSS92, III.1.1.5, (1.26), p. 301], as printed, fails**: the printed
`⟨P_k, P_k⟩_α = (1/2) A_n B(n/2 + k, α + 1)`, `A_n = σ(S^{n−1})`, `B(a, b) = Γ(a)Γ(b)/Γ(a + b)`, for
`P_k` normalized on p. 290 by `∫_{S^{n−1}} P̄_k P_k dσ = 1`, puts `A_n` where the normalization
gives `1` (`gegenbauerInner_eq_smul_sphereInner`).  For `0 < n`, `α > −1` and `A_n ≠ 1` it fails,
here for a constant `P_0`. -/
theorem not_forall_gegenbauerInner_self_eq_printed (hn : 0 < n) {α : ℝ} (hα : -1 < α)
    (hA : (sphereMeasure n).real univ ≠ 1) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial n), P ∈ homogeneousMonogenicSubmodule n k →
      sphereInner (sphereRestrict n P) (sphereRestrict n P) = 1 →
        gegenbauerInner α P P = ((1 / 2) * (sphereMeasure n).real univ *
          (Real.Gamma ((n : ℝ) / 2 + k) * Real.Gamma (α + 1) /
            Real.Gamma ((n : ℝ) / 2 + k + (α + 1)))) • 1 := by
  intro H
  obtain ⟨P, hP, h1⟩ := exists_mem_homogeneousMonogenicSubmodule_zero_sphereInner_self_eq_one hn
  have h := H 0 P hP h1
  have hP0 := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  rw [gegenbauerInner_eq_smul_sphereInner hn hα hP0 hP0, h1] at h
  have h' := smul_left_injective ℝ (one_ne_zero (α := EuclideanCliffordAlgebra n)) h
  have hpos := ballRadialFactor_pos hα (m := n + 0 + 0) (by omega)
  simp only [add_zero, Nat.cast_zero] at h' hpos
  rw [ballRadialFactor] at h' hpos
  have hG : Real.Gamma ((n : ℝ) / 2 + (α + 1)) = Real.Gamma ((n : ℝ) / 2 + α + 1) := by ring_nf
  rw [hG] at h'
  field_simp at h'
  have hΓ : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (((n : ℝ) + 2 * α + 2) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)).ne'
  rw [div_left_inj₀ hG2] at h'
  exact hA (mul_left_cancel₀ hΓ (by rw [mul_one]; exact h'.symm))

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.CauchyBall

/-!
# The mean-value theorem through Cauchy's integral formula

The proofs of [BDS82, 9.5, 9.7 and 9.8, pp. 53–55] rest on two computations with the Cauchy
kernel on a sphere centred at the point of evaluation, which this module proves in the library's
model `ℝ^{n+1}`, `Cl_{0,n+1}`, `D = ∑ eᵢ ∂ᵢ`, `E(z) = −z/(σ(S^n) |z|^{n+1})`, `dσ = ω dS`:

* **the Cauchy integral about the centre is the spherical mean**,
  `∫_{|y − c| = R} E(y − c) dσ_y f(y) = σ(S^n)⁻¹ ∫_{S^n} f(c + Rω) dσ(ω)` for every `f` and
  `R > 0` (`ballFluxMul_fundamentalSolution_center`), the step "introducing spherical coordinates
  the first integral becomes `(1/ω_{m+1}) ∫_{S^m} f(x + R″ω) dS_ω`" of [BDS82, 9.8, proof, p. 55];
  hence, for `f` continuous near `c`,
  `lim_{R → 0+} ∫_{|y − c| = R} E(y − c) dσ_y f(y) = f(c)` [BDS82, 9.5, proof, p. 54]
  (`tendsto_ballFluxMul_fundamentalSolution_center`), and, for `f` continuous outside a ball with
  limit `A` at infinity, `lim_{R → ∞} ∫_{|y − c| = R} E(y − c) dσ_y f(y) = A` [BDS82, 9.8, proof,
  p. 55] (`tendsto_ballFluxMul_fundamentalSolution_center_atTop`);
* **Stokes' theorem with the weight `y − c`**: the right Dirac derivative of `y ↦ y − c` is
  `∑ᵢ eᵢ eᵢ = −(n + 1)` (`smoothRightDirac_ι_sub`), the library's form of the book's
  `(ū − ā) D_u = m + 1`, so
  `∫_{|y − c| = R} (y − c) dσ_y f(y) = ∫_{|y − c| < R} (−(n + 1) f(y) + (y − c) D f(y)) dy`
  for `f` of class `C¹` near the closed ball (`ballFluxMul_ι_sub_eq_integral`).

Together with Cauchy's integral formula at the centre (`ballFluxMul_fundamentalSolution_sub`) these
give **the mean-value theorem [BDS82, 9.7, p. 54] by the book's own proof**,
`f(c) = (n + 1)/(R^{n+1} σ(S^n)) ∫_{|y − c| < R} f(y) dy` for `f` left monogenic of class `C¹`
near the closed ball (`cliffordCoordinates_eq_smul_setIntegral_euclideanBall`): on the sphere
`E(y − c) = −(y − c)/(σ(S^n) R^{n+1})`.  The library's other proof
(`eq_smul_cliffordIntegral_of_smoothDirac_eqOn_zero`, `Harmonic/MonogenicMeanValue.lean`) goes
through harmonic functions and asks for `C²`; this one asks for `C¹`, the book's hypothesis, and
holds for every `n + 1 ≥ 1`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-- On the sphere of radius `R > 0` the fundamental solution is a multiple of the unit normal:
`E(Rω) = −σ(S^n)⁻¹ R^{−n} ω`. -/
theorem fundamentalSolution_smul_euclideanSpaceEquiv {R : ℝ} (hR : 0 < R)
    (u : unitSphere (n + 1)) :
    fundamentalSolution (n + 1) (R • 𝔢 u) =
      (-((sphereMeasure (n + 1)).real univ)⁻¹ * (R ^ n)⁻¹) • ι (𝔢 u) := by
  rw [fundamentalSolution, cauchyKernel_smul hR,
    cauchyKernel_eq_ι_of_normSq_eq_one (sum_sq_euclideanSpaceEquiv u), smul_smul,
    show (1 : ℝ) - ((n + 1 : ℕ) : ℝ) = -(n : ℝ) by push_cast; ring,
    Real.rpow_neg hR.le, Real.rpow_natCast]

/-- **The Cauchy integral about the centre is the spherical mean** [BDS82, 9.8, proof, p. 55]:
`∫_{|y − c| = R} E(y − c) dσ_y f(y) = σ(S^n)⁻¹ ∫_{S^n} f(c + Rω) dσ(ω)` for every `f` and `R > 0`,
since `E(Rω) dσ = σ(S^n)⁻¹ R^{−n} ω ω̄ R^n dS = σ(S^n)⁻¹ dS` on the sphere. -/
theorem ballFluxMul_fundamentalSolution_center (c : EuclideanPoint (n + 1)) {R : ℝ} (hR : 0 < R)
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    ballFluxMul c R (fun y => fundamentalSolution (n + 1) (y - c)) f =
      ((sphereMeasure (n + 1)).real univ)⁻¹ •
        ∫ u, cliffordCoordinates f (c + R • 𝔢 u) ∂sphereMeasure (n + 1) := by
  rw [ballFluxMul, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have hR' : R ^ n ≠ 0 := pow_ne_zero n hR.ne'
  simp only [cliffordCoordinates_apply, add_sub_cancel_left,
    fundamentalSolution_smul_euclideanSpaceEquiv hR u, smul_mul_assoc,
    ι_mul_ι_self_of_unit (sum_sq_euclideanSpaceEquiv u), smul_neg, map_smul, smul_smul,
    ← neg_smul, one_mul]
  congr 1
  field_simp

/-- The spherical means of a function continuous near `c` tend to `σ(S^n) f(c)`:
`∫_{S^n} f(c + Rω) dσ(ω) → σ(S^n) f(c)` as `R → 0+`. -/
theorem tendsto_integral_cliffordCoordinates_add_smul_nhdsGT {c : EuclideanPoint (n + 1)}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : U ∈ 𝓝 c)
    (hf : ContinuousOn (cliffordCoordinates f) U) :
    Tendsto (fun R : ℝ => ∫ u, cliffordCoordinates f (c + R • 𝔢 u) ∂sphereMeasure (n + 1))
      (𝓝[>] 0) (𝓝 ((sphereMeasure (n + 1)).real univ • cliffordCoordinates f c)) := by
  set F := cliffordCoordinates f
  set S := (sphereMeasure (n + 1)).real univ
  have hS : 0 < S := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  have hfc : ContinuousAt F c := hf.continuousAt hU
  obtain ⟨δ₀, hδ₀, hδ₀U⟩ := Metric.mem_nhds_iff.1 hU
  have hnorm : ∀ (R : ℝ) (u : unitSphere (n + 1)), 0 ≤ R → dist (c + R • 𝔢 u) c ≤ R :=
    fun R u hR => by
      rw [dist_eq_norm, add_sub_cancel_left]
      refine (norm_le_euclideanNorm _).trans (le_of_eq ?_)
      exact euclideanNorm_smul_euclideanSpaceEquiv hR u
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδF⟩ := Metric.continuousAt_iff.1 hfc (ε / (2 * S)) (by positivity)
  refine ⟨min δ δ₀, lt_min hδ hδ₀, fun R hR hRd => ?_⟩
  have hR0 : 0 < R := hR
  rw [dist_zero_right, Real.norm_of_nonneg hR0.le] at hRd
  have hmem : ∀ u : unitSphere (n + 1), c + R • 𝔢 u ∈ U := fun u =>
    hδ₀U (lt_of_le_of_lt (hnorm R u hR0.le) (hRd.trans_le (min_le_right _ _)))
  have hcont : Continuous fun u : unitSphere (n + 1) => F (c + R • 𝔢 u) :=
    hf.comp_continuous (by fun_prop) hmem
  have hconst : S • F c = ∫ _u, F c ∂sphereMeasure (n + 1) := by
    rw [integral_const]
  rw [hconst, dist_eq_norm, ← integral_sub (integrable_sphereMeasure_of_continuous hcont)
    (integrable_const _)]
  refine (norm_integral_le_of_norm_le_const (C := ε / (2 * S))
    (Eventually.of_forall fun u => ?_)).trans_lt ?_
  · rw [← dist_eq_norm]
    exact (hδF (lt_of_le_of_lt (hnorm R u hR0.le) (hRd.trans_le (min_le_left _ _)))).le
  · rw [show (sphereMeasure (n + 1)).real univ = S from rfl]
    rw [show ε / (2 * S) * S = ε / 2 by field_simp]
    linarith

/-- **The Cauchy integral over small spheres about `c` tends to `f(c)`** [BDS82, 9.5, proof, p. 54]:
`lim_{R → 0+} ∫_{|y − c| = R} E(y − c) dσ_y f(y) = f(c)` for `f` continuous near `c`. -/
theorem tendsto_ballFluxMul_fundamentalSolution_center {c : EuclideanPoint (n + 1)}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : U ∈ 𝓝 c)
    (hf : ContinuousOn (cliffordCoordinates f) U) :
    Tendsto (fun R : ℝ => ballFluxMul c R (fun y => fundamentalSolution (n + 1) (y - c)) f)
      (𝓝[>] 0) (𝓝 (cliffordCoordinates f c)) := by
  set S := (sphereMeasure (n + 1)).real univ
  have hS : 0 < S := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  have h := (tendsto_integral_cliffordCoordinates_add_smul_nhdsGT hU hf).const_smul S⁻¹
  rw [smul_smul, inv_mul_cancel₀ hS.ne', one_smul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R hR
  exact (ballFluxMul_fundamentalSolution_center c hR f).symm

/-- **The Cauchy integral over large spheres about `c` tends to the limit at infinity**
[BDS82, 9.8, proof, p. 55]: for `f` continuous on `|y − c| ≥ R₀` with limit `A` at infinity,
`lim_{R → ∞} ∫_{|y − c| = R} E(y − c) dσ_y f(y) = A`. -/
theorem tendsto_ballFluxMul_fundamentalSolution_center_atTop {c : EuclideanPoint (n + 1)}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {R₀ : ℝ}
    (hf : ContinuousOn (cliffordCoordinates f) {y | R₀ ≤ euclideanNorm (y - c)})
    {A : EuclideanCliffordCoordinates (n + 1)}
    (hlim : Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 A)) :
    Tendsto (fun R : ℝ => ballFluxMul c R (fun y => fundamentalSolution (n + 1) (y - c)) f)
      atTop (𝓝 A) := by
  set F := cliffordCoordinates f
  set S := (sphereMeasure (n + 1)).real univ
  have hS : 0 < S := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  have hpt : ∀ (R : ℝ) (u : unitSphere (n + 1)), 0 ≤ R → euclideanNorm (c + R • 𝔢 u - c) = R :=
    fun R u hR => by rw [add_sub_cancel_left, euclideanNorm_smul_euclideanSpaceEquiv hR]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨t, ht, hts⟩ := Filter.mem_cocompact.1 (hlim.eventually (Metric.ball_mem_nhds A
    (by positivity : 0 < ε / 2)))
  obtain ⟨T, hT₀⟩ := ht.exists_bound_of_continuousOn
    (continuous_euclideanNorm.comp (continuous_id.sub continuous_const)).continuousOn
  have hT : ∀ y ∈ t, euclideanNorm (y - c) ≤ T := fun y hy => by
    have := hT₀ y hy
    simp only [Function.comp_apply, Pi.sub_apply, id_eq, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  refine ⟨max (|T| + 1) (|R₀| + 1), fun R hR => ?_⟩
  have hR1 : |T| + 1 ≤ R := (le_max_left _ _).trans hR
  have hR2 : |R₀| + 1 ≤ R := (le_max_right _ _).trans hR
  have hR0 : 0 < R := by linarith [abs_nonneg T]
  have hmem : ∀ u : unitSphere (n + 1), c + R • 𝔢 u ∈ {y | R₀ ≤ euclideanNorm (y - c)} :=
    fun u => by
      change R₀ ≤ _
      rw [hpt R u hR0.le]
      linarith [le_abs_self R₀]
  have hcont : Continuous fun u : unitSphere (n + 1) => F (c + R • 𝔢 u) :=
    hf.comp_continuous (by fun_prop) hmem
  have hclose : ∀ u : unitSphere (n + 1), ‖F (c + R • 𝔢 u) - A‖ ≤ ε / 2 := fun u => by
    have hyt : c + R • 𝔢 u ∉ t := fun hyt => by
      have := hT _ hyt
      rw [hpt R u hR0.le] at this
      linarith [le_abs_self T]
    rw [← dist_eq_norm]
    exact (mem_ball.1 (hts hyt)).le
  have hconst : A = S⁻¹ • ∫ _u, A ∂sphereMeasure (n + 1) := by
    rw [integral_const, smul_smul]
    change A = (S⁻¹ * S) • A
    rw [inv_mul_cancel₀ hS.ne', one_smul]
  rw [ballFluxMul_fundamentalSolution_center c hR0 f, hconst, dist_eq_norm, ← smul_sub,
    ← integral_sub (integrable_sphereMeasure_of_continuous hcont) (integrable_const _),
    norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hS.le)]
  have hb := norm_integral_le_of_norm_le_const (μ := sphereMeasure (n + 1))
    (Eventually.of_forall hclose)
  rw [show (sphereMeasure (n + 1)).real univ = S from rfl] at hb
  calc S⁻¹ * ‖∫ u, F (c + R • 𝔢 u) - A ∂sphereMeasure (n + 1)‖ ≤ S⁻¹ * (ε / 2 * S) :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hS.le)
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- The derivatives of the position `y ↦ y − c`: `∂ᵢ (y − c) = eᵢ`. -/
theorem smoothPartial_ι_sub (c : EuclideanPoint (n + 1)) (i : Fin (n + 1))
    (x : EuclideanPoint (n + 1)) :
    smoothPartial i (fun y => ι (y - c)) x = ι (standardBasisVector i) := by
  have hcoord : cliffordCoordinates (fun y => ι (y - c)) =
      fun y => cliffordVectorCoord (n + 1) (y - c) := by
    funext y; rfl
  have hd : HasFDerivAt (cliffordCoordinates (fun y => ι (y - c)))
      (cliffordVectorCoord (n + 1)) x := by
    rw [hcoord]
    simpa using (cliffordVectorCoord (n + 1)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)
  apply (euclideanCliffordCoordinateEquiv (n + 1)).injective
  rw [← cliffordCoordinates_apply,
    cliffordCoordinates_smoothPartial_apply i _ x hd.differentiableAt, hd.fderiv,
    cliffordVectorCoord_apply]

/-- **The right Dirac derivative of the position** `y ↦ y − c` is `∑ᵢ eᵢ eᵢ = −(n + 1)`: the
library's form of `(ū − ā) D_u = m + 1` in the proof of [BDS82, 9.7, p. 55], `Cl_{0,n+1}` and
`y − c` in place of `ū − ā`. -/
theorem smoothRightDirac_ι_sub (c x : EuclideanPoint (n + 1)) :
    smoothRightDirac (fun y => ι (y - c)) x =
      (-((n : ℝ) + 1)) • (1 : EuclideanCliffordAlgebra (n + 1)) := by
  simp only [smoothRightDirac, smoothPartial_ι_sub, CliffordAlgebra.ι_sq_scalar,
    euclideanQuadraticForm_standardBasisVector, map_neg, map_one, Finset.sum_neg_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, neg_smul, nsmul_eq_mul]
  push_cast
  rw [Algebra.smul_def, mul_one]
  simp

/-- The position `y ↦ y − c` is smooth. -/
theorem cliffordContDiffOn_ι_sub (c : EuclideanPoint (n + 1)) (k : ℕ)
    (U : Set (EuclideanPoint (n + 1))) : CliffordContDiffOn k (fun y => ι (y - c)) U := by
  have hcoord : cliffordCoordinates (fun y => ι (y - c)) =
      fun y => cliffordVectorCoord (n + 1) (y - c) := by
    funext y; rfl
  change ContDiffOn ℝ k (cliffordCoordinates (fun y => ι (y - c))) U
  rw [hcoord]
  exact ((cliffordVectorCoord (n + 1)).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn

/-- **Stokes' theorem with the weight `y − c`** [BDS82, 9.2 and 9.7, proof, pp. 52, 55]:
`∫_{|y − c| = R} (y − c) dσ_y f(y) = ∫_{|y − c| < R} (−(n + 1) f(y) + (y − c) D f(y)) dy` for `f` of
class `C¹` near the closed ball. -/
theorem ballFluxMul_ι_sub_eq_integral {c : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U)
    (hf : CliffordContDiffOn 1 f U) :
    ballFluxMul c R (fun y => ι (y - c)) f = ∫ y in euclideanBall c R,
      cliffordCoordinates (fun y => (-((n : ℝ) + 1)) • f y + ι (y - c) * smoothDirac f y) y := by
  rw [ballFluxMul_eq_integral hR hU hsub (cliffordContDiffOn_ι_sub c 1 U) hf]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [cliffordCoordinates_apply, smoothRightDirac_ι_sub, smul_mul_assoc, one_mul]

/-- **The mean-value theorem by Cauchy's integral formula** [BDS82, 9.7, p. 54], the book's proof:
for `f` left monogenic of class `C¹` near the closed ball `|y − c| ≤ R`,
`f(c) = (n + 1)/(R^{n+1} σ(S^n)) ∫_{|y − c| < R} f(y) dy`.  Cauchy's integral formula at the centre,
`E(y − c) = −(y − c)/(σ(S^n) R^{n+1})` on the sphere, and Stokes' theorem with the weight
`y − c`. -/
theorem cliffordCoordinates_eq_smul_setIntegral_euclideanBall {c : EuclideanPoint (n + 1)} {R : ℝ}
    (hR : 0 < R) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U)
    (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 U) :
    cliffordCoordinates f c = (((n : ℝ) + 1) / (R ^ (n + 1) * (sphereMeasure (n + 1)).real univ)) •
      ∫ y in euclideanBall c R, cliffordCoordinates f y := by
  set S := (sphereMeasure (n + 1)).real univ
  have hS : 0 < S := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  have hc : c ∈ euclideanBall c R := by
    change euclideanNorm (c - c) < R
    rw [sub_self, ← map_zero (euclideanSpaceEquiv (n + 1)), euclideanNorm_euclideanSpaceEquiv,
      norm_zero]
    exact hR
  have hcauchy := ballFluxMul_fundamentalSolution_sub hc hU hsub hf hD
  have hker : ballFluxMul c R (fun y => fundamentalSolution (n + 1) (y - c)) f =
      ballFluxMul c R (fun y => (-S⁻¹ * (R ^ n)⁻¹ * R⁻¹) • ι (y - c)) f := by
    refine ballFluxMul_congr fun u => ⟨?_, rfl⟩
    rw [add_sub_cancel_left, fundamentalSolution_smul_euclideanSpaceEquiv hR u, map_smul, smul_smul,
      mul_assoc _ R⁻¹, inv_mul_cancel₀ hR.ne', mul_one]
  have hstokes : ballFluxMul c R (fun y => ι (y - c)) f =
      (-((n : ℝ) + 1)) • ∫ y in euclideanBall c R, cliffordCoordinates f y := by
    rw [ballFluxMul_ι_sub_eq_integral hR hU hsub hf, ← integral_smul]
    refine setIntegral_congr_fun (measurableSet_euclideanBall c R) fun y hy => ?_
    have hy' := hsub (euclideanBall_subset_euclideanClosedBall c R hy)
    simp [cliffordCoordinates_apply, hD hy']
  rw [← hcauchy, hker, ballFluxMul_smul_left, hstokes, smul_smul]
  congr 1
  field_simp
  ring

end CliffordAnalysis

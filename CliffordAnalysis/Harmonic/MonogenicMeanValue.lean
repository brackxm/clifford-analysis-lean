/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.PoissonRepresentation
public import CliffordAnalysis.Spherical.MeanValue
public import CliffordAnalysis.Smooth.Local

/-!
# The mean-value theorem for harmonic and monogenic functions

For `n ≥ 2`, a `Cl_{0,n}`-valued `f` harmonic on an open `Ω` containing the closed Euclidean ball
`B̄(c, r)` (its coordinates harmonic in mathlib's sense) satisfies
`∫_{S^{n−1}} f(c + rω) dσ(ω) = σ(S^{n−1}) f(c)` (`integral_cliffordCoordinates_add_smul`,
`sphereIntegral_add_smul_of_harmonicOnNhd`) and `∫_{B(c, r)} f = vol B(c, r) · f(c)`
(`cliffordIntegral_indicator_euclideanBall_of_harmonicOnNhd`).  A `C²` function with `D f = 0`
is harmonic (`CliffordContDiffOn.harmonicOnNhd`), which gives the mean-value theorem of
[BDS82, 9.7, p. 54], [DSS92, II.0.2.2, Theorem 3, p. 149] for monogenic functions,
`f(c) = (rⁿ V_n)⁻¹ ∫_{B(c, r)} f`, `V_n = σ(S^{n−1})/n`
(`eq_smul_cliffordIntegral_of_smoothDirac_eqOn_zero`), that is
`f(c) = n/(rⁿ σ(S^{n−1})) ∫_{B(c, r)} f` (`eq_div_smul_cliffordIntegral_of_smoothDirac_eqOn_zero`).

The sphere mean comes from the Poisson representation of harmonic functions
(`Harmonic/PoissonRepresentation.lean`), the ball mean from it in polar coordinates
(`setIntegral_euclideanBall_of_integrableOn`); on mathlib's `ℝⁿ` itself, for values in any real Banach
space, `∫_{B(c, r)} u = vol B(c, r) · u(c)` (`setIntegral_ball_eq_of_harmonicOnNhd`).  The source derives the theorem from Cauchy's
integral formula; no divergence theorem is used here. The source's route, for `C¹` functions, is
`Harmonic/CauchyMeanValue.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set

namespace CliffordAnalysis

variable {n : ℕ} {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
  {c : EuclideanPoint n} {r : ℝ}

/-- **The mean-value property on spheres, in coordinates.** -/
theorem integral_cliffordCoordinates_add_smul (hn : 2 ≤ n)
    (hf : InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 f) (euclideanSpaceEquiv n ⁻¹' Ω))
    (hr : 0 < r) (hc : ∀ x, euclideanNorm (x - c) ≤ r → x ∈ Ω) :
    ∫ ω, cliffordCoordinates f (c + r • euclideanSpaceEquiv n ω) ∂sphereMeasure n =
      (sphereMeasure n).real univ • cliffordCoordinates f c := by
  set e := euclideanSpaceEquiv n
  set c' := e.symm c
  have hU : closedBall c' r ⊆ e ⁻¹' Ω := fun y hy => by
    refine hc _ ?_
    rw [show e y - c = e (y - c') by simp [c'], euclideanNorm_euclideanSpaceEquiv]
    simpa [dist_eq_norm] using hy
  have hmv := eq_inv_smul_integral_of_harmonicOnNhd hn hr (hf.continuousOn.mono hU)
    (hf.mono (ball_subset_closedBall.trans hU))
  have hσ := (sphereMeasure_real_univ_pos (by omega : 0 < n)).ne'
  have hc' : cliffordCoordinatesL2 f c' = cliffordCoordinates f c := by
    simp [cliffordCoordinatesL2, c', e]
  have hint : ∀ ω : unitSphere n, cliffordCoordinatesL2 f (c' + r • (ω : EuclideanSpace ℝ (Fin n))) =
      cliffordCoordinates f (c + r • e ω) := fun ω => by
    simp [cliffordCoordinatesL2, c', e, map_add, map_smul]
  rw [hc', funext hint] at hmv
  rw [hmv, smul_inv_smul₀ hσ]

/-- **The mean-value property on spheres, Clifford-valued**: `f` harmonic on an open `Ω ⊇ B̄(c, r)`
gives `∫_{S^{n−1}} f(c + rω) dσ(ω) = σ(S^{n−1}) f(c)`, `n ≥ 2`.  The smooth counterpart of
`sphereIntegral_realize_add_smul_of_polynomialHarmonic`. -/
theorem sphereIntegral_add_smul_of_harmonicOnNhd (hn : 2 ≤ n)
    (hf : InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 f) (euclideanSpaceEquiv n ⁻¹' Ω))
    (hr : 0 < r) (hc : ∀ x, euclideanNorm (x - c) ≤ r → x ∈ Ω) :
    sphereIntegral (fun ω : unitSphere n => f (c + r • euclideanSpaceEquiv n ω)) =
      (sphereMeasure n).real univ • f c := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [euclideanCliffordCoordinateEquiv_sphereIntegral, map_smul]
  exact integral_cliffordCoordinates_add_smul hn hf hr hc

/-- **The mean-value property on balls, Clifford-valued**: `f` harmonic on an open `Ω ⊇ B̄(c, r)`
gives `∫_{B(c, r)} f = vol B(c, r) · f(c)`, `n ≥ 2`, every `r` (for `r ≤ 0` the ball is empty):
in polar coordinates each sphere contributes `σ(S^{n−1}) f(c)`.  The smooth counterpart of
`cliffordIntegral_indicator_euclideanBall_of_polynomialHarmonic`. -/
theorem cliffordIntegral_indicator_euclideanBall_of_harmonicOnNhd (hn : 2 ≤ n)
    (hf : InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 f) (euclideanSpaceEquiv n ⁻¹' Ω))
    (hc : ∀ x, euclideanNorm (x - c) ≤ r → x ∈ Ω) :
    cliffordIntegral ((euclideanBall c r).indicator f) =
      volume.real (euclideanBall c r) • f c := by
  have hn0 : 0 < n := by omega
  set e := euclideanSpaceEquiv n
  set c' := e.symm c
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [cliffordIntegral, LinearEquiv.apply_symm_apply, map_smul]
  have hcoord : ∀ x, euclideanCliffordCoordinateEquiv n ((euclideanBall c r).indicator f x) =
      (euclideanBall c r).indicator (cliffordCoordinates f) x :=
    fun x => by simp only [indicator, cliffordCoordinates_apply]; split_ifs <;> simp
  simp only [hcoord]
  rw [integral_indicator (measurableSet_euclideanBall c r)]
  -- integrability: the coordinates are continuous on the compact image of `B̄(c', r)`
  have hK : e '' closedBall c' r ⊆ Ω := by
    rintro _ ⟨y, hy, rfl⟩
    refine hc _ ?_
    rw [show e y - c = e (y - c') by simp [c'], euclideanNorm_euclideanSpaceEquiv]
    simpa [dist_eq_norm] using hy
  have hcont : ContinuousOn (cliffordCoordinates f) Ω := by
    have h := hf.continuousOn.comp e.symm.continuous.continuousOn
      (fun x (hx : x ∈ Ω) => by simpa using hx)
    refine h.congr fun x _ => ?_
    simp [cliffordCoordinatesL2, e]
  have hint : IntegrableOn (cliffordCoordinates f) (euclideanBall c r) := by
    refine ((hcont.mono hK).integrableOn_compact
      ((isCompact_closedBall c' r).image e.continuous)).mono_set fun x hx => ?_
    refine ⟨e.symm x, ?_, by simp⟩
    rw [mem_closedBall, dist_eq_norm, ← euclideanNorm_euclideanSpaceEquiv]
    simp only [map_sub, c']
    exact le_of_lt hx
  have h1 := setIntegral_euclideanBall hn0 (f := fun _ => (1 : ℝ)) continuous_const c r
  rw [setIntegral_const, smul_eq_mul, mul_one] at h1
  simp only [integral_const, smul_eq_mul, mul_one] at h1
  rw [setIntegral_euclideanBall_of_integrableOn hn0 hint, h1, ← integral_smul_const]
  refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ => ?_
  rw [integral_cliffordCoordinates_add_smul hn hf hρ.1 fun x hx => hc x (hx.trans hρ.2.le),
    smul_smul]
  rfl

/-- **The mean-value theorem of [BDS82, 9.7, p. 54], [DSS92, II.0.2.2, Theorem 3, p. 149]**:
`f` `C²` with `D f = 0` on an open `Ω ⊇ B̄(c, r)` satisfies `f(c) = (rⁿ V_n)⁻¹ ∫_{B(c, r)} f`,
`V_n = σ(S^{n−1})/n`, `n ≥ 2`. -/
theorem eq_smul_cliffordIntegral_of_smoothDirac_eqOn_zero (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) (hr : 0 < r)
    (hc : ∀ x, euclideanNorm (x - c) ≤ r → x ∈ Ω) :
    f c = (r ^ n * ((sphereMeasure n).real univ / n))⁻¹ •
      cliffordIntegral ((euclideanBall c r).indicator f) := by
  have hn0 : 0 < n := by omega
  have hσ := sphereMeasure_real_univ_pos hn0
  have hV : r ^ n * ((sphereMeasure n).real univ / n) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn0
    positivity
  rw [cliffordIntegral_indicator_euclideanBall_of_harmonicOnNhd hn (hf.harmonicOnNhd hΩ hD) hc,
    volume_real_euclideanBall hn0 c hr.le, smul_smul,
    show (sphereMeasure n).real univ * r ^ n / n = r ^ n * ((sphereMeasure n).real univ / n) by
      ring, inv_mul_cancel₀ hV, one_smul]

/-- **The mean-value theorem with the constant of [DSS92, II.0.2.2, Theorem 3, p. 149]**:
`f(c) = n/(rⁿ A_n) ∫_{B(c, r)} f`, `A_n = σ(S^{n−1})`, for `f` `C²` with `D f = 0` on an open
`Ω ⊇ B̄(c, r)`, `n ≥ 2`; the form `(rⁿ V_n)⁻¹` rewritten. -/
theorem eq_div_smul_cliffordIntegral_of_smoothDirac_eqOn_zero (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) (hr : 0 < r)
    (hc : ∀ x, euclideanNorm (x - c) ≤ r → x ∈ Ω) :
    f c = ((n : ℝ) / (r ^ n * (sphereMeasure n).real univ)) •
      cliffordIntegral ((euclideanBall c r).indicator f) := by
  rw [eq_smul_cliffordIntegral_of_smoothDirac_eqOn_zero hn hΩ hf hD hr hc]
  congr 1
  field_simp

/-- **The mean-value property on balls for harmonic functions**, `n ≥ 2`: for `u` harmonic on the
open ball `B(c, r)` of mathlib's `ℝⁿ` and continuous on its closure,
`∫_{B(c, r)} u = vol B(c, r) · u(c)`, with values in any real Banach space.  Polar coordinates on
the coordinate model and the mean value on each sphere. -/
theorem setIntegral_ball_eq_of_harmonicOnNhd (hn : 2 ≤ n) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {u : EuclideanSpace ℝ (Fin n) → F}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn u (closedBall c r)) (hu : InnerProductSpace.HarmonicOnNhd u (ball c r)) :
    ∫ x in ball c r, u x = volume.real (ball c r) • u c := by
  have hn0 : 0 < n := by omega
  set e := euclideanSpaceEquiv n
  set g : EuclideanPoint n → F := fun x => u (e.symm x)
  have hpre : e ⁻¹' euclideanBall (e c) r = ball c r := by
    ext x
    simp only [Set.mem_preimage, euclideanBall, Set.mem_ofPred_eq, mem_ball, dist_eq_norm]
    rw [← map_sub, euclideanNorm_euclideanSpaceEquiv]
  have hmp := measurePreserving_euclideanSpaceEquiv (n := n)
  have hint : ∫ x in ball c r, u x = ∫ x in euclideanBall (e c) r, g x := by
    rw [← hpre, ← hmp.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding]
    simp [g, e]
  have hvol : volume.real (ball c r) = volume.real (euclideanBall (e c) r) := by
    rw [← hpre, measureReal_def, measureReal_def,
      hmp.measure_preimage (measurableSet_euclideanBall _ _).nullMeasurableSet]
  have hgc : ContinuousOn g (e '' closedBall c r) :=
    hc.comp e.symm.continuous.continuousOn fun x ⟨y, hy, hxy⟩ => by rw [← hxy]; simpa using hy
  have hsub : euclideanBall (e c) r ⊆ e '' closedBall c r := fun x hx => by
    refine ⟨e.symm x, ?_, by simp⟩
    have : e.symm x ∈ ball c r := by rw [← hpre]; simpa using hx
    exact ball_subset_closedBall this
  have hgi : IntegrableOn g (euclideanBall (e c) r) :=
    (hgc.integrableOn_compact ((isCompact_closedBall c r).image e.continuous)).mono_set hsub
  rw [hint, hvol, setIntegral_euclideanBall_of_integrableOn hn0 hgi,
    volume_real_euclideanBall hn0 _ hr.le]
  have hsphere : ∀ ρ ∈ Set.Ioo (0 : ℝ) r, ρ ^ (n - 1) •
      ∫ ω, g (e c + ρ • e ω) ∂sphereMeasure n =
        (ρ ^ (n - 1) * (sphereMeasure n).real Set.univ) • u c := by
    intro ρ hρ
    have hB : closedBall c ρ ⊆ ball c r := closedBall_subset_ball hρ.2
    have h := eq_inv_smul_integral_of_harmonicOnNhd hn hρ.1
      (hc.mono (hB.trans ball_subset_closedBall)) (hu.mono (ball_subset_closedBall.trans hB))
    have hσ := (sphereMeasure_real_univ_pos hn0).ne'
    have hg : ∀ ω : unitSphere n, g (e c + ρ • e ω) = u (c + ρ • (ω : EuclideanSpace ℝ (Fin n))) :=
      fun ω => by simp [g, e]
    simp only [hg]
    rw [h, mul_smul, smul_inv_smul₀ hσ]
  rw [setIntegral_congr_fun measurableSet_Ioo hsphere, integral_smul_const,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
    intervalIntegral.integral_mul_const, integral_pow, Nat.sub_add_cancel hn0]
  congr 1
  simp only [ne_eq, hn0.ne', not_false_eq_true, zero_pow, sub_zero]
  push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hn0.ne')]
  ring

end CliffordAnalysis

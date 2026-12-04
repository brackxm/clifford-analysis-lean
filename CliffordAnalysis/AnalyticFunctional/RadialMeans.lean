/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Sphere.Polar
public import CliffordAnalysis.Spherical.Restriction

/-!
# Bounded sphere means and the right module `ML₂(∂B)`

[BDS82, 24.13, p. 189]: `ML₂(∂B_R; A)` consists of those `f ∈ M(B_R; A)` with
`lim_{r → R⁻} ∫_{∂B_r} |f|₀² dS < +∞`. [BDS82, 24.16, pp. 190–191]: writing `f = ∑_A f_A e_A`,
`∫_{∂B_r} |f + gλ|₀² dS = 2ⁿ ∑_A ∫_{∂B_r} (f_A + ∑_{B Δ C = A} ± g_B λ_C)² dS` (the source prints no
signs, but `e_B e_C = ±e_{B Δ C}`), whence the
sphere integrals of `f + gλ` stay bounded with those of `f` and `g`, and `ML₂(∂B_R; A)` is a
unitary right `A`-module.

Here `R = 1`, in mathlib's Euclidean model of `ℝⁿ` with the unit sphere `S^{n−1}` and its surface
measure `σ` (`ClassicalAnalysis/Sphere/Polar.lean`). The sphere integral at radius `r` is read on `S^{n−1}`,
`∫_{∂B_r} |f|₀² dS = r^{n−1} ∫_{S^{n−1}} |f(rω)|₀² dσ(ω)`, and `|a|₀² = 2ⁿ ∑_A a_A²` in the
coordinates of the basis `e_A` (the normalization of [BDS82, 24.16, p. 191]).

## Main results

* `sphereIntegralSq` — `r^{n−1} ∫_{S^{n−1}} 2ⁿ ∑_A g_A(rω)² dσ(ω)`, the source's
  `∫_{∂B_r} |g|₀² dS`.
* `HasBoundedSphereIntegrals` — `g` continuous in `B(0, 1)` with these integrals bounded for
  `0 ≤ r < 1`: the integrability condition of [BDS82, 24.13], without the monogenicity.
* `integrable_sphereIntegrand` — the integrand is `σ`-integrable for `0 ≤ r < 1`.
* `exists_sum_sq_coord_mul_le` — `∑_A (aλ)_A² ≤ K ∑_A a_A²` for fixed `λ`.
* `HasBoundedSphereIntegrals.add`, `HasBoundedSphereIntegrals.mul_right`,
  `HasBoundedSphereIntegrals.add_mul_right` — **the right module property** [BDS82, 24.16]: with
  `f` and `g`, also `f + g` and `gλ`, hence `f + gλ`, have bounded sphere integrals.
* `abs_sphereIntegralPair_le`, `HasBoundedSphereIntegrals.exists_abs_sphereIntegralPair_le` —
  the pairing `r^{n−1} ∫ 2ⁿ ∑_A f_A g_A dσ` is bounded by the sphere integrals, so stays bounded
  in `r` [BDS82, 24.16].
* `boundedSphereIntegrals`, `mul_right_mem_boundedSphereIntegrals` — these functions as a real
  subspace, closed under right multiplication by `A`.

## Deviations

The source asks that the limit `r → R⁻` be finite; the sphere integrals of a monogenic function
increase with `r` [BDS82, 24.17, p. 192, citing its [22]], so this is their boundedness, which is
what is required here (the monotonicity, for monogenic functions, is `monotoneOn_sphereIntegralSq`
in `AnalyticFunctional/RadialMeansPairing.lean`). Monogenicity is not part of
`HasBoundedSphereIntegrals`; that `M(B; A)` is a right `A`-module is the linearity of `D`. The
source's `ℝ^{m+1}` with values in its algebra `A` is here `ℝⁿ` with values in `Cl_{0,n}`, as in
`Hardy/Evaluation.lean`. The pairing is bounded here; for monogenic functions its convergence as
`r → 1⁻` is in `AnalyticFunctional/TracePairing.lean`, and the source's `(f, g)_R` in
`AnalyticFunctional/RadialMeansPairing.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- The integrand `ω ↦ 2ⁿ ∑_A g_A(rω)²`, that is `|g(rω)|₀²` in the normalization of
[BDS82, 24.16, p. 191]. -/
def sphereIntegrand (g : EuclideanPoint n → EuclideanCliffordAlgebra n) (r : ℝ)
    (ω : unitSphere n) : ℝ :=
  (2 : ℝ) ^ n * ∑ A, (cliffordCoordinatesL2 g (r • (ω : EuclideanSpace ℝ (Fin n))) A) ^ 2

/-- The sphere integral `∫_{∂B_r} |g|₀² dS = r^{n−1} ∫_{S^{n−1}} |g(rω)|₀² dσ(ω)`
[BDS82, 24.13, p. 189]. -/
def sphereIntegralSq (g : EuclideanPoint n → EuclideanCliffordAlgebra n) (r : ℝ) : ℝ :=
  r ^ (n - 1) * ∫ ω, sphereIntegrand g r ω ∂sphereMeasure n

/-- **Bounded sphere integrals** [BDS82, 24.13, p. 189]: `g` is continuous in the unit ball and
`∫_{∂B_r} |g|₀² dS` stays bounded for `0 ≤ r < 1`. Together with monogenicity in the ball this is
membership in `ML₂(∂B; A)`, the source's `lim_{r → 1⁻}` read as a bound (see the module
docstring). -/
def HasBoundedSphereIntegrals (g : EuclideanPoint n → EuclideanCliffordAlgebra n) : Prop :=
  ContinuousOn (cliffordCoordinatesL2 g) (ball 0 1) ∧
    ∃ C, ∀ r, 0 ≤ r → r < 1 → sphereIntegralSq g r ≤ C

theorem sphereIntegrand_nonneg (g : EuclideanPoint n → EuclideanCliffordAlgebra n) (r : ℝ)
    (ω : unitSphere n) : 0 ≤ sphereIntegrand g r ω :=
  mul_nonneg (pow_nonneg zero_le_two _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The trace `ω ↦ g(rω)` of a function continuous in the unit ball is continuous on the sphere,
for `0 ≤ r < 1`. -/
theorem continuous_cliffordCoordinatesL2_smul {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : ContinuousOn (cliffordCoordinatesL2 g) (ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Continuous fun ω : unitSphere n =>
      cliffordCoordinatesL2 g (r • (ω : EuclideanSpace ℝ (Fin n))) :=
  hg.comp_continuous (continuous_subtype_val.const_smul r) fun ω => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0,
      mem_unitSphere_iff.1 ω.2, mul_one]
    exact hr

/-- The integrand is `σ`-integrable for `0 ≤ r < 1`. -/
theorem integrable_sphereIntegrand {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : ContinuousOn (cliffordCoordinatesL2 g) (ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Integrable (sphereIntegrand g r) (sphereMeasure n) := by
  have hc : Continuous (sphereIntegrand g r) := by
    have h := continuous_cliffordCoordinatesL2_smul hg hr0 hr
    exact continuous_const.mul
      (continuous_finsetSum _ fun A _ => ((continuous_apply A).comp h).pow 2)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Right multiplication is bounded in coordinates**: for fixed `λ` there is `K ≥ 0` with
`∑_A (aλ)_A² ≤ K ∑_A a_A²` for all `a` [BDS82, 24.16, p. 191]. -/
theorem exists_sum_sq_coord_mul_le (c : EuclideanCliffordAlgebra n) :
    ∃ K, 0 ≤ K ∧ ∀ a : EuclideanCliffordAlgebra n,
      ∑ A, (euclideanCliffordCoordinateEquiv n (a * c) A) ^ 2 ≤
        K * ∑ A, (euclideanCliffordCoordinateEquiv n a A) ^ 2 := by
  set e := PiLp.continuousLinearEquiv 2 ℝ fun _ : Finset (Fin n) => ℝ
  set E := euclideanCliffordCoordinateEquiv n
  let L : EuclideanSpace ℝ (Finset (Fin n)) →ₗ[ℝ] EuclideanSpace ℝ (Finset (Fin n)) :=
    e.symm.toLinearEquiv.toLinearMap ∘ₗ E.toLinearMap ∘ₗ LinearMap.mulRight ℝ c ∘ₗ
      E.symm.toLinearMap ∘ₗ e.toLinearEquiv.toLinearMap
  let L' := LinearMap.toContinuousLinearMap L
  have hsq : ∀ v : EuclideanCliffordCoordinates n, ‖e.symm v‖ ^ 2 = ∑ A, (v A) ^ 2 := fun v => by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  refine ⟨‖L'‖ ^ 2, sq_nonneg _, fun a => ?_⟩
  have h := L'.le_opNorm (e.symm (E a))
  have hL : L' (e.symm (E a)) = e.symm (E (a * c)) := by
    simp [L', L, E]
  rw [hL] at h
  rw [← hsq, ← hsq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem sphereIntegralSq_le_of_integrand_le
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n} {K : ℝ} {r : ℝ} (hr0 : 0 ≤ r)
    (hg : Integrable (sphereIntegrand g r) (sphereMeasure n))
    (h : ∀ ω, sphereIntegrand f r ω ≤ K * sphereIntegrand g r ω) :
    sphereIntegralSq f r ≤ K * sphereIntegralSq g r := by
  unfold sphereIntegralSq
  rw [mul_left_comm, ← integral_const_mul K (sphereIntegrand g r)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 _)
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall (sphereIntegrand_nonneg f r))
    (hg.const_mul K) (Filter.Eventually.of_forall h)

/-- **Sums** [BDS82, 24.16, p. 191]: with `f` and `g`, also `f + g` has bounded sphere integrals,
`∫_{∂B_r} |f + g|₀² dS ≤ 2 ∫_{∂B_r} |f|₀² dS + 2 ∫_{∂B_r} |g|₀² dS`. -/
theorem HasBoundedSphereIntegrals.add {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : HasBoundedSphereIntegrals f) (hg : HasBoundedSphereIntegrals g) :
    HasBoundedSphereIntegrals fun x => f x + g x := by
  obtain ⟨hfc, Cf, hCf⟩ := hf
  obtain ⟨hgc, Cg, hCg⟩ := hg
  have hadd : ∀ y, cliffordCoordinatesL2 (fun x => f x + g x) y =
      cliffordCoordinatesL2 f y + cliffordCoordinatesL2 g y := fun y => by
    simp [cliffordCoordinatesL2, cliffordCoordinates_apply, map_add]
  refine ⟨(hfc.add hgc).congr fun y _ => hadd y, 2 * Cf + 2 * Cg, fun r hr0 hr => ?_⟩
  have hint := integrable_sphereIntegrand hfc hr0 hr
  have hint' := integrable_sphereIntegrand hgc hr0 hr
  have hpt : ∀ ω, sphereIntegrand (fun x => f x + g x) r ω ≤
      2 * sphereIntegrand f r ω + 2 * sphereIntegrand g r ω := fun ω => by
    unfold sphereIntegrand
    rw [hadd, mul_left_comm, mul_left_comm 2 ((2 : ℝ) ^ n), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg zero_le_two _)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun A _ => ?_
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (cliffordCoordinatesL2 f (r • (ω : EuclideanSpace ℝ (Fin n))) A -
      cliffordCoordinatesL2 g (r • (ω : EuclideanSpace ℝ (Fin n))) A)]
  have hI : ∫ ω, sphereIntegrand (fun x => f x + g x) r ω ∂sphereMeasure n ≤
      2 * ∫ ω, sphereIntegrand f r ω ∂sphereMeasure n +
        2 * ∫ ω, sphereIntegrand g r ω ∂sphereMeasure n := by
    rw [← integral_const_mul 2 (sphereIntegrand f r), ← integral_const_mul 2 (sphereIntegrand g r),
      ← integral_add (hint.const_mul 2) (hint'.const_mul 2)]
    exact integral_mono_of_nonneg
      (Filter.Eventually.of_forall (sphereIntegrand_nonneg _ r))
      ((hint.const_mul 2).add (hint'.const_mul 2)) (Filter.Eventually.of_forall hpt)
  have hle : sphereIntegralSq (fun x => f x + g x) r ≤
      2 * sphereIntegralSq f r + 2 * sphereIntegralSq g r := by
    unfold sphereIntegralSq
    have h := mul_le_mul_of_nonneg_left hI (pow_nonneg hr0 (n - 1))
    linarith
  linarith [hCf r hr0 hr, hCg r hr0 hr]

/-- **Right multiples** [BDS82, 24.16, p. 191]: with `g`, also `gλ` has bounded sphere
integrals, `∫_{∂B_r} |gλ|₀² dS ≤ K ∫_{∂B_r} |g|₀² dS` with `K` depending on `λ` only. -/
theorem HasBoundedSphereIntegrals.mul_right {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : HasBoundedSphereIntegrals g) (c : EuclideanCliffordAlgebra n) :
    HasBoundedSphereIntegrals fun x => g x * c := by
  obtain ⟨hgc, Cg, hCg⟩ := hg
  obtain ⟨K, hK0, hK⟩ := exists_sum_sq_coord_mul_le c
  set E := euclideanCliffordCoordinateEquiv n
  let M : EuclideanCliffordCoordinates n →ₗ[ℝ] EuclideanCliffordCoordinates n :=
    E.toLinearMap ∘ₗ LinearMap.mulRight ℝ c ∘ₗ E.symm.toLinearMap
  have hmul : ∀ y, cliffordCoordinatesL2 (fun x => g x * c) y =
      LinearMap.toContinuousLinearMap M (cliffordCoordinatesL2 g y) := fun y => by
    simp [M, E, cliffordCoordinatesL2, cliffordCoordinates_apply]
  refine ⟨((LinearMap.toContinuousLinearMap M).continuous.comp_continuousOn hgc).congr
    fun y _ => hmul y, K * Cg, fun r hr0 hr => ?_⟩
  have hpt : ∀ ω, sphereIntegrand (fun x => g x * c) r ω ≤ K * sphereIntegrand g r ω :=
    fun ω => by
      unfold sphereIntegrand
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg zero_le_two _)
      exact hK _
  exact (sphereIntegralSq_le_of_integrand_le hr0 (integrable_sphereIntegrand hgc hr0 hr) hpt).trans
    (mul_le_mul_of_nonneg_left (hCg r hr0 hr) hK0)

/-- **`ML₂(∂B; A)` is a right `A`-module** [BDS82, 24.16, p. 191]: with `f` and `g`, also
`f + gλ` has bounded sphere integrals, for every `λ ∈ A`. -/
theorem HasBoundedSphereIntegrals.add_mul_right
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : HasBoundedSphereIntegrals f)
    (hg : HasBoundedSphereIntegrals g) (c : EuclideanCliffordAlgebra n) :
    HasBoundedSphereIntegrals fun x => f x + g x * c :=
  hf.add (hg.mul_right c)

/-- The zero function has bounded sphere integrals. -/
theorem hasBoundedSphereIntegrals_zero :
    HasBoundedSphereIntegrals (0 : EuclideanPoint n → EuclideanCliffordAlgebra n) := by
  have h0 : cliffordCoordinatesL2 (0 : EuclideanPoint n → EuclideanCliffordAlgebra n) = 0 := by
    funext y
    simp [cliffordCoordinatesL2, cliffordCoordinates_apply]
  refine ⟨h0 ▸ continuousOn_const, 0, fun r _ _ => le_of_eq ?_⟩
  simp [sphereIntegralSq, sphereIntegrand, h0]

/-- **The right `A`-module `ML₂(∂B; A)`, as a real vector space** [BDS82, 24.16, p. 191]: the
functions with bounded sphere integrals, closed under sums and, by `mul_right`, under right
multiplication by every `λ ∈ A`; real multiples are the right multiples by `c · 1`. -/
def boundedSphereIntegrals (n : ℕ) :
    Submodule ℝ (EuclideanPoint n → EuclideanCliffordAlgebra n) where
  carrier := {g | HasBoundedSphereIntegrals g}
  add_mem' hf hg := hf.add hg
  zero_mem' := hasBoundedSphereIntegrals_zero
  smul_mem' c g hg := by
    have h := hg.mul_right (algebraMap ℝ (EuclideanCliffordAlgebra n) c)
    have he : (fun x => g x * algebraMap ℝ (EuclideanCliffordAlgebra n) c) = c • g := by
      funext x
      rw [Pi.smul_apply, Algebra.smul_def, Algebra.commutes]
    exact he ▸ h

/-- Right multiplication preserves `boundedSphereIntegrals` [BDS82, 24.16, p. 191]. -/
theorem mul_right_mem_boundedSphereIntegrals {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : g ∈ boundedSphereIntegrals n) (c : EuclideanCliffordAlgebra n) :
    (fun x => g x * c) ∈ boundedSphereIntegrals n :=
  HasBoundedSphereIntegrals.mul_right hg c

/-- The polarization of `∫_{∂B_r} |·|₀² dS`: `r^{n−1} ∫_{S^{n−1}} 2ⁿ ∑_A f_A(rω) g_A(rω) dσ(ω)`,
the real part of the pairing `(f, g)_R` before the limit [BDS82, 24.16, p. 191]. -/
def sphereIntegralPair (f g : EuclideanPoint n → EuclideanCliffordAlgebra n) (r : ℝ) : ℝ :=
  r ^ (n - 1) * ∫ ω, (2 : ℝ) ^ n * ∑ A,
    cliffordCoordinatesL2 f (r • (ω : EuclideanSpace ℝ (Fin n))) A *
      cliffordCoordinatesL2 g (r • (ω : EuclideanSpace ℝ (Fin n))) A ∂sphereMeasure n

/-- **The pairing is controlled by the sphere integrals** [BDS82, 24.16, p. 191]:
`|r^{n−1} ∫ 2ⁿ ∑_A f_A g_A dσ| ≤ (∫_{∂B_r} |f|₀² dS + ∫_{∂B_r} |g|₀² dS) / 2`. -/
theorem abs_sphereIntegralPair_le {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : ContinuousOn (cliffordCoordinatesL2 f) (ball 0 1))
    (hg : ContinuousOn (cliffordCoordinatesL2 g) (ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    |sphereIntegralPair f g r| ≤ (sphereIntegralSq f r + sphereIntegralSq g r) / 2 := by
  have hint := integrable_sphereIntegrand hf hr0 hr
  have hint' := integrable_sphereIntegrand hg hr0 hr
  set P : unitSphere n → ℝ := fun ω => (2 : ℝ) ^ n * ∑ A,
    cliffordCoordinatesL2 f (r • (ω : EuclideanSpace ℝ (Fin n))) A *
      cliffordCoordinatesL2 g (r • (ω : EuclideanSpace ℝ (Fin n))) A with hP
  have hpt : ∀ ω, |P ω| ≤ (sphereIntegrand f r ω + sphereIntegrand g r ω) / 2 := fun ω => by
    rw [hP, abs_mul, abs_of_nonneg (pow_nonneg zero_le_two _)]
    unfold sphereIntegrand
    rw [← mul_add, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg zero_le_two _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun A _ => ?_
    set a := cliffordCoordinatesL2 f (r • (ω : EuclideanSpace ℝ (Fin n))) A
    set b := cliffordCoordinatesL2 g (r • (ω : EuclideanSpace ℝ (Fin n))) A
    rw [abs_mul]
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  have hI : |∫ ω, P ω ∂sphereMeasure n| ≤
      (∫ ω, sphereIntegrand f r ω ∂sphereMeasure n +
        ∫ ω, sphereIntegrand g r ω ∂sphereMeasure n) / 2 := by
    rw [← integral_add hint hint', ← integral_div]
    refine (abs_integral_le_integral_abs).trans ?_
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      ((hint.add hint').div_const 2) (Filter.Eventually.of_forall hpt)
  unfold sphereIntegralPair sphereIntegralSq
  rw [← hP, abs_mul, abs_of_nonneg (pow_nonneg hr0 _)]
  have h := mul_le_mul_of_nonneg_left hI (pow_nonneg hr0 (n - 1))
  linarith

/-- **The pairing of two elements is bounded in `r`** [BDS82, 24.16, p. 191]: for `f`, `g` with
bounded sphere integrals, `r ↦ r^{n−1} ∫ 2ⁿ ∑_A f_A g_A dσ` is bounded on `[0, 1)`. -/
theorem HasBoundedSphereIntegrals.exists_abs_sphereIntegralPair_le
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : HasBoundedSphereIntegrals f)
    (hg : HasBoundedSphereIntegrals g) :
    ∃ C, ∀ r, 0 ≤ r → r < 1 → |sphereIntegralPair f g r| ≤ C := by
  obtain ⟨hfc, Cf, hCf⟩ := hf
  obtain ⟨hgc, Cg, hCg⟩ := hg
  refine ⟨(Cf + Cg) / 2, fun r hr0 hr => (abs_sphereIntegralPair_le hfc hgc hr0 hr).trans ?_⟩
  linarith [hCf r hr0 hr, hCg r hr0 hr]

end CliffordAnalysis

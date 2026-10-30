/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.RadialMeansPairing
public import CliffordAnalysis.Harmonic.SphericalExpansion
public import CliffordAnalysis.Spherical.Orthogonality
public import CliffordAnalysis.Spherical.Moments

/-!
# The space `H^h(∂B)` of real harmonic functions with bounded sphere integrals

[BDS82, 24.16, pp. 190–191] observes that the space `H^h(∂B_R)` of the real valued harmonic
functions `f` in `B_R` with `lim_{r → R⁻} ∫_{∂B_r} f² dS < +∞` is a real Hilbert space with the
inner product `(f, g)_R = lim_{r → R⁻} ∫_{∂B_r} f g dS` (citing its [22]), and that each component
`f_A` of `f ∈ ML₂(∂B_R; A)` belongs to `H^h(∂B_R)`. [BDS82, 24.17, p. 192] uses, again from its
[22], that `r ↦ ∫_{∂B_r} φ² dS` increases for `φ ∈ H^h(∂B_R)`.

Here `R = 1`, in the normalization of `AnalyticFunctional/RadialMeans.lean`:
`∫_{∂B_r} u² dS = r^{n−1} ∫_{S^{n−1}} u(rω)² dσ(ω)` (`scalarSphereIntegralSq`).

## Main results

* `integral_sq_sum_scalarSphereRestrict` — spherical harmonics of different degrees being
  orthogonal, `∫ (∑_{k<N} tᵏ Yₖ)² dσ = ∑_{k<N} t^{2k} ∫ Yₖ² dσ`.
* `exists_hasSum_integral_sq_of_harmonicOnNhd` — for `u` harmonic in `B(0, 1)`, `n ≥ 2`,
  `∫_{S^{n−1}} u(tω)² dσ(ω) = ∑ₖ t^{2k} cₖ` with `cₖ = ∫ Yₖ² dσ ≥ 0`, `Yₖ` the spherical harmonic
  components of `u` (`exists_hasSum_homogeneousHarmonic_ball`).
* `monotoneOn_scalarSphereIntegralSq` — **`r ↦ ∫_{∂B_r} u² dS` increases on `[0, 1)`** for `u`
  real harmonic in the ball, `n ≥ 2` [BDS82, 24.17, p. 192].
* `MemHardyHarmonic`, `memHardyHarmonic_iff` — **`H^h(∂B)`** [BDS82, 24.16, pp. 190–191]:
  harmonic in the ball with bounded sphere integrals, equivalently with a finite limit as
  `r → 1⁻`.
* `hardyHarmonic` — `H^h(∂B)` as a real subspace of `ℝⁿ → ℝ`.
* `hardyHarmonicPairing`, `tendsto_hardyHarmonicPairing` — **`(u, v)_R = lim ∫_{∂B_r} u v dS`
  exists** [BDS82, 24.16, p. 191], by polarization.
* `hardyHarmonicPairing_comm`, `hardyHarmonicPairing_add_right`, `hardyHarmonicPairing_smul_right`,
  `hardyHarmonicPairing_self_nonneg`, `hardyHarmonicPairing_self_eq_zero_iff` — it is symmetric,
  linear, positive and definite: a real inner product on `H^h(∂B)`.
* `MemML2Sphere.memHardyHarmonic_coord` — **each component `f_A` of `f ∈ ML₂(∂B; A)` belongs to
  `H^h(∂B)`** [BDS82, 24.16, p. 191].

## Deviations

`R = 1`, `ℝⁿ`, `n ≥ 2`, and harmonic in the ball is mathlib's `HarmonicOnNhd u (ball 0 1)`. The
finite limit of the source is read as a bound on `[0, 1)`, equivalent by the monotonicity
(`memHardyHarmonic_iff`). The monotonicity, which the source takes from its [22], is proved here
from the expansion in spherical harmonics on smaller balls and their orthogonality. The
completeness of `H^h(∂B_R)` (that it is a Hilbert space, not only an inner product space) is
`AnalyticFunctional/RadialMeansHarmonicCompleteness.lean`. The source's identity
`∫_{∂B_r} |f + gλ|₀² dS = 2ⁿ ∑_A ∫_{∂B_r} (f_A + ∑_{B Δ C = A} g_B λ_C)² dS` [BDS82, 24.16, p. 191]
omits the signs of `e_B e_C = ±e_{B Δ C}` (for `f = 0`, `g = λ = e₁ + e₂` in `Cl_{0,n}`,
`gλ = −2`, while the printed sum gives `2` in the coordinate `e₁₂`); it is not used here, the
module property being
`HasBoundedSphereIntegrals.add_mul_right` in `AnalyticFunctional/RadialMeans.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric MeasureTheory

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-! ## The sphere integrals of a real function -/

/-- `∫_{∂B_r} u² dS = r^{n−1} ∫_{S^{n−1}} u(rω)² dσ(ω)` [BDS82, 24.16, pp. 190–191]. -/
def scalarSphereIntegralSq (u : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ) : ℝ :=
  r ^ (n - 1) * ∫ ω, u (r • (ω : EuclideanSpace ℝ (Fin n))) ^ 2 ∂sphereMeasure n

/-- `∫_{∂B_r} u v dS = r^{n−1} ∫_{S^{n−1}} u(rω) v(rω) dσ(ω)` [BDS82, 24.16, p. 191]. -/
def scalarSphereIntegralPair (u v : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ) : ℝ :=
  r ^ (n - 1) * ∫ ω, u (r • (ω : EuclideanSpace ℝ (Fin n))) *
    v (r • (ω : EuclideanSpace ℝ (Fin n))) ∂sphereMeasure n

theorem scalarSphereIntegralSq_nonneg (u : EuclideanSpace ℝ (Fin n) → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ scalarSphereIntegralSq u r :=
  mul_nonneg (pow_nonneg hr _) (integral_nonneg fun _ => sq_nonneg _)

theorem scalarSphereIntegralPair_self (u : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ) :
    scalarSphereIntegralPair u u r = scalarSphereIntegralSq u r := by
  simp only [scalarSphereIntegralPair, scalarSphereIntegralSq, sq]

theorem scalarSphereIntegralPair_comm (u v : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ) :
    scalarSphereIntegralPair u v r = scalarSphereIntegralPair v u r := by
  simp only [scalarSphereIntegralPair, mul_comm (u _)]

/-- The trace `ω ↦ u(rω)` of a function continuous in the ball is continuous, `0 ≤ r < 1`. -/
theorem continuous_comp_smul_unitSphere {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContinuousOn u (ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Continuous fun ω : unitSphere n => u (r • (ω : EuclideanSpace ℝ (Fin n))) :=
  hu.comp_continuous (continuous_subtype_val.const_smul r) fun ω => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0,
      mem_unitSphere_iff.1 ω.2, mul_one]
    exact hr

theorem integrable_comp_smul_mul {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContinuousOn u (ball 0 1)) (hv : ContinuousOn v (ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 1) :
    Integrable (fun ω : unitSphere n => u (r • (ω : EuclideanSpace ℝ (Fin n))) *
      v (r • (ω : EuclideanSpace ℝ (Fin n)))) (sphereMeasure n) :=
  integrable_sphereMeasure_of_continuous
    ((continuous_comp_smul_unitSphere hu hr0 hr).mul (continuous_comp_smul_unitSphere hv hr0 hr))

/-- **Polarization**: `∫_{∂B_r} u v dS = (∫_{∂B_r} (u + v)² dS − ∫_{∂B_r} (u − v)² dS) / 4`. -/
theorem scalarSphereIntegralPair_eq {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContinuousOn u (ball 0 1)) (hv : ContinuousOn v (ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 1) :
    scalarSphereIntegralPair u v r =
      (scalarSphereIntegralSq (u + v) r - scalarSphereIntegralSq (u - v) r) / 4 := by
  have hcu := continuous_comp_smul_unitSphere hu hr0 hr
  have hcv := continuous_comp_smul_unitSphere hv hr0 hr
  have h : ∫ ω, (u + v) (r • (ω : 𝔼)) ^ 2 ∂sphereMeasure n -
      ∫ ω, (u - v) (r • (ω : 𝔼)) ^ 2 ∂sphereMeasure n =
        4 * ∫ ω, u (r • (ω : 𝔼)) * v (r • (ω : 𝔼)) ∂sphereMeasure n := by
    have i1 : Integrable (fun ω : unitSphere n => (u + v) (r • (ω : 𝔼)) ^ 2) (sphereMeasure n) :=
      integrable_sphereMeasure_of_continuous ((hcu.add hcv).pow 2)
    have i2 : Integrable (fun ω : unitSphere n => (u - v) (r • (ω : 𝔼)) ^ 2) (sphereMeasure n) :=
      integrable_sphereMeasure_of_continuous ((hcu.sub hcv).pow 2)
    rw [← integral_const_mul, ← integral_sub i1 i2]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [scalarSphereIntegralPair, scalarSphereIntegralSq, scalarSphereIntegralSq, ← mul_sub, h]
  ring

/-! ## Monotonicity -/

/-- **Spherical harmonics of different degrees are orthogonal**, for a finite sum:
`∫ (∑_{k<N} tᵏ Yₖ)² dσ = ∑_{k<N} t^{2k} ∫ Yₖ² dσ` for `Yₖ` the restrictions of `pₖ ∈ H_k`. -/
theorem integral_sq_sum_scalarSphereRestrict {p : ℕ → MvPolynomial (Fin n) ℝ}
    (hp : ∀ k, p k ∈ scalarHarmonicSubmodule n k) (t : ℝ) (N : ℕ) :
    ∫ ω, (∑ k ∈ Finset.range N, t ^ k * scalarSphereRestrict n (p k) ω) ^ 2 ∂sphereMeasure n =
      ∑ k ∈ Finset.range N,
        (t ^ k) ^ 2 * ∫ ω, scalarSphereRestrict n (p k) ω ^ 2 ∂sphereMeasure n := by
  have hc : ∀ k, Continuous (scalarSphereRestrict n (p k)) := fun k =>
    continuous_scalarSphereRestrict (p k)
  have hint : ∀ k l, Integrable (fun ω => t ^ k * scalarSphereRestrict n (p k) ω *
      (t ^ l * scalarSphereRestrict n (p l) ω)) (sphereMeasure n) := fun k l =>
    integrable_sphereMeasure_of_continuous
      ((continuous_const.mul (hc k)).mul (continuous_const.mul (hc l)))
  have hkl : ∀ k l, ∫ ω, t ^ k * scalarSphereRestrict n (p k) ω *
      (t ^ l * scalarSphereRestrict n (p l) ω) ∂sphereMeasure n =
        t ^ k * t ^ l * ∫ ω, scalarSphereRestrict n (p k) ω * scalarSphereRestrict n (p l) ω
          ∂sphereMeasure n := fun k l => by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    ring
  simp_rw [sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint k l]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [integral_finsetSum _ fun l _ => hint k l, Finset.sum_eq_single k]
  · rw [hkl]
  · intro l _ hlk
    rw [hkl, integral_scalarSphereRestrict_mul_eq_zero_of_ne (hp k) (hp l) (Ne.symm hlk),
      mul_zero]
  · intro h
    exact absurd hk h

/-- **The sphere means of `u²` as a power series**, `n ≥ 2`: for `u` harmonic in `B(0, 1)` and
`s < 1` there are `cₖ ≥ 0` with `∫_{S^{n−1}} u(tω)² dσ(ω) = ∑ₖ t^{2k} cₖ` for `0 ≤ t ≤ s`;
`cₖ = ∫ Yₖ² dσ`, `Yₖ` the components of `u` in spherical harmonics on a ball `B(0, R)`,
`s < R < 1` (`exists_hasSum_homogeneousHarmonic_ball`), which are orthogonal. -/
theorem exists_hasSum_integral_sq_of_harmonicOnNhd (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : InnerProductSpace.HarmonicOnNhd u (ball 0 1))
    {s : ℝ} (hs : s < 1) :
    ∃ c : ℕ → ℝ, (∀ k, 0 ≤ c k) ∧ ∀ t : ℝ, 0 ≤ t → t ≤ s →
      HasSum (fun k => (t ^ k) ^ 2 * c k)
        (∫ ω, u (t • (ω : EuclideanSpace ℝ (Fin n))) ^ 2 ∂sphereMeasure n) := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (max s 0 + 1) / 2 := ⟨_, rfl⟩
  have hm1 : max s 0 < 1 := max_lt hs one_pos
  have hR0 : 0 < R := by rw [hR]; linarith [le_max_right s 0]
  have hR1 : R < 1 := by rw [hR]; linarith
  have hsR : s < R := by rw [hR]; linarith [le_max_left s 0]
  have hc : ContinuousOn u (closedBall 0 R) :=
    hu.continuousOn.mono (closedBall_subset_ball hR1)
  have hu' : InnerProductSpace.HarmonicOnNhd u (ball 0 R) :=
    hu.mono (ball_subset_ball hR1.le)
  obtain ⟨p, hp, hsum, hbound, -⟩ := exists_hasSum_homogeneousHarmonic_ball hn hR0 hc hu'
  obtain ⟨C, hC, hCb⟩ := hbound s hsR
  refine ⟨fun k => ∫ ω, scalarSphereRestrict n (p k) ω ^ 2 ∂sphereMeasure n,
    fun k => integral_nonneg fun ω => sq_nonneg _, fun t ht0 hts => ?_⟩
  have hval : ∀ (ω : unitSphere n) (k : ℕ),
      MvPolynomial.eval (euclideanSpaceEquiv n (t • (ω : 𝔼) - 0)) (p k) =
        t ^ k * scalarSphereRestrict n (p k) ω := fun ω k => by
    rw [sub_zero, map_smul,
      mvPolynomial_eval_smul_of_isHomogeneous ((mem_scalarHarmonicSubmodule _).1 (hp k)).1]
    rfl
  have hnorm : ∀ ω : unitSphere n, ‖t • (ω : 𝔼)‖ = t := fun ω => by
    rw [norm_smul, mem_unitSphere_iff.1 ω.2, mul_one, Real.norm_eq_abs, abs_of_nonneg ht0]
  have hball : ∀ ω : unitSphere n, t • (ω : 𝔼) ∈ ball (0 : 𝔼) R := fun ω => by
    rw [mem_ball_zero_iff, hnorm]
    linarith
  have hcball : ∀ ω : unitSphere n, t • (ω : 𝔼) ∈ closedBall (0 : 𝔼) s := fun ω => by
    rw [mem_closedBall_zero_iff, hnorm]
    exact hts
  have hpt : ∀ ω : unitSphere n, Tendsto
      (fun N => ∑ k ∈ Finset.range N, t ^ k * scalarSphereRestrict n (p k) ω) atTop
        (𝓝 (u (t • (ω : 𝔼)))) := fun ω => by
    have h := hsum _ (hball ω)
    simp only [hval] at h
    exact h.tendsto_sum_nat
  obtain ⟨M, hM⟩ : ∃ M, M = ∑' k, |C k| := ⟨_, rfl⟩
  have hbd : ∀ (N : ℕ) (ω : unitSphere n),
      |∑ k ∈ Finset.range N, t ^ k * scalarSphereRestrict n (p k) ω| ≤ M := fun N ω => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hM]
    refine le_trans ?_ (hC.abs.sum_le_tsum (Finset.range N) fun k _ => abs_nonneg _)
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← hval]
    exact (hCb k _ (hcball ω)).trans (le_abs_self _)
  have hcont : ∀ N, Continuous fun ω : unitSphere n =>
      (∑ k ∈ Finset.range N, t ^ k * scalarSphereRestrict n (p k) ω) ^ 2 := fun N =>
    (continuous_finsetSum _ fun k _ =>
      continuous_const.mul (continuous_scalarSphereRestrict (p k))).pow 2
  have hF : Tendsto (fun N => ∫ ω, (∑ k ∈ Finset.range N,
      t ^ k * scalarSphereRestrict n (p k) ω) ^ 2 ∂sphereMeasure n) atTop
        (𝓝 (∫ ω, u (t • (ω : 𝔼)) ^ 2 ∂sphereMeasure n)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M ^ 2)
      (fun N => (hcont N).aestronglyMeasurable) (integrable_const _)
      (fun N => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => (hpt ω).pow 2)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbd N ω) 2
  rw [hasSum_iff_tendsto_nat_of_nonneg
    (fun k => mul_nonneg (sq_nonneg _) (integral_nonneg fun ω => sq_nonneg _))]
  exact hF.congr fun N => integral_sq_sum_scalarSphereRestrict hp t N

/-- **The sphere integrals of a harmonic function increase** [BDS82, 24.17, p. 192], `n ≥ 2`:
for `u` real harmonic in `B(0, 1)`, `r ↦ ∫_{∂B_r} u² dS` is monotone on `[0, 1)`. The source
takes this from its [22]; here from `exists_hasSum_integral_sq_of_harmonicOnNhd`. -/
theorem monotoneOn_scalarSphereIntegralSq (hn : 2 ≤ n) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (ball 0 1)) :
    MonotoneOn (scalarSphereIntegralSq u) (Set.Ico 0 1) := by
  intro r hr s hs hrs
  obtain ⟨c, hc0, hc⟩ := exists_hasSum_integral_sq_of_harmonicOnNhd hn hu hs.2
  have hle : ∫ ω, u (r • (ω : 𝔼)) ^ 2 ∂sphereMeasure n ≤
      ∫ ω, u (s • (ω : 𝔼)) ^ 2 ∂sphereMeasure n :=
    hasSum_le (fun k => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (pow_nonneg hr.1 k) (pow_le_pow_left₀ hr.1 hrs k) 2) (hc0 k))
      (hc r hr.1 hrs) (hc s hs.1 le_rfl)
  exact mul_le_mul (pow_le_pow_left₀ hr.1 hrs _) hle (integral_nonneg fun _ => sq_nonneg _)
    (pow_nonneg hs.1 _)

/-! ## The space `H^h(∂B)` -/

/-- **`H^h(∂B)`** [BDS82, 24.16, pp. 190–191]: `u` is real harmonic in `B(0, 1)` and
`∫_{∂B_r} u² dS` is bounded for `0 ≤ r < 1` (equivalently converges as `r → 1⁻`,
`memHardyHarmonic_iff`). -/
def MemHardyHarmonic (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  InnerProductSpace.HarmonicOnNhd u (ball 0 1) ∧
    ∃ C, ∀ r, 0 ≤ r → r < 1 → scalarSphereIntegralSq u r ≤ C

/-- **Bounded sphere integrals are the source's finite limit** [BDS82, 24.16, pp. 190–191], `n ≥ 2`:
for `u` harmonic in `B(0, 1)`, `u ∈ H^h(∂B)` iff `∫_{∂B_r} u² dS` converges as `r → 1⁻`. -/
theorem memHardyHarmonic_iff (hn : 2 ≤ n) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (ball 0 1)) :
    MemHardyHarmonic u ↔ ∃ L, Tendsto (scalarSphereIntegralSq u) (𝓝[<] 1) (𝓝 L) := by
  have hmono := monotoneOn_scalarSphereIntegralSq hn hu
  constructor
  · rintro ⟨-, C, hC⟩
    refine ⟨_, (hmono.mono Set.Ioo_subset_Ico_self).tendsto_nhdsWithin_Ioo_left
      ⟨1 / 2, by norm_num, by norm_num⟩ ⟨C, ?_⟩⟩
    rintro _ ⟨r, hr, rfl⟩
    exact hC r hr.1.le hr.2
  · rintro ⟨L, hL⟩
    refine ⟨hu, L + 1, fun r hr0 hr1 => ?_⟩
    obtain ⟨t, ht, ht1⟩ := ((hL.eventually (gt_mem_nhds (lt_add_one L))).and
      (Ioo_mem_nhdsLT hr1 : Set.Ioo r 1 ∈ 𝓝[<] (1 : ℝ))).exists
    exact (hmono ⟨hr0, hr1⟩ ⟨hr0.trans ht1.1.le, ht1.2⟩ ht1.1.le).trans ht.le

theorem MemHardyHarmonic.tendsto (hn : 2 ≤ n) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemHardyHarmonic u) : ∃ L, Tendsto (scalarSphereIntegralSq u) (𝓝[<] 1) (𝓝 L) :=
  (memHardyHarmonic_iff hn hu.1).1 hu

theorem MemHardyHarmonic.continuousOn {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemHardyHarmonic u) : ContinuousOn u (ball 0 1) :=
  hu.1.continuousOn

/-- `H^h(∂B)` is closed under addition: `(u + v)² ≤ 2u² + 2v²`. -/
theorem MemHardyHarmonic.add {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemHardyHarmonic u)
    (hv : MemHardyHarmonic v) : MemHardyHarmonic (u + v) := by
  obtain ⟨hu1, C, hC⟩ := hu
  obtain ⟨hv1, D, hD⟩ := hv
  refine ⟨hu1.add hv1, 2 * C + 2 * D, fun r hr0 hr1 => ?_⟩
  have hcu := continuous_comp_smul_unitSphere hu1.continuousOn hr0 hr1
  have hcv := continuous_comp_smul_unitSphere hv1.continuousOn hr0 hr1
  have hle : scalarSphereIntegralSq (u + v) r ≤
      2 * scalarSphereIntegralSq u r + 2 * scalarSphereIntegralSq v r := by
    have hint : ∫ ω, (u + v) (r • (ω : 𝔼)) ^ 2 ∂sphereMeasure n ≤
        2 * ∫ ω, u (r • (ω : 𝔼)) ^ 2 ∂sphereMeasure n +
          2 * ∫ ω, v (r • (ω : 𝔼)) ^ 2 ∂sphereMeasure n := by
      have i1 : Integrable (fun ω : unitSphere n => 2 * u (r • (ω : 𝔼)) ^ 2) (sphereMeasure n) :=
        integrable_sphereMeasure_of_continuous (continuous_const.mul (hcu.pow 2))
      have i2 : Integrable (fun ω : unitSphere n => 2 * v (r • (ω : 𝔼)) ^ 2) (sphereMeasure n) :=
        integrable_sphereMeasure_of_continuous (continuous_const.mul (hcv.pow 2))
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
      refine integral_mono (integrable_sphereMeasure_of_continuous ((hcu.add hcv).pow 2))
        (integrable_sphereMeasure_of_continuous
          ((continuous_const.mul (hcu.pow 2)).add (continuous_const.mul (hcv.pow 2))))
        fun ω => ?_
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (u (r • (ω : 𝔼)) - v (r • (ω : 𝔼)))]
    have hp : 0 ≤ r ^ (n - 1) := pow_nonneg hr0 _
    rw [scalarSphereIntegralSq, scalarSphereIntegralSq, scalarSphereIntegralSq]
    nlinarith [mul_le_mul_of_nonneg_left hint hp]
  linarith [hC r hr0 hr1, hD r hr0 hr1]

/-- `∫_{∂B_r} (cu)² dS = c² ∫_{∂B_r} u² dS`. -/
theorem scalarSphereIntegralSq_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ) :
    scalarSphereIntegralSq (c • u) r = c ^ 2 * scalarSphereIntegralSq u r := by
  simp only [scalarSphereIntegralSq, Pi.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]
  ring

/-- `H^h(∂B)` is closed under multiplication by real scalars. -/
theorem MemHardyHarmonic.smul {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemHardyHarmonic u)
    (c : ℝ) : MemHardyHarmonic (c • u) := by
  obtain ⟨hu1, C, hC⟩ := hu
  refine ⟨hu1.const_smul, c ^ 2 * C, fun r hr0 hr1 => ?_⟩
  rw [scalarSphereIntegralSq_smul]
  exact mul_le_mul_of_nonneg_left (hC r hr0 hr1) (sq_nonneg c)

theorem MemHardyHarmonic.sub {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemHardyHarmonic u)
    (hv : MemHardyHarmonic v) : MemHardyHarmonic (u - v) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v]
  exact hu.add (hv.smul _)

theorem memHardyHarmonic_zero : MemHardyHarmonic (0 : EuclideanSpace ℝ (Fin n) → ℝ) :=
  ⟨fun _ _ => InnerProductSpace.harmonicAt_const (0 : ℝ), 0, fun r _ _ => by
    simp [scalarSphereIntegralSq]⟩

/-- **`H^h(∂B)` as a real vector space** [BDS82, 24.16, pp. 190–191]. -/
def hardyHarmonic (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ) where
  carrier := {u | MemHardyHarmonic u}
  add_mem' hu hv := MemHardyHarmonic.add hu hv
  zero_mem' := memHardyHarmonic_zero
  smul_mem' c _ hu := MemHardyHarmonic.smul hu c

theorem mem_hardyHarmonic {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    u ∈ hardyHarmonic n ↔ MemHardyHarmonic u :=
  Iff.rfl

/-! ## The inner product `(u, v)_R` -/

/-- **The inner product `(u, v)_R = lim_{r → 1⁻} ∫_{∂B_r} u v dS`** of `H^h(∂B)`
[BDS82, 24.16, p. 191]; the limit exists (`tendsto_hardyHarmonicPairing`). -/
def hardyHarmonicPairing (u v : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  limUnder (𝓝[<] (1 : ℝ)) (scalarSphereIntegralPair u v)

/-- **`(u, v)_R` is meaningful** [BDS82, 24.16, p. 191], `n ≥ 2`: for `u, v ∈ H^h(∂B)`,
`∫_{∂B_r} u v dS` converges as `r → 1⁻`, by polarization and the monotone convergence of the
sphere integrals of `u ± v`. -/
theorem tendsto_hardyHarmonicPairing (hn : 2 ≤ n) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemHardyHarmonic u) (hv : MemHardyHarmonic v) :
    Tendsto (scalarSphereIntegralPair u v) (𝓝[<] 1) (𝓝 (hardyHarmonicPairing u v)) := by
  obtain ⟨L₁, h₁⟩ := (hu.add hv).tendsto hn
  obtain ⟨L₂, h₂⟩ := (hu.sub hv).tendsto hn
  have h : Tendsto (scalarSphereIntegralPair u v) (𝓝[<] 1) (𝓝 ((L₁ - L₂) / 4)) := by
    refine ((h₁.sub h₂).div_const 4).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    exact (scalarSphereIntegralPair_eq hu.continuousOn hv.continuousOn hr.1.le hr.2).symm
  exact tendsto_nhds_limUnder ⟨_, h⟩

theorem hardyHarmonicPairing_eq_of_tendsto {u v : EuclideanSpace ℝ (Fin n) → ℝ} {a : ℝ}
    (h : Tendsto (scalarSphereIntegralPair u v) (𝓝[<] 1) (𝓝 a)) :
    hardyHarmonicPairing u v = a :=
  h.limUnder_eq

/-- **Symmetry** [BDS82, 24.16, pp. 190–191]: `(u, v)_R = (v, u)_R`. -/
theorem hardyHarmonicPairing_comm (u v : EuclideanSpace ℝ (Fin n) → ℝ) :
    hardyHarmonicPairing u v = hardyHarmonicPairing v u := by
  rw [hardyHarmonicPairing, hardyHarmonicPairing]
  congr 1
  funext r
  exact scalarSphereIntegralPair_comm u v r

/-- **Additivity** [BDS82, 24.16, pp. 190–191], `n ≥ 2`: `(u, v + w)_R = (u, v)_R + (u, w)_R`. -/
theorem hardyHarmonicPairing_add_right (hn : 2 ≤ n) {u v w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemHardyHarmonic u) (hv : MemHardyHarmonic v) (hw : MemHardyHarmonic w) :
    hardyHarmonicPairing u (v + w) = hardyHarmonicPairing u v + hardyHarmonicPairing u w := by
  refine hardyHarmonicPairing_eq_of_tendsto (((tendsto_hardyHarmonicPairing hn hu hv).add
    (tendsto_hardyHarmonicPairing hn hu hw)).congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  rw [scalarSphereIntegralPair, scalarSphereIntegralPair, scalarSphereIntegralPair, ← mul_add,
    ← integral_add (integrable_comp_smul_mul hu.continuousOn hv.continuousOn hr.1.le hr.2)
      (integrable_comp_smul_mul hu.continuousOn hw.continuousOn hr.1.le hr.2)]
  simp only [Pi.add_apply, mul_add]

/-- **Homogeneity** [BDS82, 24.16, pp. 190–191], `n ≥ 2`: `(u, cv)_R = c (u, v)_R`. -/
theorem hardyHarmonicPairing_smul_right (hn : 2 ≤ n) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemHardyHarmonic u) (hv : MemHardyHarmonic v) (c : ℝ) :
    hardyHarmonicPairing u (c • v) = c * hardyHarmonicPairing u v := by
  refine hardyHarmonicPairing_eq_of_tendsto
    (((tendsto_hardyHarmonicPairing hn hu hv).const_mul c).congr fun r => ?_)
  simp only [scalarSphereIntegralPair, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
    integral_const_mul]

/-- `∫_{∂B_r} u² dS → (u, u)_R` as `r → 1⁻`, `n ≥ 2` [BDS82, 24.16, pp. 190–191]. -/
theorem tendsto_scalarSphereIntegralSq_hardyHarmonicPairing_self (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemHardyHarmonic u) :
    Tendsto (scalarSphereIntegralSq u) (𝓝[<] 1) (𝓝 (hardyHarmonicPairing u u)) :=
  (tendsto_hardyHarmonicPairing hn hu hu).congr fun r => scalarSphereIntegralPair_self u r

/-- **Positivity** [BDS82, 24.16, pp. 190–191], `n ≥ 2`: `0 ≤ (u, u)_R` for `u ∈ H^h(∂B)`. -/
theorem hardyHarmonicPairing_self_nonneg (hn : 2 ≤ n) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemHardyHarmonic u) : 0 ≤ hardyHarmonicPairing u u := by
  refine ge_of_tendsto (tendsto_scalarSphereIntegralSq_hardyHarmonicPairing_self hn hu) ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  exact scalarSphereIntegralSq_nonneg u hr.1.le

/-- **Definiteness** [BDS82, 24.16, pp. 190–191], `n ≥ 2`: for `u ∈ H^h(∂B)`, `(u, u)_R = 0` iff
`u = 0` in `B(0, 1)`. Through the monotonicity: each sphere integral is at most the limit `0`, so
`u` vanishes on each sphere `∂B_r`, `0 < r < 1`, the surface measure charging open sets, and
`u(0) = 0` by continuity. -/
theorem hardyHarmonicPairing_self_eq_zero_iff (hn : 2 ≤ n) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemHardyHarmonic u) :
    hardyHarmonicPairing u u = 0 ↔ ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, u x = 0 := by
  have h := tendsto_scalarSphereIntegralSq_hardyHarmonicPairing_self hn hu
  have hc := hu.continuousOn
  constructor
  · intro h0
    rw [h0] at h
    have hmono := monotoneOn_scalarSphereIntegralSq hn hu.1
    have htr : ∀ r : ℝ, 0 < r → r < 1 → ∀ ω : unitSphere n, u (r • (ω : 𝔼)) = 0 :=
      fun r hr0 hr1 => by
        have hle : scalarSphereIntegralSq u r ≤ 0 := by
          refine ge_of_tendsto h ?_
          filter_upwards [Ioo_mem_nhdsLT hr1] with s hs
          exact hmono ⟨hr0.le, hr1⟩ ⟨hr0.le.trans hs.1.le, hs.2⟩ hs.1.le
        have heq : scalarSphereIntegralSq u r = 0 :=
          le_antisymm hle (scalarSphereIntegralSq_nonneg u hr0.le)
        have hI : ∫ ω, u (r • (ω : 𝔼)) ^ 2 ∂sphereMeasure n = 0 := by
          rcases mul_eq_zero.1 heq with h1 | h1
          · exact absurd h1 (pow_ne_zero _ hr0.ne')
          · exact h1
        have hcr := continuous_comp_smul_unitSphere hc hr0.le hr1
        have hae := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _)
          (integrable_sphereMeasure_of_continuous (hcr.pow 2))).1 hI
        have hfun := (Continuous.ae_eq_iff_eq (sphereMeasure n) (hcr.pow 2)
          continuous_const).1 hae
        intro ω
        exact pow_eq_zero_iff (two_ne_zero) |>.1 (congrFun hfun ω)
    have hne : ∀ x ∈ ball (0 : 𝔼) 1, x ≠ 0 → u x = 0 := by
      intro x hx hx0
      have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
      have hω : ‖x‖⁻¹ • x ∈ unitSphere n := by
        rw [mem_unitSphere_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
      have h1 := htr ‖x‖ hxn hx1 ⟨‖x‖⁻¹ • x, hω⟩
      simp only at h1
      rwa [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul] at h1
    intro x hx
    by_cases hx0 : x = 0
    swap
    · exact hne x hx hx0
    subst hx0
    set v : 𝔼 := EuclideanSpace.single ⟨0, by omega⟩ 1
    have hv : ‖v‖ = 1 := by simp [v]
    have hpath : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
      have h' : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) :=
        (continuous_id.smul continuous_const).tendsto 0
      rw [zero_smul] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    have hcont : ContinuousAt u 0 :=
      hc.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    refine tendsto_nhds_unique (hcont.tendsto.comp hpath) (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have htv : ‖t • v‖ = t := by
      rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos ht.1]
    have hmem : t • v ∈ ball (0 : 𝔼) 1 := mem_ball_zero_iff.2 (by rw [htv]; exact ht.2)
    have hne0 : t • v ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at htv
      exact ht.1.ne htv
    exact (hne _ hmem hne0).symm
  · intro h0
    have h0' : Tendsto (scalarSphereIntegralSq u) (𝓝[<] 1) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
        have hz : ∀ ω : unitSphere n, u (r • (ω : 𝔼)) = 0 := fun ω => by
          refine h0 _ (mem_ball_zero_iff.2 ?_)
          rw [norm_smul, mem_unitSphere_iff.1 ω.2, mul_one, Real.norm_eq_abs,
            abs_of_nonneg hr.1.le]
          exact hr.2
        simp [scalarSphereIntegralSq, hz])
    exact tendsto_nhds_unique h h0'

/-! ## The components of `ML₂(∂B; A)` -/

/-- **Each component of `f ∈ ML₂(∂B; A)` belongs to `H^h(∂B)`** [BDS82, 24.16, p. 191]: the
coordinates of a monogenic function are harmonic, and
`2ⁿ ∫_{∂B_r} f_A² dS ≤ ∫_{∂B_r} |f|₀² dS`. -/
theorem MemML2Sphere.memHardyHarmonic_coord {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : MemML2Sphere f) (A : Finset (Fin n)) :
    MemHardyHarmonic fun x => cliffordCoordinatesL2 f x A := by
  have hcf := hf.continuousOn
  obtain ⟨Ω, hΩ, hg2, hD, hB, -, C, hC⟩ := hf
  have hH : InnerProductSpace.HarmonicOnNhd (fun x => cliffordCoordinatesL2 f x A)
      (ball 0 1) := fun y hy =>
    ((hg2.harmonicOnNhd hΩ hD) y (hB hy)).comp_CLM (ContinuousLinearMap.proj A)
  refine ⟨hH, C / 2 ^ n, fun r hr0 hr1 => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (hC r hr0 hr1)
  have hcu := continuous_comp_smul_unitSphere hH.continuousOn hr0 hr1
  have hint : ∫ ω, (2 : ℝ) ^ n * cliffordCoordinatesL2 f (r • (ω : 𝔼)) A ^ 2 ∂sphereMeasure n ≤
      ∫ ω, sphereIntegrand f r ω ∂sphereMeasure n := by
    refine integral_mono (integrable_sphereMeasure_of_continuous (continuous_const.mul
      (hcu.pow 2))) (integrable_sphereIntegrand hcf hr0 hr1) fun ω => ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.single_le_sum (f := fun B => cliffordCoordinatesL2 f (r • (ω : 𝔼)) B ^ 2)
      (fun B _ => sq_nonneg _) (Finset.mem_univ A)
  rw [integral_const_mul] at hint
  rw [scalarSphereIntegralSq, sphereIntegralSq]
  have hp : 0 ≤ r ^ (n - 1) := pow_nonneg hr0 _
  nlinarith [mul_le_mul_of_nonneg_left hint hp]

end CliffordAnalysis

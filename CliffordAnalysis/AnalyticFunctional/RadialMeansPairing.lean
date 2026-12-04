/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.TracePairing
public import CliffordAnalysis.AnalyticFunctional.RadialMeans

/-!
# The sphere integrals of `ML₂(∂B)` increase, and the inner product `(f, g)_R`

[BDS82, 24.13, p. 189] defines `ML₂(∂B_R; A)` as the `f ∈ M(B_R; A)` with
`lim_{r → R⁻} ∫_{∂B_r} |f|₀² dS < +∞`, and announces the inner product
`(f, g)_R = lim_{r → R⁻} ∫_{∂B_r} f̄ g dS` and the norm `‖f‖²_R = lim_{r → R⁻} ∫_{∂B_r} |f|₀² dS`.
[BDS82, 24.16, pp. 190–192] states that this limit is meaningful, that
`(f, g + h)_R = (f, g)_R + (f, h)_R`, `(f, gλ)_R = (f, g)_R λ`, `(f, g)_R = (g, f)_R‾`, that
`0 ≤ τ_{e₀}(f, f)_R = ‖f‖²_R < +∞` and that `‖f‖_R = 0` iff `f = 0` in `B_R`. [BDS82, 24.17,
p. 192] uses that `r ↦ ∫_{∂B_r} φ² dS` increases for harmonic `φ` (citing its [22]), so that
`r ↦ ∫_{∂B_r} |f|₀² dS` increases for `f` monogenic.

Here `R = 1`, in the normalization of `AnalyticFunctional/RadialMeans.lean`: `∫_{∂B_r} |f|₀² dS` is
`sphereIntegralSq f r = r^{n−1} ∫_{S^{n−1}} 2ⁿ ∑_A f_A(rω)² dσ(ω)`, and `∫_{∂B_r} f̄ g dS` is
`sphereIntegralInner f g r = r^{n−1} ∫_{S^{n−1}} f̄(rω) g(rω) dσ(ω)`.

## Main results

* `sphereIntegralSq_eq` — **the two normalizations**: `∫_{∂B_r} |g|₀² dS = r^{n−1} 2ⁿ ‖g_r‖²`,
  `‖g_r‖² = ∫_{S^{n−1}} [ḡ(rω) g(rω)]₀ dσ(ω)` the norm of `AnalyticFunctional/TraceBound.lean`.
* `monotoneOn_sphereScalarInner_radialTrace` — for `g` monogenic in the ball, `‖g_r‖²` increases
  on `(0, 1)`, from `‖g_r‖² = ∑ₖ r^{2k} ‖P(k) g‖²`.
* `monotoneOn_sphereIntegralSq` — **`r ↦ ∫_{∂B_r} |g|₀² dS` increases on `[0, 1)`**
  [BDS82, 24.17, p. 192], `n ≥ 2`.
* `hasBoundedSphereIntegrals_iff_exists_tendsto` — **bounded sphere integrals are the source's
  finite limit** [BDS82, 24.13]: for monogenic `g`, bounded on `[0, 1)` iff convergent as
  `r → 1⁻`.
* `MemML2Sphere` — the source's `ML₂(∂B; A)`; `MemML2Sphere.exists_tendsto` — its traces converge
  in `L²(S^{n−1}; Cl_{0,n})`.
* `hardyPairing`, `tendsto_hardyPairing` — **`(f, g)_R` is meaningful** [BDS82, 24.16, p. 191]:
  `∫_{∂B_r} f̄ g dS` converges as `r → 1⁻`, in coordinates; `hardyPairing_eq_cliffordSphereInnerL2`
  — the limit is the pairing of the boundary values.
* `hardyPairing_add_right`, `hardyPairing_mul_right`, `hardyPairing_comm` — **right linearity and
  Hermitian symmetry** [BDS82, 24.16, p. 191].
* `tendsto_sphereIntegralSq_hardyPairing_self`, `cliffordScalarCoord_hardyPairing_self_nonneg`,
  `cliffordScalarCoord_hardyPairing_self_eq_zero_iff` — **`τ_{e₀}(f, f)_R = ‖f‖²_R ≥ 0`, with
  equality iff `f = 0` in the ball** [BDS82, 24.16, pp. 191–192], `τ_{e₀} = 2ⁿ [·]₀`.

## Deviations

The source's `ℝ^{m+1}` with values in `A` is `ℝⁿ` with values in `Cl_{0,n}`, `n ≥ 2`, as in
`AnalyticFunctional/RadialMeans.lean`. Monogenic in the ball is read as `C²` with `D g = 0` on an
open set containing the ball, as in `AnalyticFunctional/TraceBound.lean`. The monotonicity is proved
for monogenic functions through their Taylor series, not for the real harmonic functions of the
source's [22]; the real space `H^h(∂B_R)` of [BDS82, 24.16, p. 190] is
`AnalyticFunctional/RadialMeansHarmonic.lean`. The limits are taken in the coordinates of
`Cl_{0,n}`, which carries no topology here. Definiteness is proved from the monotonicity rather than
from [BDS82, 24.15]. The bound `τ_{e₀}(fλ, fλ)_R ≤ |λ|₀² ‖f‖²_R` and the completeness of [BDS82,
24.17] are `AnalyticFunctional/RadialMeansCompleteness.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-! ## The two normalizations -/

/-- The trace `g_r = g(r ·)` of `g` on the sphere of radius `r`, read on `S^{n−1}`. -/
def radialTrace (g : EuclideanPoint n → EuclideanCliffordAlgebra n) (r : ℝ) :
    unitSphere n → EuclideanCliffordAlgebra n :=
  fun ω => g (euclideanSpaceEquiv n (r • (ω : EuclideanSpace ℝ (Fin n))))

/-- The integrand of `AnalyticFunctional/RadialMeans.lean` is `2ⁿ [ḡ(rω) g(rω)]₀`, since
`[ā a]₀ = ∑_A a_A²`. -/
theorem sphereIntegrand_eq (g : EuclideanPoint n → EuclideanCliffordAlgebra n) (r : ℝ)
    (ω : unitSphere n) :
    sphereIntegrand g r ω =
      2 ^ n * cliffordScalarCoord n (cliffordConj (radialTrace g r ω) * radialTrace g r ω) := by
  rw [sphereIntegrand, cliffordScalarCoord_cliffordConj_mul_self]
  rfl

/-- **The two normalizations** [BDS82, 24.13, p. 189; 24.16, p. 191]:
`∫_{∂B_r} |g|₀² dS = r^{n−1} 2ⁿ ∫_{S^{n−1}} [ḡ(rω) g(rω)]₀ dσ(ω)`, the last integral being
`‖g_r‖²` in `L²(S^{n−1}; Cl_{0,n})` (`norm_sq_sphereContinuousL2`). -/
theorem sphereIntegralSq_eq (g : EuclideanPoint n → EuclideanCliffordAlgebra n) (r : ℝ) :
    sphereIntegralSq g r =
      r ^ (n - 1) * (2 ^ n * sphereScalarInner (radialTrace g r) (radialTrace g r)) := by
  rw [sphereIntegralSq, sphereScalarInner]
  congr 1
  rw [← integral_const_mul]
  simp_rw [sphereIntegrand_eq]

theorem sphereIntegralSq_nonneg (g : EuclideanPoint n → EuclideanCliffordAlgebra n) {r : ℝ}
    (hr : 0 ≤ r) : 0 ≤ sphereIntegralSq g r := by
  rw [sphereIntegralSq_eq]
  exact mul_nonneg (pow_nonneg hr _)
    (mul_nonneg (by positivity) (sphereScalarInner_self_nonneg _))

/-- A `C^k` function on `Ω ⊇ B(0, 1)` is continuous on the ball, in coordinates. -/
theorem continuousOn_cliffordCoordinatesL2_of_cliffordContDiffOn {k : ℕ}
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hg : CliffordContDiffOn k g Ω) (hB : ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' Ω) :
    ContinuousOn (cliffordCoordinatesL2 g) (ball 0 1) :=
  ContinuousOn.comp (ContDiffOn.continuousOn hg)
    (euclideanSpaceEquiv n).continuous.continuousOn hB

/-- The trace `g_r` of a function continuous in the ball is continuous, for `0 ≤ r < 1`. -/
theorem continuous_sphereCoordinates_radialTrace
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : ContinuousOn (cliffordCoordinatesL2 g) (ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Continuous (sphereCoordinates (radialTrace g r)) :=
  continuous_cliffordCoordinatesL2_smul hg hr0 hr

/-! ## Monotonicity -/

/-- **`‖g_r‖²` increases on `(0, 1)`** for `g` monogenic in the ball, `n ≥ 2`: with the Taylor
series `g = ∑ₖ Qₖ/k!`, `‖g_r‖² = ∑ₖ r^{2k} ‖(Qₖ/k!)|_S‖²` (the argument of
`exists_tendsto_sphereContinuousL2_iff_bounded`). -/
theorem monotoneOn_sphereScalarInner_radialTrace (hn : 2 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hg : CliffordContDiffOn 2 g Ω) (hD : Set.EqOn (smoothDirac g) 0 Ω)
    (hB : ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' Ω) :
    MonotoneOn (fun r => sphereScalarInner (radialTrace g r) (radialTrace g r))
      (Set.Ioo 0 1) := by
  have hc := continuousOn_cliffordCoordinatesL2_of_cliffordContDiffOn hg hB
  have h0 : euclideanSpaceEquiv n (0 : 𝔼) ∈ Ω := hB (mem_ball_self one_pos)
  choose Q hQ hQT using fun k =>
    exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm hn hΩ hg hD h0 k
  obtain ⟨a, ha⟩ : ∃ a : ℕ → CliffordSphereL2 n,
      a = fun k => ((k.factorial : ℝ))⁻¹ • sphereRestrictL2 n (Q k) := ⟨_, rfl⟩
  have haM : ∀ k, a k ∈ sphericalDiracPiece n (.inl k) := fun k => by
    rw [ha]
    exact Submodule.smul_mem _ _ ⟨Q k, hQ k, rfl⟩
  have hnorm : ∀ r, 0 < r → r < 1 → HasSum (fun k => (r ^ k) ^ 2 * ‖a k‖ ^ 2)
      (sphereScalarInner (radialTrace g r) (radialTrace g r)) := fun r hr0 hr1 => by
    have hcr := continuous_sphereCoordinates_radialTrace hc hr0.le hr1
    have hFr : ∀ i, (sphericalDiracPiece n i).starProjection
        (sphereContinuousL2 n ⟨sphereCoordinates (radialTrace g r), hcr⟩) =
          Sum.elim (fun k => r ^ k • a k) 0 i := by
      refine starProjection_sphericalDiracPiece_of_tendsto
        (fun k => Submodule.smul_mem _ _ (haM k)) ?_
      refine (tendsto_sphereRestrictL2_sum_cliffordTaylorTerm hn hΩ hg hD hB hr0.le hr1
        ⟨sphereCoordinates (radialTrace g r), hcr⟩ (fun ω => rfl) hQ hQT).congr fun N => ?_
      simp only [ha, map_sum, map_smul, smul_smul, mul_comm]
    have h := hasSum_norm_sq_of_starProjection_sphericalDiracPiece hFr
    rw [norm_sq_sphereContinuousL2] at h
    simpa only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] using h
  intro r hr s hs hrs
  have hr0 := hr.1.le
  exact hasSum_le (fun k => by gcongr) (hnorm r hr.1 hr.2) (hnorm s hs.1 hs.2)

/-- **The sphere integrals of a monogenic function increase** [BDS82, 24.17, p. 192], `n ≥ 2`:
for `g` `C²` and monogenic on an open `Ω ⊇ B(0, 1)`, `r ↦ ∫_{∂B_r} |g|₀² dS` is monotone on
`[0, 1)`. -/
theorem monotoneOn_sphereIntegralSq (hn : 2 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hg : CliffordContDiffOn 2 g Ω) (hD : Set.EqOn (smoothDirac g) 0 Ω)
    (hB : ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' Ω) :
    MonotoneOn (sphereIntegralSq g) (Set.Ico 0 1) := by
  have hmono := monotoneOn_sphereScalarInner_radialTrace hn hΩ hg hD hB
  intro r hr s hs hrs
  rcases hr.1.eq_or_lt with h | h
  · subst h
    have h0 : sphereIntegralSq g 0 = 0 := by
      rw [sphereIntegralSq, zero_pow (by omega), zero_mul]
    rw [h0]
    exact sphereIntegralSq_nonneg g hs.1
  · rw [sphereIntegralSq_eq, sphereIntegralSq_eq]
    have hle : sphereScalarInner (radialTrace g r) (radialTrace g r) ≤
        sphereScalarInner (radialTrace g s) (radialTrace g s) :=
      hmono ⟨h, hr.2⟩ ⟨h.trans_le hrs, hs.2⟩ hrs
    have h1 := sphereScalarInner_self_nonneg (radialTrace g r)
    exact mul_le_mul (pow_le_pow_left₀ h.le hrs _) (mul_le_mul_of_nonneg_left hle (by positivity))
      (mul_nonneg (by positivity) h1) (pow_nonneg hs.1 _)

/-- **Bounded sphere integrals are the source's finite limit** [BDS82, 24.13, p. 189], `n ≥ 2`:
for `g` `C²` and monogenic on an open `Ω ⊇ B(0, 1)`, `∫_{∂B_r} |g|₀² dS` is bounded on `[0, 1)`
iff it converges as `r → 1⁻`. -/
theorem hasBoundedSphereIntegrals_iff_exists_tendsto (hn : 2 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hg : CliffordContDiffOn 2 g Ω) (hD : Set.EqOn (smoothDirac g) 0 Ω)
    (hB : ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' Ω) :
    HasBoundedSphereIntegrals g ↔ ∃ L, Tendsto (sphereIntegralSq g) (𝓝[<] 1) (𝓝 L) := by
  have hmono := monotoneOn_sphereIntegralSq hn hΩ hg hD hB
  have hc := continuousOn_cliffordCoordinatesL2_of_cliffordContDiffOn hg hB
  constructor
  · rintro ⟨-, C, hC⟩
    refine ⟨_, (hmono.mono Set.Ioo_subset_Ico_self).tendsto_nhdsWithin_Ioo_left
      ⟨1 / 2, by norm_num, by norm_num⟩ ⟨C, ?_⟩⟩
    rintro _ ⟨r, hr, rfl⟩
    exact hC r hr.1.le hr.2
  · rintro ⟨L, hL⟩
    refine ⟨hc, L + 1, fun r hr0 hr1 => ?_⟩
    obtain ⟨t, ht, ht1⟩ := ((hL.eventually (gt_mem_nhds (lt_add_one L))).and
      (Ioo_mem_nhdsLT hr1 : Set.Ioo r 1 ∈ 𝓝[<] (1 : ℝ))).exists
    exact (hmono ⟨hr0, hr1⟩ ⟨hr0.trans ht1.1.le, ht1.2⟩ ht1.1.le).trans ht.le

/-! ## The space `ML₂(∂B; A)` and its traces -/

/-- **`ML₂(∂B; A)`** [BDS82, 24.13, p. 189]: `g` is `C²` and monogenic on an open set containing
`B(0, 1)` and its sphere integrals `∫_{∂B_r} |g|₀² dS` are bounded for `0 ≤ r < 1` (equivalently
converge as `r → 1⁻`, `hasBoundedSphereIntegrals_iff_exists_tendsto`). -/
def MemML2Sphere (g : EuclideanPoint n → EuclideanCliffordAlgebra n) : Prop :=
  ∃ Ω : Set (EuclideanPoint n), IsOpen Ω ∧ CliffordContDiffOn 2 g Ω ∧
    Set.EqOn (smoothDirac g) 0 Ω ∧ ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' Ω ∧
      HasBoundedSphereIntegrals g

theorem MemML2Sphere.continuousOn {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : MemML2Sphere g) : ContinuousOn (cliffordCoordinatesL2 g) (ball 0 1) := by
  obtain ⟨-, -, -, -, -, hb⟩ := hg
  exact hb.1

/-- For `g ∈ ML₂(∂B; A)`, `n ≥ 2`, the norms `‖g_r‖² = ∫_{S^{n−1}} [ḡ(rω) g(rω)]₀ dσ(ω)` are
bounded on `(0, 1)`: by monotonicity they are bounded by their values on `[1/2, 1)`, where
`r^{n−1}` is bounded below. -/
theorem MemML2Sphere.exists_sphereScalarInner_le (hn : 2 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hg : MemML2Sphere g) :
    ∃ C, ∀ r : ℝ, 0 < r → r < 1 → sphereScalarInner (radialTrace g r) (radialTrace g r) ≤ C := by
  obtain ⟨Ω, hΩ, hg2, hD, hB, -, C, hC⟩ := hg
  have hmono := monotoneOn_sphereScalarInner_radialTrace hn hΩ hg2 hD hB
  refine ⟨C / ((1 / 2 : ℝ) ^ (n - 1) * 2 ^ n), fun r hr0 hr1 => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, s = max r (1 / 2) := ⟨_, rfl⟩
  have hs0 : 1 / 2 ≤ s := hs ▸ le_max_right _ _
  have hs1 : s < 1 := hs ▸ max_lt hr1 (by norm_num)
  have hrs : r ≤ s := hs ▸ le_max_left _ _
  have hle : sphereScalarInner (radialTrace g r) (radialTrace g r) ≤
      sphereScalarInner (radialTrace g s) (radialTrace g s) :=
    hmono ⟨hr0, hr1⟩ ⟨by linarith, hs1⟩ hrs
  refine hle.trans ?_
  rw [le_div_iff₀ (by positivity)]
  have h := hC s (by linarith) hs1
  rw [sphereIntegralSq_eq] at h
  have hS := sphereScalarInner_self_nonneg (radialTrace g s)
  have hp : (1 / 2 : ℝ) ^ (n - 1) ≤ s ^ (n - 1) := pow_le_pow_left₀ (by norm_num) hs0 _
  calc sphereScalarInner (radialTrace g s) (radialTrace g s) * ((1 / 2 : ℝ) ^ (n - 1) * 2 ^ n)
      = (1 / 2 : ℝ) ^ (n - 1) *
          (2 ^ n * sphereScalarInner (radialTrace g s) (radialTrace g s)) := by ring
    _ ≤ s ^ (n - 1) * (2 ^ n * sphereScalarInner (radialTrace g s) (radialTrace g s)) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ ≤ C := h

/-- The traces `g_r`, `0 ≤ r < 1`, as continuous coordinate maps on `S^{n−1}`; `0` otherwise. -/
def radialTraceMap (g : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (hg : ContinuousOn (cliffordCoordinatesL2 g) (ball 0 1)) (r : ℝ) :
    C(unitSphere n, EuclideanCliffordCoordinates n) :=
  if h : 0 ≤ r ∧ r < 1 then
    ⟨sphereCoordinates (radialTrace g r), continuous_sphereCoordinates_radialTrace hg h.1 h.2⟩
  else 0

theorem radialTraceMap_of_mem {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : ContinuousOn (cliffordCoordinatesL2 g) (ball 0 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    radialTraceMap g hg r = ⟨sphereCoordinates (radialTrace g r),
      continuous_sphereCoordinates_radialTrace hg hr0.le hr1⟩ := by
  rw [radialTraceMap]
  split_ifs with h
  · rfl
  · exact absurd ⟨hr0.le, hr1⟩ h

theorem radialTraceMap_apply {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : ContinuousOn (cliffordCoordinatesL2 g) (ball 0 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (ω : unitSphere n) : radialTraceMap g hg r ω = cliffordCoordinatesL2 g (r • (ω : 𝔼)) := by
  rw [radialTraceMap_of_mem hg hr0 hr1]
  rfl

/-- **The traces of `g ∈ ML₂(∂B; A)` converge** in `L²(S^{n−1}; Cl_{0,n})` as `r → 1⁻`,
`n ≥ 2` (`exists_tendsto_sphereContinuousL2_iff_bounded`). -/
theorem MemML2Sphere.exists_tendsto (hn : 2 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hg : MemML2Sphere g)
    (hc : ContinuousOn (cliffordCoordinatesL2 g) (ball 0 1)) :
    ∃ f : CliffordSphereL2 n,
      Tendsto (fun r => sphereContinuousL2 n (radialTraceMap g hc r)) (𝓝[<] 1) (𝓝 f) := by
  obtain ⟨C, hC⟩ := hg.exists_sphereScalarInner_le hn
  obtain ⟨Ω, hΩ, hg2, hD, hB, -⟩ := hg
  refine (exists_tendsto_sphereContinuousL2_iff_bounded hn hΩ hg2 hD hB _
    fun r hr0 hr1 ω => radialTraceMap_apply hc hr0 hr1 ω).2
    ⟨Real.sqrt C, fun r hr0 hr1 => Real.le_sqrt_of_sq_le ?_⟩
  rw [radialTraceMap_of_mem hc hr0 hr1, norm_sq_sphereContinuousL2]
  exact hC r hr0 hr1

/-! ## The inner product `(f, g)_R` -/

/-- `∫_{∂B_r} f̄ g dS = r^{n−1} ∫_{S^{n−1}} f̄(rω) g(rω) dσ(ω)` [BDS82, 24.13, p. 189]. -/
def sphereIntegralInner (f g : EuclideanPoint n → EuclideanCliffordAlgebra n) (r : ℝ) :
    EuclideanCliffordAlgebra n :=
  r ^ (n - 1) • sphereInner (radialTrace f r) (radialTrace g r)

/-- **The inner product `(f, g)_R = lim_{r → 1⁻} ∫_{∂B_r} f̄ g dS`** [BDS82, 24.13, p. 189;
24.16, p. 191], the limit taken in the coordinates of `Cl_{0,n}`; it exists for
`f, g ∈ ML₂(∂B; A)` (`tendsto_hardyPairing`). -/
def hardyPairing (f g : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanCliffordAlgebra n :=
  (euclideanCliffordCoordinateEquiv n).symm
    (limUnder (𝓝[<] (1 : ℝ)) fun r =>
      euclideanCliffordCoordinateEquiv n (sphereIntegralInner f g r))

theorem hardyPairing_eq_of_tendsto {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {a : EuclideanCliffordAlgebra n}
    (h : Tendsto (fun r => euclideanCliffordCoordinateEquiv n (sphereIntegralInner f g r))
      (𝓝[<] 1) (𝓝 (euclideanCliffordCoordinateEquiv n a))) :
    hardyPairing f g = a := by
  rw [hardyPairing, h.limUnder_eq, LinearEquiv.symm_apply_apply]

/-- **The pairings on the spheres converge to the pairing of the boundary values** [BDS82, 24.16,
p. 191]: if the traces of `g₁`, `g₂` converge in `L²(S^{n−1}; Cl_{0,n})` to `f₁`, `f₂`, then
`∫_{∂B_r} ḡ₁ g₂ dS → (f₁, f₂)` as `r → 1⁻`, in coordinates. -/
theorem tendsto_sphereIntegralInner_of_tendsto
    {g₁ g₂ : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (F₁ F₂ : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF₁ : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n,
      F₁ r ω = cliffordCoordinatesL2 g₁ (r • (ω : 𝔼)))
    (hF₂ : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n,
      F₂ r ω = cliffordCoordinatesL2 g₂ (r • (ω : 𝔼)))
    {f₁ f₂ : CliffordSphereL2 n}
    (h₁ : Tendsto (fun r => sphereContinuousL2 n (F₁ r)) (𝓝[<] 1) (𝓝 f₁))
    (h₂ : Tendsto (fun r => sphereContinuousL2 n (F₂ r)) (𝓝[<] 1) (𝓝 f₂)) :
    Tendsto (fun r => euclideanCliffordCoordinateEquiv n (sphereIntegralInner g₁ g₂ r))
      (𝓝[<] 1) (𝓝 (euclideanCliffordCoordinateEquiv n (cliffordSphereInnerL2 f₁ f₂))) := by
  have h := tendsto_sphereInner_of_tendsto F₁ F₂ hF₁ hF₂ h₁ h₂
  have hp : Tendsto (fun r : ℝ => r ^ (n - 1)) (𝓝[<] 1) (𝓝 1) := by
    have h' := ((continuous_pow (n - 1)).tendsto (1 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    simpa using h'
  have h' := hp.smul h
  rw [one_smul] at h'
  refine h'.congr fun r => ?_
  rw [sphereIntegralInner, map_smul]
  rfl

/-- The inner product `(g₁, g₂)_R` is the pairing of the boundary values, for any `g₁`, `g₂` with
traces converging in `L²(S^{n−1}; Cl_{0,n})` [BDS82, 24.16, p. 191]. -/
theorem hardyPairing_eq_cliffordSphereInnerL2
    {g₁ g₂ : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (F₁ F₂ : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF₁ : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n,
      F₁ r ω = cliffordCoordinatesL2 g₁ (r • (ω : 𝔼)))
    (hF₂ : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n,
      F₂ r ω = cliffordCoordinatesL2 g₂ (r • (ω : 𝔼)))
    {f₁ f₂ : CliffordSphereL2 n}
    (h₁ : Tendsto (fun r => sphereContinuousL2 n (F₁ r)) (𝓝[<] 1) (𝓝 f₁))
    (h₂ : Tendsto (fun r => sphereContinuousL2 n (F₂ r)) (𝓝[<] 1) (𝓝 f₂)) :
    hardyPairing g₁ g₂ = cliffordSphereInnerL2 f₁ f₂ :=
  hardyPairing_eq_of_tendsto (tendsto_sphereIntegralInner_of_tendsto F₁ F₂ hF₁ hF₂ h₁ h₂)

/-- **`(f, g)_R` is meaningful** [BDS82, 24.16, p. 191], `n ≥ 2`: for `f, g ∈ ML₂(∂B; A)`,
`∫_{∂B_r} f̄ g dS → (f, g)_R` as `r → 1⁻`, in coordinates. -/
theorem tendsto_hardyPairing (hn : 2 ≤ n) {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : MemML2Sphere f) (hg : MemML2Sphere g) :
    Tendsto (fun r => euclideanCliffordCoordinateEquiv n (sphereIntegralInner f g r)) (𝓝[<] 1)
      (𝓝 (euclideanCliffordCoordinateEquiv n (hardyPairing f g))) := by
  obtain ⟨f₁, h₁⟩ := hf.exists_tendsto hn hf.continuousOn
  obtain ⟨f₂, h₂⟩ := hg.exists_tendsto hn hg.continuousOn
  have h := tendsto_sphereIntegralInner_of_tendsto _ _
    (fun r hr0 hr1 ω => radialTraceMap_apply hf.continuousOn hr0 hr1 ω)
    (fun r hr0 hr1 ω => radialTraceMap_apply hg.continuousOn hr0 hr1 ω) h₁ h₂
  rwa [hardyPairing_eq_of_tendsto h]

/-- A real-linear map of `Cl_{0,n}` passes through limits taken in coordinates. -/
theorem tendsto_euclideanCliffordCoordinateEquiv_map
    (L : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n)
    {u : ℝ → EuclideanCliffordAlgebra n} {a : EuclideanCliffordAlgebra n} {l : Filter ℝ}
    (h : Tendsto (fun r => euclideanCliffordCoordinateEquiv n (u r)) l
      (𝓝 (euclideanCliffordCoordinateEquiv n a))) :
    Tendsto (fun r => euclideanCliffordCoordinateEquiv n (L (u r))) l
      (𝓝 (euclideanCliffordCoordinateEquiv n (L a))) := by
  let M : EuclideanCliffordCoordinates n →ₗ[ℝ] EuclideanCliffordCoordinates n :=
    (euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ L ∘ₗ
      (euclideanCliffordCoordinateEquiv n).symm.toLinearMap
  have hM : Continuous M := LinearMap.continuous_of_finiteDimensional _
  have h' := (hM.tendsto _).comp h
  simpa [M, Function.comp_def] using h'

/-- **Additivity** [BDS82, 24.16, p. 191], `n ≥ 2`: `(f, g + h)_R = (f, g)_R + (f, h)_R` for
`f, g, h ∈ ML₂(∂B; A)`. -/
theorem hardyPairing_add_right (hn : 2 ≤ n)
    {f g h : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : MemML2Sphere f)
    (hg : MemML2Sphere g) (hh : MemML2Sphere h) :
    hardyPairing f (fun x => g x + h x) = hardyPairing f g + hardyPairing f h := by
  refine hardyPairing_eq_of_tendsto ?_
  rw [map_add]
  refine ((tendsto_hardyPairing hn hf hg).add (tendsto_hardyPairing hn hf hh)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  have hcf := continuous_sphereCoordinates_radialTrace hf.continuousOn hr.1.le hr.2
  have hcg := continuous_sphereCoordinates_radialTrace hg.continuousOn hr.1.le hr.2
  have hch := continuous_sphereCoordinates_radialTrace hh.continuousOn hr.1.le hr.2
  simp only [sphereIntegralInner]
  rw [← map_add, ← smul_add, ← sphereInner_add_right hcf hcg hch]
  rfl

/-- **Right linearity** [BDS82, 24.16, p. 191], `n ≥ 2`: `(f, gλ)_R = (f, g)_R λ` for
`f, g ∈ ML₂(∂B; A)` and `λ ∈ Cl_{0,n}`. -/
theorem hardyPairing_mul_right (hn : 2 ≤ n) {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : MemML2Sphere f) (hg : MemML2Sphere g) (c : EuclideanCliffordAlgebra n) :
    hardyPairing f (fun x => g x * c) = hardyPairing f g * c := by
  refine hardyPairing_eq_of_tendsto ?_
  have h := tendsto_euclideanCliffordCoordinateEquiv_map (LinearMap.mulRight ℝ c)
    (tendsto_hardyPairing hn hf hg)
  simp only [LinearMap.mulRight_apply] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  have hcf := continuous_sphereCoordinates_radialTrace hf.continuousOn hr.1.le hr.2
  have hcg := continuous_sphereCoordinates_radialTrace hg.continuousOn hr.1.le hr.2
  simp only [sphereIntegralInner, smul_mul_assoc]
  rw [← sphereInner_mul_right hcf hcg c]
  rfl

/-- **Hermitian symmetry** [BDS82, 24.16, p. 191], `n ≥ 2`: `(g, f)_R = (f, g)_R‾` for
`f, g ∈ ML₂(∂B; A)`. -/
theorem hardyPairing_comm (hn : 2 ≤ n) {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : MemML2Sphere f) (hg : MemML2Sphere g) :
    hardyPairing g f = cliffordConj (hardyPairing f g) := by
  refine hardyPairing_eq_of_tendsto ?_
  refine (tendsto_euclideanCliffordCoordinateEquiv_map cliffordConj
    (tendsto_hardyPairing hn hf hg)).congr fun r => ?_
  simp only [sphereIntegralInner, map_smul, cliffordConj_sphereInner]

/-! ## The norm -/

/-- **`τ_{e₀}(f, f)_R = ‖f‖²_R`** [BDS82, 24.16, p. 191], `n ≥ 2`: for `f ∈ ML₂(∂B; A)`,
`∫_{∂B_r} |f|₀² dS → 2ⁿ [(f, f)_R]₀` as `r → 1⁻`. -/
theorem tendsto_sphereIntegralSq_hardyPairing_self (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : MemML2Sphere f) :
    Tendsto (sphereIntegralSq f) (𝓝[<] 1)
      (𝓝 (2 ^ n * cliffordScalarCoord n (hardyPairing f f))) := by
  have h := tendsto_hardyPairing hn hf hf
  have h2 : Tendsto (fun r => 2 ^ n * cliffordScalarCoord n (sphereIntegralInner f f r)) (𝓝[<] 1)
      (𝓝 (2 ^ n * cliffordScalarCoord n (hardyPairing f f))) := by
    have h' := (((scalarCoordL n).continuous.tendsto _).comp h).const_mul ((2 : ℝ) ^ n)
    simpa [scalarCoordL, Function.comp_def] using h'
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  have hc := continuous_sphereCoordinates_radialTrace hf.continuousOn hr.1.le hr.2
  rw [sphereIntegralSq_eq, sphereIntegralInner, map_smul, smul_eq_mul,
    ← sphereScalarInner_eq_cliffordScalarCoord_sphereInner hc hc]
  ring

/-- **Positivity** [BDS82, 24.16, p. 191], `n ≥ 2`: `0 ≤ τ_{e₀}(f, f)_R` for
`f ∈ ML₂(∂B; A)`. -/
theorem cliffordScalarCoord_hardyPairing_self_nonneg (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : MemML2Sphere f) :
    0 ≤ cliffordScalarCoord n (hardyPairing f f) := by
  have h := tendsto_sphereIntegralSq_hardyPairing_self hn hf
  have h0 : 0 ≤ 2 ^ n * cliffordScalarCoord n (hardyPairing f f) := by
    refine ge_of_tendsto h ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    exact sphereIntegralSq_nonneg f hr.1.le
  exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h0

/-- **Definiteness** [BDS82, 24.16, p. 192], `n ≥ 2`: for `f ∈ ML₂(∂B; A)`,
`τ_{e₀}(f, f)_R = 0` iff `f = 0` in `B(0, 1)`. Through the monotonicity: each sphere integral is
at most the limit `0`, so each trace vanishes, and `f(0) = 0` by continuity. -/
theorem cliffordScalarCoord_hardyPairing_self_eq_zero_iff (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : MemML2Sphere f) :
    cliffordScalarCoord n (hardyPairing f f) = 0 ↔
      ∀ x ∈ ball (0 : 𝔼) 1, f (euclideanSpaceEquiv n x) = 0 := by
  have h := tendsto_sphereIntegralSq_hardyPairing_self hn hf
  have hc := hf.continuousOn
  constructor
  · intro h0
    rw [h0, mul_zero] at h
    obtain ⟨Ω, hΩ, hg2, hD, hB, -⟩ := hf
    have hmono := monotoneOn_sphereIntegralSq hn hΩ hg2 hD hB
    -- every trace vanishes
    have htr : ∀ r, 0 < r → r < 1 → radialTrace f r = 0 := fun r hr0 hr1 => by
      have hle : sphereIntegralSq f r ≤ 0 := by
        refine ge_of_tendsto h ?_
        filter_upwards [Ioo_mem_nhdsLT hr1] with s hs
        exact hmono ⟨hr0.le, hr1⟩ ⟨hr0.le.trans hs.1.le, hs.2⟩ hs.1.le
      have heq : sphereIntegralSq f r = 0 := le_antisymm hle (sphereIntegralSq_nonneg f hr0.le)
      rw [sphereIntegralSq_eq] at heq
      have hS : sphereScalarInner (radialTrace f r) (radialTrace f r) = 0 := by
        rcases mul_eq_zero.1 heq with h1 | h1
        · exact absurd h1 (pow_ne_zero _ hr0.ne')
        · rcases mul_eq_zero.1 h1 with h2 | h2
          · exact absurd h2 (by positivity)
          · exact h2
      exact (sphereScalarInner_self_eq_zero_iff
        (continuous_sphereCoordinates_radialTrace hc hr0.le hr1)).1 hS
    have hne : ∀ x ∈ ball (0 : 𝔼) 1, x ≠ 0 → f (euclideanSpaceEquiv n x) = 0 := by
      intro x hx hx0
      have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
      have hω : ‖x‖⁻¹ • x ∈ unitSphere n := by
        rw [mem_unitSphere_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
      have h1 := congrFun (htr ‖x‖ hxn hx1) ⟨‖x‖⁻¹ • x, hω⟩
      simp only [radialTrace, Pi.zero_apply] at h1
      rwa [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul] at h1
    intro x hx
    by_cases hx0 : x = 0
    swap
    · exact hne x hx hx0
    subst hx0
    -- `f(0) = 0` by continuity along `t ↦ t v`
    set v : 𝔼 := EuclideanSpace.single ⟨0, by omega⟩ 1
    have hv : ‖v‖ = 1 := by simp [v]
    have hpath : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
      have h' : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) :=
        (continuous_id.smul continuous_const).tendsto 0
      rw [zero_smul] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    have hcont : ContinuousAt (cliffordCoordinatesL2 f) 0 :=
      hc.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have hlim := hcont.tendsto.comp hpath
    have hz : cliffordCoordinatesL2 f 0 = 0 := by
      refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have htv : ‖t • v‖ = t := by
        rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos ht.1]
      have hmem : t • v ∈ ball (0 : 𝔼) 1 := mem_ball_zero_iff.2 (by rw [htv]; exact ht.2)
      have hne0 : t • v ≠ 0 := fun h0 => by
        rw [h0, norm_zero] at htv
        exact ht.1.ne htv
      simp only [Function.comp_apply, cliffordCoordinatesL2, cliffordCoordinates_apply,
        hne _ hmem hne0, map_zero]
    exact (euclideanCliffordCoordinateEquiv n).injective
      (by rw [map_zero]; simpa [cliffordCoordinatesL2] using hz)
  · intro h0
    have hzero : ∀ r, 0 ≤ r → r < 1 → sphereIntegralSq f r = 0 := fun r hr0 hr1 => by
      have htr : radialTrace f r = 0 := funext fun ω => by
        refine h0 _ (mem_ball_zero_iff.2 ?_)
        rw [norm_smul, mem_unitSphere_iff.1 ω.2, mul_one, Real.norm_eq_abs, abs_of_nonneg hr0]
        exact hr1
      rw [sphereIntegralSq_eq, (sphereScalarInner_self_eq_zero_iff
        (continuous_sphereCoordinates_radialTrace hc hr0 hr1)).2 htr, mul_zero, mul_zero]
    have h0' : Tendsto (sphereIntegralSq f) (𝓝[<] 1) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
        exact (hzero r hr.1.le hr.2).symm)
    have h2 := tendsto_nhds_unique h h0'
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 (by positivity)
    · exact h3

end CliffordAnalysis

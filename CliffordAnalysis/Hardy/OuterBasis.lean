/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Hardy.Runge
import CliffordAnalysis.Hardy.LaurentAnnulus
import CliffordAnalysis.Harmonic.Analyticity

/-!
# Outer spherical monogenics are spanned by derivatives of the Cauchy kernel

[BDS82, 12.1.6, p. 87]: the left outer spherical monogenics of order `k` are right combinations of the partial
derivatives `∂_{i₁} ⋯ ∂_{iₖ} E`.

* `exists_eq_sum_cauchyKernelPartial_of_isOuterSphericalMonogenic` — `Q(x) = ∑ᵢ ∂_{i₁} ⋯ ∂_{iₖ} E(x) cᵢ` off the
  origin, `n ≥ 1`, the `cᵢ` integrals of `Q` against polynomials over the unit sphere: Cauchy's formula outside
  `|y| = R`, the Laurent kernels `E(x − y) = ∑ⱼ qⱼ(y, x)` integrated termwise, and homogeneity in `R`.
* `eq_of_hasSum_pow_smul` — the coefficients of a power series in the radius are determined on `(0, ρ)`.
* `tendsto_cliffordCoordinates_cocompact_of_isOuterSphericalMonogenic` — outer spherical monogenics vanish at infinity.
* `laurentKernel_eq_sum_iteratedFDeriv` — `qₖ(u, y) = ∑ᵢ (∏ⱼ −u_{iⱼ})/k! ∂_{i₁} ⋯ ∂_{iₖ} E(y)`.
* `isOuterSphericalMonogenic_cauchyKernelPartial` — conversely the `∂_{i₁} ⋯ ∂_{iₖ} E c` are outer spherical monogenics
  of order `k` [BDS82, 12.1.5], through `SmoothMonogenicOnNhd.smoothPartial` (derivatives of monogenic functions are
  monogenic) and the homogeneity `iteratedFDeriv_cliffordCoordinatesL2_cauchyKernel_smul`; so
  `outerSphericalMonogenicSubmodule_eq_span_cauchyKernelPartial`: `M⁻(k) = span {∂_{i₁} ⋯ ∂_{iₖ} E c}`.
* `smoothRightMonogenicOnNhd_cauchyKernelPartial_one` — the `∂_{i₁} ⋯ ∂_{iₖ} E` are right monogenic too, by reversion
  (`SmoothRightMonogenicOnNhd.smoothPartialIter`).
* `outerCauchyKernelBasis`, `linearIndependent_outerCauchyKernelFamily` — **the spatial derivatives
  `∂_{i₁} ⋯ ∂_{iₖ} E e_S`, `1 ≤ i₁ ≤ ⋯ ≤ iₖ ≤ n`, are a basis of `M⁻(k)`**, the independence half of 12.1.6: right
  monogenicity trades `∂₀` for spatial derivatives, `∂₀ F = ∑ⱼ ∂ⱼ F eⱼ e₀` (`cauchyKernelPartial_cons_zero`), the
  derivatives commute (`cauchyKernelPartial_comp_perm`, the coordinates of `E` being analytic), so the sorted spatial
  ones span (`span_outerCauchyKernelFamily`), and there are `2^{n+1} C(n + k − 1, k) = dim M⁻(k)` of them.
* `ballFluxMul_eq_zero_of_entire`, `ballFluxMul_zero_eq_zero_of_homogeneous`,
  `ballFluxMul_cauchyKernelPartial_eq_zero` — **the orthogonality relations** [BDS82, 11.2.4, 11.4.5]:
  `∫_{∂B} V dσ V = 0` for entire two-sided monogenics, and `∫_{∂B} W dσ W = 0` for the derivatives of `E`, the flux
  being independent of the radius (Cauchy on annuli) and `R^{−(n+k+t)}` times its value at `R = 1`.

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory Filter Topology Set

namespace CliffordAnalysis

/-- **The coefficients of a power series in the radius**: if `∑ⱼ Rʲ aⱼ = Rᵏ b` for every `R ∈ (0, ρ)`, with
`‖aⱼ‖ ≤ C rʲ`, then `aₖ = b` and the other coefficients vanish. The differences `dⱼ` sum to `0`; if `dᵢ = 0` for
`i < m`, then `‖dₘ‖ ≤ ∑_{j ≥ 1} Rʲ ‖d_{j+m}‖ = O(R)`. -/
theorem eq_of_hasSum_pow_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a : ℕ → V} {b : V} {k : ℕ}
    {ρ C r : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r) (hC : ∀ j, ‖a j‖ ≤ C * r ^ j)
    (h : ∀ R, 0 < R → R < ρ → HasSum (fun j => R ^ j • a j) (R ^ k • b)) :
    ∀ j, a j = if j = k then b else 0 := by
  classical
  set d : ℕ → V := fun j => a j - if j = k then b else 0 with hddef
  have hC0 : 0 ≤ C := by have := (norm_nonneg _).trans (hC 0); simpa using this
  have hd0 : ∀ R, 0 < R → R < ρ → HasSum (fun j => R ^ j • d j) 0 := by
    intro R hR hRρ
    have h1 := h R hR hRρ
    have h2 : HasSum (fun j => R ^ j • (if j = k then b else (0 : V))) (R ^ k • b) := by
      convert hasSum_ite_eq k (R ^ k • b) using 1
      funext j
      split_ifs with hj <;> simp [hj]
    simpa [d, smul_sub] using h1.sub h2
  have hdb : ∀ j, ‖d j‖ ≤ C * r ^ j + ‖b‖ := fun j => by
    refine (norm_sub_le _ _).trans (add_le_add (hC j) ?_)
    split_ifs <;> simp
  suffices hz : ∀ m, d m = 0 by
    intro j
    exact sub_eq_zero.1 (hz j)
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  -- for small `R`, `‖dₘ‖ ≤ R K`
  obtain ⟨R₀, hR₀, hR₀ρ, hR₀1, hR₀r⟩ : ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ < ρ ∧ R₀ ≤ 1 / 2 ∧ R₀ * r ≤ 1 / 2 :=
    ⟨min (ρ / 2) (min (1 / 2) (1 / (2 * (r + 1)))), by positivity,
      (min_le_left _ _).trans_lt (by linarith),
      (min_le_right _ _).trans (min_le_left _ _), by
        have h3 : min (ρ / 2) (min (1 / 2) (1 / (2 * (r + 1)))) ≤ 1 / (2 * (r + 1)) :=
          (min_le_right _ _).trans (min_le_right _ _)
        calc min (ρ / 2) (min (1 / 2) (1 / (2 * (r + 1)))) * r ≤ 1 / (2 * (r + 1)) * r :=
              mul_le_mul_of_nonneg_right h3 hr
          _ ≤ 1 / 2 := by
              rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; nlinarith⟩
  set K := 2 * C * r ^ (m + 1) + 2 * ‖b‖
  have hbound : ∀ R, 0 < R → R ≤ R₀ → ‖d m‖ ≤ R * K := by
    intro R hR hRR₀
    have hRρ : R < ρ := hRR₀.trans_lt hR₀ρ
    have hR1 : R ≤ 1 / 2 := hRR₀.trans hR₀1
    have hRr : R * r ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hRR₀ hr).trans hR₀r
    -- shift by `m`: the lower terms vanish
    have hs : HasSum (fun j => R ^ (j + m) • d (j + m)) 0 := by
      have := (hasSum_nat_add_iff' m).2 (hd0 R hR hRρ)
      rwa [Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.1 hi), smul_zero], sub_zero] at this
    have hs' : HasSum (fun j => R ^ j • d (j + m)) 0 := by
      have := hs.const_smul (R ^ m)⁻¹
      simp only [smul_zero, smul_smul] at this
      convert this using 2 with j
      rw [pow_add, mul_comm (R ^ j), ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hR.ne'), one_mul]
    -- `dₘ = −∑_{j ≥ 1} Rʲ d_{j+m}`
    have htail := (hasSum_nat_add_iff' 1).2 hs'
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_smul, zero_add, zero_sub] at htail
    have hsum1 : Summable fun j : ℕ => R ^ (j + 1) * (C * r ^ (j + 1 + m) + ‖b‖) := by
      have g1 : Summable fun j : ℕ => (R * r) ^ j := summable_geometric_of_lt_one (by positivity) (by linarith)
      have g2 : Summable fun j : ℕ => R ^ j := summable_geometric_of_lt_one hR.le (by linarith)
      refine ((g1.mul_left (R * r * C * r ^ m)).add (g2.mul_left (R * ‖b‖))).congr fun j => ?_
      ring
    have hnorm : ∀ j : ℕ, ‖R ^ (j + 1) • d (j + 1 + m)‖ ≤ R ^ (j + 1) * (C * r ^ (j + 1 + m) + ‖b‖) :=
      fun j => by
        rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos hR]
        exact mul_le_mul_of_nonneg_left (hdb _) (by positivity)
    have hsumn : Summable fun j : ℕ => ‖R ^ (j + 1) • d (j + 1 + m)‖ :=
      .of_nonneg_of_le (fun _ => norm_nonneg _) hnorm hsum1
    have hle : ‖d m‖ ≤ ∑' j : ℕ, R ^ (j + 1) * (C * r ^ (j + 1 + m) + ‖b‖) := by
      calc ‖d m‖ = ‖∑' j : ℕ, R ^ (j + 1) • d (j + 1 + m)‖ := by rw [htail.tsum_eq, norm_neg]
        _ ≤ ∑' j : ℕ, ‖R ^ (j + 1) • d (j + 1 + m)‖ := norm_tsum_le_tsum_norm hsumn
        _ ≤ _ := hsumn.tsum_le_tsum hnorm hsum1
    refine hle.trans ?_
    -- `∑_{j ≥ 1} Rʲ (C r^{j+m} + ‖b‖) ≤ 2C r^{m+1} R + 2‖b‖ R`
    have e1 : HasSum (fun j : ℕ => (R * r) ^ j) (1 - R * r)⁻¹ := hasSum_geometric_of_lt_one (by positivity) (by linarith)
    have e2 : HasSum (fun j : ℕ => R ^ j) (1 - R)⁻¹ := hasSum_geometric_of_lt_one hR.le (by linarith)
    have e : HasSum (fun j : ℕ => R ^ (j + 1) * (C * r ^ (j + 1 + m) + ‖b‖))
        (R * r * C * r ^ m * (1 - R * r)⁻¹ + R * ‖b‖ * (1 - R)⁻¹) :=
      ((e1.mul_left (R * r * C * r ^ m)).add (e2.mul_left (R * ‖b‖))).congr_fun fun j => by ring
    rw [e.tsum_eq]
    have i1 : (1 - R * r)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have i2 : (1 - R)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hpos1 : 0 ≤ R * r * C * r ^ m := by positivity
    have hpos2 : 0 ≤ R * ‖b‖ := by positivity
    calc R * r * C * r ^ m * (1 - R * r)⁻¹ + R * ‖b‖ * (1 - R)⁻¹
        ≤ R * r * C * r ^ m * 2 + R * ‖b‖ * 2 :=
          add_le_add (mul_le_mul_of_nonneg_left i1 hpos1) (mul_le_mul_of_nonneg_left i2 hpos2)
      _ = R * K := by simp only [K]; ring
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  have hK : 0 ≤ K := by positivity
  set R := min R₀ (ε / (K + 1))
  have hR : 0 < R := by positivity
  refine (hbound R hR (min_le_left _ _)).trans ?_
  calc R * K ≤ ε / (K + 1) * K := mul_le_mul_of_nonneg_right (min_le_right _ _) hK
    _ ≤ ε := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **Outer spherical monogenics vanish at infinity**, `n ≥ 1`: `|Q(x)| ≤ M |x|^{−(k+n)}`, `M` the bound of `Q` on
the unit sphere. -/
theorem tendsto_cliffordCoordinates_cocompact_of_isOuterSphericalMonogenic (hn : 1 ≤ n) {k : ℕ}
    {Q : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hQ : IsOuterSphericalMonogenic k Q) :
    Tendsto (cliffordCoordinates Q) (cocompact _) (𝓝 0) := by
  have hne : ∀ u : unitSphere (n + 1), 𝔢 (u : 𝔼) ≠ 0 := fun u h => by
    have := mem_unitSphere_iff.1 u.2
    rw [show (u : 𝔼) = 0 by simpa using congrArg (𝔢).symm h, norm_zero] at this
    exact zero_ne_one this
  have hcont : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates Q (𝔢 u) :=
    continuous_iff_continuousAt.2 fun u =>
      ((cliffordSmoothAt_iff.1 (hQ.1 _ (hne u)).1).continuousAt).comp
        (f := fun u : unitSphere (n + 1) => 𝔢 (u : 𝔼))
        ((𝔢).continuous.comp continuous_subtype_val).continuousAt
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hd : (0 : ℝ) < (k : ℝ) + n := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                                        positivity
  have hb : ∀ y : EuclideanPoint (n + 1), y ≠ 0 →
      ‖cliffordCoordinates Q y‖ ≤ M * euclideanNorm y ^ (-((k : ℝ) + n)) := by
    intro y hy
    obtain ⟨ω, hω⟩ := exists_eq_euclideanNorm_smul y hy
    have hpos : 0 < euclideanNorm y := by
      rcases (euclideanNorm_nonneg y).lt_or_eq with h | h
      · exact h
      · exfalso; rw [← h, zero_smul] at hω; exact hy hω
    conv_lhs => rw [hω]
    rw [cliffordCoordinates_apply, hQ.2 _ hpos, map_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_comm, ← cliffordCoordinates_apply]
    refine mul_le_mul (hM ω (mem_univ _)) (le_of_eq ?_) (by positivity) ((norm_nonneg _).trans (hM ω (mem_univ _)))
    congr 1
    push_cast
    ring
  have hnorm : Tendsto (fun y : EuclideanPoint (n + 1) => euclideanNorm y) (cocompact _) atTop :=
    tendsto_atTop_mono (fun y => norm_le_euclideanNorm y) tendsto_norm_cocompact_atTop
  have hpow : Tendsto (fun y : EuclideanPoint (n + 1) => M * euclideanNorm y ^ (-((k : ℝ) + n)))
      (cocompact _) (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hd).comp hnorm).const_mul M
  refine squeeze_zero_norm' ?_ hpow
  filter_upwards [(isCompact_singleton (x := (0 : EuclideanPoint (n + 1)))).compl_mem_cocompact] with y hy
  exact hb y hy

/-- **The Laurent kernels in partial derivatives of the Cauchy kernel**:
`qₖ(u, y) = ∑ᵢ (∏ⱼ −u_{iⱼ})/k! ∂_{i₁} ⋯ ∂_{iₖ} E(y)`, in coordinates, by multilinearity. -/
theorem laurentKernel_eq_sum_iteratedFDeriv (k : ℕ) (u y : 𝔼) :
    laurentKernel (n + 1) k u y = ∑ i : Fin k → Fin (n + 1), ((k.factorial : ℝ)⁻¹ * ∏ m, -u (i m)) •
      iteratedFDeriv ℝ k (cliffordCoordinatesL2 (cauchyKernel (n + 1))) y
        (fun m => EuclideanSpace.single (i m) 1) := by
  classical
  have hu : -u = ∑ j, (-u j) • EuclideanSpace.single j (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr (-u)]
    simp [EuclideanSpace.basisFun_apply]
  rw [laurentKernel, cliffordCoordinatesL2_cliffordTaylorTerm]
  simp only
  rw [hu, ContinuousMultilinearMap.map_sum]
  simp only [ContinuousMultilinearMap.map_smul_univ, Finset.smul_sum, smul_smul]


/-- The points of the unit sphere are nonzero. -/
theorem euclideanSpaceEquiv_unitSphere_ne_zero (u : unitSphere (n + 1)) : 𝔢 (u : 𝔼) ≠ 0 := fun h => by
  have := mem_unitSphere_iff.1 u.2
  rw [show (u : 𝔼) = 0 by simpa using congrArg (𝔢).symm h, norm_zero] at this
  exact zero_ne_one this

/-- **Outer spherical monogenics are spanned by derivatives of the Cauchy kernel** [BDS82, 12.1.6, p. 87], `n ≥ 1`:
an outer spherical monogenic `Q` of order `k` is `∑ᵢ ∂_{i₁} ⋯ ∂_{iₖ} E(x) cᵢ` off the origin. Cauchy's formula outside
`|y| = R` [BDS82, 9.8] with `E(x − y) = ∑ⱼ qⱼ(y, x)`, `qⱼ(Rω, x) = Rʲ qⱼ(ω, x)` and `Q(Rω) = R^{−(k+n)} Q(ω)` gives
`Rᵏ Q(x) = ∑ⱼ Rʲ aⱼ(x)` for all small `R` (`eq_of_hasSum_pow_smul`), so `Q(x) = aₖ(x) = −σ⁻¹ ∫ qₖ(ω, x) ω Q(ω) dσ`,
and `qₖ(ω, x)` expands into the derivatives with coefficients polynomial in `ω` (`laurentKernel_eq_sum_iteratedFDeriv`).
-/
theorem exists_eq_sum_cauchyKernelPartial_of_isOuterSphericalMonogenic (hn : 1 ≤ n) {k : ℕ}
    {Q : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hQ : IsOuterSphericalMonogenic k Q) :
    ∃ c : (Fin k → Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1),
      ∀ x, x ≠ 0 → Q x = ∑ i, cauchyKernelPartial k i 0 (c i) x := by
  classical
  have hn2 : 2 ≤ n + 1 := by omega
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = (sphereMeasure (n + 1)).real univ := ⟨_, rfl⟩
  -- the data on the sphere
  have hQc : ∀ u : unitSphere (n + 1), ContinuousAt (cliffordCoordinates Q) (𝔢 (u : 𝔼)) := fun u =>
    (cliffordSmoothAt_iff.1 (hQ.1 _ (euclideanSpaceEquiv_unitSphere_ne_zero u)).1).continuousAt
  obtain ⟨h, hhdef⟩ : ∃ h : unitSphere (n + 1) → EuclideanCliffordCoordinates (n + 1),
      h = fun u : unitSphere (n + 1) => 𝕄 (𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 (u : 𝔼))))
        (cliffordCoordinates Q (𝔢 (u : 𝔼))) := ⟨_, rfl⟩
  have hιc : Continuous fun v : 𝔼 => 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 v)) :=
    LinearMap.continuous_of_finiteDimensional
      ((𝔈).toLinearMap ∘ₗ (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))) ∘ₗ (𝔢).toLinearMap)
  have hhc : Continuous h := by
    rw [hhdef]
    exact (𝕄).continuous₂.comp₂ (hιc.comp continuous_subtype_val)
      (continuous_iff_continuousAt.2 fun u => (hQc u).comp
        (f := fun u : unitSphere (n + 1) => 𝔢 (u : 𝔼)) ((𝔢).continuous.comp continuous_subtype_val).continuousAt)
  obtain ⟨Hb, hHb⟩ := isCompact_univ.exists_bound_of_continuousOn hhc.continuousOn
  obtain ⟨s, hsdef⟩ : ∃ s : (Fin k → Fin (n + 1)) → unitSphere (n + 1) → ℝ,
      s = fun (i : Fin k → Fin (n + 1)) (u : unitSphere (n + 1)) => (k.factorial : ℝ)⁻¹ * ∏ m, -(u : 𝔼) (i m) :=
    ⟨_, rfl⟩
  have hsc : ∀ i, Continuous (s i) := fun i => by
    rw [hsdef]
    exact continuous_const.mul (continuous_finsetProd _ fun m _ =>
      ((PiLp.continuous_apply 2 _ (i m)).comp continuous_subtype_val).neg)
  obtain ⟨J, hJdef⟩ : ∃ J : (Fin k → Fin (n + 1)) → EuclideanCliffordCoordinates (n + 1),
      J = fun i => ∫ u, s i u • h u ∂sphereMeasure (n + 1) := ⟨_, rfl⟩
  refine ⟨fun i => (-σ⁻¹) • (𝔈).symm (J i), fun x hx => ?_⟩
  -- the point and the coefficients
  obtain ⟨X, hXdef⟩ : ∃ X : 𝔼, X = (𝔢).symm x := ⟨_, rfl⟩
  have hxX : 𝔢 X = x := by rw [hXdef]; exact ContinuousLinearEquiv.apply_symm_apply _ x
  have hX0 : X ≠ 0 := fun h0 => hx (by rw [← hxX, h0, map_zero])
  have hX : 0 < ‖X‖ := norm_pos_iff.2 hX0
  obtain ⟨a, hadef⟩ : ∃ a : ℕ → EuclideanCliffordCoordinates (n + 1),
      a = fun j => (-σ⁻¹) • ∫ u, 𝕄 (laurentKernel (n + 1) j (u : 𝔼) X) (h u) ∂sphereMeasure (n + 1) :=
    ⟨_, rfl⟩
  -- the Laurent estimate on the unit sphere
  obtain ⟨C0, hC0, hq⟩ := exists_norm_laurentKernel_le_pow_of_le_norm (m := n + 1) hn2
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = 2 * ((n + 1 : ℕ) : ℝ) * Real.exp 1 / ‖X‖ := ⟨_, rfl⟩
  have hr : 0 ≤ r := by rw [hrdef]; positivity
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = ‖𝕄‖ * (C0 * ‖X‖ ^ (1 - ((n + 1 : ℕ) : ℝ))) * |Hb| := ⟨_, rfl⟩
  have hFb : ∀ (j : ℕ) (u : unitSphere (n + 1)), ‖𝕄 (laurentKernel (n + 1) j (u : 𝔼) X) (h u)‖ ≤ B * r ^ j := by
    intro j u
    have h1 := hq j (u : 𝔼) X hX le_rfl
    rw [mem_unitSphere_iff.1 u.2, mul_one, ← hrdef] at h1
    have h2 : ‖h u‖ ≤ |Hb| := (hHb u (mem_univ _)).trans (le_abs_self _)
    calc ‖𝕄 (laurentKernel (n + 1) j (u : 𝔼) X) (h u)‖
        ≤ ‖𝕄‖ * ‖laurentKernel (n + 1) j (u : 𝔼) X‖ * ‖h u‖ := (𝕄).le_opNorm₂ _ _
      _ ≤ ‖𝕄‖ * (C0 * ‖X‖ ^ (1 - ((n + 1 : ℕ) : ℝ)) * r ^ j) * |Hb| := by gcongr
      _ = B * r ^ j := by rw [hBdef]; ring
  have hlc : ∀ j, Continuous fun u : unitSphere (n + 1) => laurentKernel (n + 1) j (u : 𝔼) X := by
    intro j
    simp_rw [laurentKernel_eq_sum_iteratedFDeriv]
    refine continuous_finsetSum _ fun i _ => ?_
    fun_prop
  have hFc : ∀ j, Continuous fun u : unitSphere (n + 1) => 𝕄 (laurentKernel (n + 1) j (u : 𝔼) X) (h u) :=
    fun j => (𝕄).continuous₂.comp₂ (hlc j) hhc
  have ha : ∀ j, ‖a j‖ ≤ (|σ⁻¹| * (B * σ)) * r ^ j := by
    intro j
    rw [hadef, norm_smul, norm_neg, Real.norm_eq_abs]
    have h1 := norm_integral_le_of_norm_le_const (μ := sphereMeasure (n + 1)) (C := B * r ^ j)
      (Eventually.of_forall (hFb j))
    rw [← hσdef] at h1
    calc |σ⁻¹| * ‖∫ u, 𝕄 (laurentKernel (n + 1) j (u : 𝔼) X) (h u) ∂sphereMeasure (n + 1)‖
        ≤ |σ⁻¹| * (B * r ^ j * σ) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = |σ⁻¹| * (B * σ) * r ^ j := by ring
  -- the radius sweep
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min 1 (‖X‖ / (4 * ((n + 1 : ℕ) : ℝ) * Real.exp 1)) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hρX : ρ * r ≤ 1 / 2 := by
    rw [hρdef, hrdef]
    calc min 1 (‖X‖ / (4 * ((n + 1 : ℕ) : ℝ) * Real.exp 1)) * (2 * ((n + 1 : ℕ) : ℝ) * Real.exp 1 / ‖X‖)
        ≤ ‖X‖ / (4 * ((n + 1 : ℕ) : ℝ) * Real.exp 1) * (2 * ((n + 1 : ℕ) : ℝ) * Real.exp 1 / ‖X‖) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1 / 2 := by field_simp; ring
  have hρlt : ρ < ‖X‖ := by
    have h1 : ρ ≤ ‖X‖ / (4 * ((n + 1 : ℕ) : ℝ) * Real.exp 1) := hρdef ▸ min_le_right _ _
    have h2 : (1 : ℝ) < 4 * ((n + 1 : ℕ) : ℝ) * Real.exp 1 := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith [Real.add_one_le_exp (1 : ℝ)]
    calc ρ ≤ ‖X‖ / (4 * ((n + 1 : ℕ) : ℝ) * Real.exp 1) := h1
      _ < ‖X‖ := div_lt_self hX h2
  obtain ⟨hsm, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen isOpen_compl_singleton).1 hQ.1
  have hlim := tendsto_cliffordCoordinates_cocompact_of_isOuterSphericalMonogenic hn hQ
  have hsweep : ∀ R, 0 < R → R < ρ → HasSum (fun j => R ^ j • a j) (R ^ k • cliffordCoordinates Q x) := by
    intro R hR hRρ
    have hRX : R < ‖X‖ := hRρ.trans hρlt
    have hRr : R * r ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hRρ.le hr).trans hρX
    -- Cauchy's formula outside `|y| = R`
    have hcf := cliffordCoordinates_eq_sub_ballFluxMul_of_tendsto (c := 0) (x := x) hR
      (by rw [sub_zero, ← hxX, euclideanNorm_euclideanSpaceEquiv]; exact hRX) isOpen_compl_singleton
      (fun y hy h0 => by
        rw [Set.mem_ofPred_eq, sub_zero, h0] at hy
        have : euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 := by simp [euclideanNorm, euclideanNormSq]
        linarith)
      (hsm.cliffordContDiffOn 1) hD (A := 0) (by rw [map_zero]; exact hlim)
    rw [map_zero, zero_sub] at hcf
    -- the expansion on the sphere
    have hQR : ∀ y, Q (R • y) = (R ^ (k + n))⁻¹ • Q y := fun y => by
      rw [hQ.2 R hR, show -((k : ℝ) + ((n + 1 : ℕ) : ℝ) - 1) = -((k + n : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg hR.le, Real.rpow_natCast]
    have hpt : ∀ u : unitSphere (n + 1),
        HasSum (fun j => R ^ j • ((-σ⁻¹) • 𝕄 (laurentKernel (n + 1) j (u : 𝔼) X) (h u)))
          (R ^ k • -(R ^ n • cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - x) *
            CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 (u : 𝔼)) * Q y) (0 + R • 𝔢 (u : 𝔼)))) := by
      intro u
      have hu1 : ‖(u : 𝔼)‖ = 1 := mem_unitSphere_iff.1 u.2
      have hlk := (hasSum_laurentKernel hn2 (u := R • (u : 𝔼)) (y := X)
        (by rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg hR.le]; exact hRX)).mapL ((𝕄).flip (h u))
      have hlk' := hlk.const_smul (-σ⁻¹)
      convert hlk' using 1
      · funext j
        simp only [ContinuousLinearMap.flip_apply, laurentKernel_smul hn2 hX0, map_smul, smul_comm (R ^ j)]
      · rw [zero_add, cliffordCoordinates_apply, hQR, fundamentalSolution, ← hσdef,
          show R • 𝔢 (u : 𝔼) - x = -(x - R • 𝔢 (u : 𝔼)) by abel, cauchyKernel_neg]
        have hk : 𝔈 (cauchyKernel (n + 1) (x - R • 𝔢 (u : 𝔼))) =
            cliffordCoordinatesL2 (cauchyKernel (n + 1)) (X - R • (u : 𝔼)) := by
          simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, map_sub, map_smul, hxX]
        have hhu : h u = 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 (u : 𝔼)) * Q (𝔢 (u : 𝔼))) := by
          simp only [hhdef]
          rw [cliffordCoordinates_apply, cliffordMulCoord_apply]
        simp only [ContinuousLinearMap.flip_apply, ← hk, hhu, cliffordMulCoord_apply, smul_neg, neg_smul,
          neg_neg, mul_smul_comm, smul_mul_assoc, mul_assoc, map_smul, smul_smul]
        congr 1
        rw [pow_add]
        field_simp
    -- integrate termwise
    have hint := hasSum_integral_of_dominated_convergence (μ := sphereMeasure (n + 1))
      (F := fun j u => R ^ j • ((-σ⁻¹) • 𝕄 (laurentKernel (n + 1) j (u : 𝔼) X) (h u)))
      (fun j _ => |σ⁻¹| * B * (1 / 2) ^ j)
      (fun j => (((hFc j).const_smul (-σ⁻¹)).const_smul (R ^ j)).aestronglyMeasurable)
      (fun j => Eventually.of_forall fun u => by
        rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hR]
        calc R ^ j * (|σ⁻¹| * ‖𝕄 (laurentKernel (n + 1) j (u : 𝔼) X) (h u)‖)
            ≤ R ^ j * (|σ⁻¹| * (B * r ^ j)) := by gcongr; exact hFb j u
          _ = |σ⁻¹| * B * (R * r) ^ j := by ring
          _ ≤ |σ⁻¹| * B * (1 / 2) ^ j := by
              have hB : 0 ≤ B := (norm_nonneg _).trans ((hFb 0 u).trans_eq (by simp))
              gcongr)
      (Eventually.of_forall fun _ => (summable_geometric_two).mul_left _)
      (integrable_const _)
      (Eventually.of_forall hpt)
    convert hint using 1
    · funext j
      rw [integral_smul, integral_smul, hadef]
    · rw [integral_smul, integral_neg, hcf]
      rfl
  -- the coefficient of `Rᵏ`
  have hak : a k = cliffordCoordinates Q x := by simpa using eq_of_hasSum_pow_smul hρ hr ha hsweep k
  -- `aₖ` in the derivatives of `E`
  have hsh : ∀ i, Integrable (fun u => s i u • h u) (sphereMeasure (n + 1)) := fun i =>
    integrable_sphereMeasure_of_continuous ((hsc i).smul hhc)
  have hexp : ∀ u : unitSphere (n + 1), 𝕄 (laurentKernel (n + 1) k (u : 𝔼) X) (h u) =
      ∑ i, 𝕄 (iteratedFDeriv ℝ k (cliffordCoordinatesL2 (cauchyKernel (n + 1))) X
        (fun m => EuclideanSpace.single (i m) 1)) (s i u • h u) := fun u => by
    rw [laurentKernel_eq_sum_iteratedFDeriv, ← ContinuousLinearMap.flip_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ContinuousLinearMap.flip_apply, map_smul, hsdef]
  have hI : ∫ u, 𝕄 (laurentKernel (n + 1) k (u : 𝔼) X) (h u) ∂sphereMeasure (n + 1) =
      ∑ i, 𝕄 (iteratedFDeriv ℝ k (cliffordCoordinatesL2 (cauchyKernel (n + 1))) X
        (fun m => EuclideanSpace.single (i m) 1)) (J i) := by
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ => (𝕄 _).integrable_comp (hsh i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(𝕄 _).integral_comp_comm (hsh i), hJdef]
  apply (𝔈).injective
  rw [← cliffordCoordinates_apply, ← hak, hadef]
  simp only
  rw [hI, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx0 : x ≠ 𝔢 0 := by rw [map_zero]; exact hx
  simp only [cauchyKernelPartial, hx0, ↓reduceIte, sub_zero, ← hXdef]
  rw [mul_smul_comm, map_smul, ← cliffordMulCoord_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-! ### The derivatives of the Cauchy kernel are outer spherical monogenics -/

/-- **Coordinate derivatives of monogenic functions are monogenic** on an open set: `D ∂ᵢ f = ∂ᵢ D f = 0`, through a
globally smooth function agreeing with `f` near each point (`CliffordSmoothOn.exists_cliffordSmooth_eventuallyEq`). -/
theorem SmoothMonogenicOnNhd.smoothPartial {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hf : SmoothMonogenicOnNhd f Ω) (hΩ : IsOpen Ω) (i : Fin m) :
    SmoothMonogenicOnNhd (CliffordAnalysis.smoothPartial i f) Ω := by
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 hf
  refine (smoothMonogenicOnNhd_iff_of_isOpen hΩ).2 ⟨hs.smoothPartial hΩ i, fun x hx => ?_⟩
  obtain ⟨g, hg, hfg⟩ := hs.exists_cliffordSmooth_eventuallyEq hΩ hx
  have hpart : CliffordAnalysis.smoothPartial i f =ᶠ[𝓝 x] CliffordAnalysis.smoothPartial i g := by
    filter_upwards [hfg.eventuallyEq_nhds] with y hy using smoothPartial_congr_of_eventuallyEq i hy
  have hDg : smoothDirac g =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hfg.eventuallyEq_nhds, hΩ.mem_nhds hx] with y hy hyΩ
    rw [← smoothDirac_congr_of_eventuallyEq hy]
    exact hD hyΩ
  rw [smoothDirac_congr_of_eventuallyEq hpart]
  have h1 : smoothDirac (CliffordAnalysis.smoothPartial i g) = CliffordAnalysis.smoothPartial i (smoothDirac g) := by
    rw [smoothPartial_smoothDirac i hg]
    funext y
    simp only [smoothDirac]
    exact Finset.sum_congr rfl fun j _ => by rw [smoothPartial_comm j i hg]
  rw [h1, smoothPartial_congr_of_eventuallyEq i hDg]
  simp [CliffordAnalysis.smoothPartial]
  rfl


/-- Iterated coordinate derivatives `∂_{i₀} ∂_{i₁} ⋯ ∂_{i_{k−1}} f`. -/
def smoothPartialIter {m : ℕ} : {k : ℕ} → (Fin k → Fin m) → (EuclideanPoint m → EuclideanCliffordAlgebra m) →
    EuclideanPoint m → EuclideanCliffordAlgebra m
  | 0, _, f => f
  | _ + 1, i, f => CliffordAnalysis.smoothPartial (i 0) (smoothPartialIter (Fin.tail i) f)

theorem CliffordSmoothOn.smoothPartialIter {m k : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω) :
    ∀ i : Fin k → Fin m, CliffordSmoothOn (CliffordAnalysis.smoothPartialIter i f) Ω := by
  induction k with
  | zero => intro i; exact hf
  | succ k ih => intro i; exact (ih (Fin.tail i)).smoothPartial hΩ (i 0)

theorem SmoothMonogenicOnNhd.smoothPartialIter {m k : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hf : SmoothMonogenicOnNhd f Ω) (hΩ : IsOpen Ω) :
    ∀ i : Fin k → Fin m, SmoothMonogenicOnNhd (CliffordAnalysis.smoothPartialIter i f) Ω := by
  induction k with
  | zero => intro i; exact hf
  | succ k ih => intro i; exact (ih (Fin.tail i)).smoothPartial hΩ (i 0)

/-- **Iterated coordinate derivatives are the iterated derivative on the basis vectors**, on an open set where `f` is
smooth. -/
theorem cliffordCoordinates_smoothPartialIter {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω) :
    ∀ {k : ℕ} (i : Fin k → Fin m) {y : EuclideanPoint m}, y ∈ Ω →
      cliffordCoordinates (smoothPartialIter i f) y =
        iteratedFDeriv ℝ k (cliffordCoordinates f) y (fun j => Pi.single (i j) 1) := by
  intro k
  induction k with
  | zero => intro i y _; simp [smoothPartialIter]
  | succ k ih =>
    intro i y hy
    have hG := hf.smoothPartialIter hΩ (Fin.tail i)
    have hGd : DifferentiableAt ℝ (cliffordCoordinates (smoothPartialIter (Fin.tail i) f)) y :=
      ((cliffordSmoothOn_iff.1 hG).contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
    have hev : cliffordCoordinates (smoothPartialIter (Fin.tail i) f) =ᶠ[𝓝 y]
        fun y' => iteratedFDeriv ℝ k (cliffordCoordinates f) y' (fun j => Pi.single (Fin.tail i j) 1) := by
      filter_upwards [hΩ.mem_nhds hy] with y' hy' using ih (Fin.tail i) hy'
    have hfd : DifferentiableAt ℝ (iteratedFDeriv ℝ k (cliffordCoordinates f)) y :=
      ((cliffordSmoothOn_iff.1 hf).contDiffAt (hΩ.mem_nhds hy)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top k)
    show cliffordCoordinates (CliffordAnalysis.smoothPartial (i 0) _) y = _
    rw [cliffordCoordinates_smoothPartial_apply _ _ _ hGd, hev.fderiv_eq,
      fderiv_continuousMultilinear_apply_const_apply hfd, iteratedFDeriv_succ_apply_left]
    rfl

/-- The iterated derivative of `f ∘ g`, `g` linear, at a point mapped into an open set on which `f` is smooth. -/
theorem iteratedFDeriv_comp_continuousLinearMap_of_isOpen {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (g : G →L[ℝ] E)
    {f : E → F} {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f s) {x : G} (hx : g x ∈ s) (k : ℕ) :
    iteratedFDeriv ℝ k (f ∘ g) x = (iteratedFDeriv ℝ k f (g x)).compContinuousLinearMap fun _ => g := by
  have hs' : IsOpen (g ⁻¹' s) := hs.preimage g.continuous
  rw [← iteratedFDerivWithin_of_isOpen k hs' hx, ← iteratedFDerivWithin_of_isOpen k hs hx]
  exact g.iteratedFDerivWithin_comp_right hf hs.uniqueDiffOn hs'.uniqueDiffOn hx
    (by exact_mod_cast (ENat.natCast_lt_top k).le)


/-- The Cauchy kernel is smooth off the origin, in coordinates on `ℝ^{n+1}` and on `𝔼`. -/
theorem cliffordSmoothOn_cauchyKernel_compl : CliffordSmoothOn (cauchyKernel (n + 1)) {0}ᶜ :=
  ((smoothMonogenicOnNhd_iff_of_isOpen isOpen_compl_singleton).1 smoothMonogenicOnNhd_cauchyKernel).1

theorem contDiffOn_cliffordCoordinatesL2_cauchyKernel :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cliffordCoordinatesL2 (cauchyKernel (n + 1))) {0}ᶜ := by
  have h := (cliffordSmoothOn_iff.1 (cliffordSmoothOn_cauchyKernel_compl (n := n))).comp
    ((𝔢 : 𝔼 ≃L[ℝ] EuclideanPoint (n + 1)) : 𝔼 →L[ℝ] EuclideanPoint (n + 1)).contDiff.contDiffOn
    (s := ({0}ᶜ : Set 𝔼)) fun v hv => by simpa using hv
  exact h

/-- **`cauchyKernelPartial` is an iterated coordinate derivative of the Cauchy kernel** off the origin. -/
theorem cauchyKernelPartial_eq_smoothPartialIter {k : ℕ} (i : Fin k → Fin (n + 1))
    (c : EuclideanCliffordAlgebra (n + 1)) {y : EuclideanPoint (n + 1)} (hy : y ≠ 0) :
    cauchyKernelPartial k i 0 c y = smoothPartialIter i (cauchyKernel (n + 1)) y * c := by
  have hy0 : y ≠ 𝔢 0 := by rw [map_zero]; exact hy
  simp only [cauchyKernelPartial, hy0, ↓reduceIte, sub_zero]
  congr 1
  apply (𝔈).injective
  rw [LinearEquiv.apply_symm_apply, ← cliffordCoordinates_apply,
    cliffordCoordinates_smoothPartialIter cliffordSmoothOn_cauchyKernel_compl isOpen_compl_singleton i hy,
    show cliffordCoordinatesL2 (cauchyKernel (n + 1)) = cliffordCoordinates (cauchyKernel (n + 1)) ∘
      ((𝔢 : 𝔼 ≃L[ℝ] EuclideanPoint (n + 1)) : 𝔼 →L[ℝ] EuclideanPoint (n + 1)) from rfl,
    iteratedFDeriv_comp_continuousLinearMap_of_isOpen _ isOpen_compl_singleton
      (cliffordSmoothOn_iff.1 cliffordSmoothOn_cauchyKernel_compl) (by simpa using hy)]
  simp [euclideanSpaceEquiv_single]

/-- **Homogeneity of the derivatives of the Cauchy kernel**: `∂_{i₁} ⋯ ∂_{iₖ} E(tY) = t^{−(k+n)} ∂_{i₁} ⋯ ∂_{iₖ} E(Y)`,
`t > 0`, `Y ≠ 0`, from `E(tY) = t^{−n} E(Y)` and the chain rule for `Y ↦ tY`. -/
theorem iteratedFDeriv_cliffordCoordinatesL2_cauchyKernel_smul {k : ℕ} {t : ℝ} (ht : 0 < t) {Y : 𝔼} (hY : Y ≠ 0)
    (v : Fin k → 𝔼) :
    iteratedFDeriv ℝ k (cliffordCoordinatesL2 (cauchyKernel (n + 1))) (t • Y) v =
      t ^ (-((k : ℝ) + ((n + 1 : ℕ) : ℝ) - 1)) •
        iteratedFDeriv ℝ k (cliffordCoordinatesL2 (cauchyKernel (n + 1))) Y v := by
  set f := cliffordCoordinatesL2 (cauchyKernel (n + 1))
  have hfeq : f ∘ (t • ContinuousLinearMap.id ℝ 𝔼) = t ^ (1 - ((n + 1 : ℕ) : ℝ)) • f := by
    funext w
    show f (t • w) = t ^ (1 - ((n + 1 : ℕ) : ℝ)) • f w
    simp only [f, cliffordCoordinatesL2, map_smul, cliffordCoordinates_apply]
    rw [cauchyKernel_smul ht, map_smul]
  have hf := contDiffOn_cliffordCoordinatesL2_cauchyKernel (n := n)
  have h1 := iteratedFDeriv_comp_continuousLinearMap_of_isOpen (t • ContinuousLinearMap.id ℝ 𝔼)
    isOpen_compl_singleton hf (x := Y) (by simpa [ht.ne'] using hY) k
  have h2 : iteratedFDeriv ℝ k (t ^ (1 - ((n + 1 : ℕ) : ℝ)) • f) Y =
      t ^ (1 - ((n + 1 : ℕ) : ℝ)) • iteratedFDeriv ℝ k f Y :=
    iteratedFDeriv_const_smul_apply ((hf.contDiffAt (isOpen_compl_singleton.mem_nhds hY)).of_le
      (by exact_mod_cast (ENat.natCast_lt_top k).le))
  rw [hfeq, h2] at h1
  have h3 := congrArg (fun L => L v) h1
  change t ^ (1 - ((n + 1 : ℕ) : ℝ)) • iteratedFDeriv ℝ k f Y v =
    iteratedFDeriv ℝ k f (t • Y) (fun j => t • v j) at h3
  rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h3
  have htk : (t ^ k : ℝ) ≠ 0 := pow_ne_zero _ ht.ne'
  rw [show t ^ (-((k : ℝ) + ((n + 1 : ℕ) : ℝ) - 1)) = (t ^ k)⁻¹ * t ^ (1 - ((n + 1 : ℕ) : ℝ)) by
      rw [← Real.rpow_natCast, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]; congr 1; ring,
    mul_smul, h3, smul_smul, inv_mul_cancel₀ htk, one_smul]

/-- **The derivatives of the Cauchy kernel are outer spherical monogenics** [BDS82, 12.1.5, p. 87], `n ≥ 1`:
`∂_{i₁} ⋯ ∂_{iₖ} E c` is monogenic off the origin (`SmoothMonogenicOnNhd.smoothPartialIter`) and homogeneous of degree
`−(k + n)` (`iteratedFDeriv_cliffordCoordinatesL2_cauchyKernel_smul`). -/
theorem isOuterSphericalMonogenic_cauchyKernelPartial (hn : 1 ≤ n) {k : ℕ} (i : Fin k → Fin (n + 1))
    (c : EuclideanCliffordAlgebra (n + 1)) : IsOuterSphericalMonogenic k (cauchyKernelPartial k i 0 c) := by
  refine ⟨?_, fun t ht y => ?_⟩
  · have hmono := smoothMonogenicOnNhd_cauchyKernel.smoothPartialIter (m := n + 1) isOpen_compl_singleton i
    obtain ⟨h1, h2⟩ := cliffordContDiffOn_sub_mul_of_smoothMonogenicOnNhd hmono 0 c
    simp only [sub_zero] at h1 h2
    refine (smoothMonogenicOnNhd_congr isOpen_compl_singleton fun y hy => ?_).1
      (smoothMonogenicOnNhd_of_cliffordContDiffOn_one (by omega) isOpen_compl_singleton h1 h2)
    exact (cauchyKernelPartial_eq_smoothPartialIter i c hy).symm
  · by_cases hy : y = 0
    · have h0 : ∀ z : EuclideanPoint (n + 1), z = 0 → cauchyKernelPartial k i 0 c z = 0 := fun z hz => by
        simp [cauchyKernelPartial, hz]
      rw [hy, smul_zero, h0 0 rfl, smul_zero]
    · have hty : t • y ≠ 0 := smul_ne_zero ht.ne' hy
      have hY : (𝔢).symm y ≠ 0 := by simpa using hy
      simp only [cauchyKernelPartial, show t • y ≠ 𝔢 0 by rw [map_zero]; exact hty,
        show y ≠ 𝔢 0 by rw [map_zero]; exact hy, ↓reduceIte, sub_zero, map_smul,
        iteratedFDeriv_cliffordCoordinatesL2_cauchyKernel_smul ht hY, smul_mul_assoc]

/-- **The outer spherical monogenics of order `k` are the span of the derivatives of the Cauchy kernel**
[BDS82, 12.1.5–12.1.6, p. 87], `n ≥ 1`: `M⁻(k) = span {∂_{i₁} ⋯ ∂_{iₖ} E c}`. -/
theorem outerSphericalMonogenicSubmodule_eq_span_cauchyKernelPartial (hn : 1 ≤ n) (k : ℕ) :
    outerSphericalMonogenicSubmodule (n + 1) k = Submodule.span ℝ
      (Set.range fun p : (Fin k → Fin (n + 1)) × EuclideanCliffordAlgebra (n + 1) =>
        cauchyKernelPartial k p.1 0 p.2) := by
  refine le_antisymm (fun Q hQ => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨c, hc⟩ := exists_eq_sum_cauchyKernelPartial_of_isOuterSphericalMonogenic hn hQ
    have hQeq : Q = ∑ i, cauchyKernelPartial k i 0 (c i) := by
      funext x
      rw [Finset.sum_apply]
      by_cases hx : x = 0
      · rw [hx, IsOuterSphericalMonogenic.apply_zero (by omega) hQ]
        exact (Finset.sum_eq_zero fun i _ => by simp [cauchyKernelPartial]).symm
      · exact hc x hx
    rw [hQeq]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨(i, c i), rfl⟩
  · rintro _ ⟨⟨i, c⟩, rfl⟩
    exact isOuterSphericalMonogenic_cauchyKernelPartial hn i c


/-! ### Right monogenicity -/

/-- **Reversion commutes with coordinate derivatives** on an open set where `f` is smooth. -/
theorem smoothReverse_smoothPartial_eqOn {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω) (j : Fin m) :
    EqOn (smoothReverse (CliffordAnalysis.smoothPartial j f))
      (CliffordAnalysis.smoothPartial j (smoothReverse f)) Ω := by
  intro x hx
  have hd : DifferentiableAt ℝ (cliffordCoordinates f) x :=
    ((cliffordSmoothOn_iff.1 hf).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ (cliffordCoordinates (smoothReverse f)) x := by
    rw [cliffordCoordinates_smoothReverse]; exact (reverseCoordEquiv m).differentiableAt.comp x hd
  apply (euclideanCliffordCoordinateEquiv m).injective
  rw [← cliffordCoordinates_apply, ← cliffordCoordinates_apply, cliffordCoordinates_smoothReverse,
    Function.comp_apply, cliffordCoordinates_smoothPartial_apply j f x hd,
    cliffordCoordinates_smoothPartial_apply j _ x hd', cliffordCoordinates_smoothReverse,
    ((reverseCoordEquiv m).hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
  rfl

theorem smoothReverse_smoothPartialIter_eqOn {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω) :
    ∀ {k : ℕ} (i : Fin k → Fin m), EqOn (smoothReverse (smoothPartialIter i f))
      (smoothPartialIter i (smoothReverse f)) Ω := by
  intro k
  induction k with
  | zero => intro i x _; rfl
  | succ k ih =>
    intro i x hx
    show smoothReverse (CliffordAnalysis.smoothPartial (i 0) _) x = CliffordAnalysis.smoothPartial (i 0) _ x
    rw [smoothReverse_smoothPartial_eqOn (hf.smoothPartialIter hΩ (Fin.tail i)) hΩ (i 0) hx]
    exact smoothPartial_eqOn_of_eqOn hΩ (ih (Fin.tail i)) (i 0) hx

/-- **Coordinate derivatives of right monogenic functions are right monogenic** on an open set, by reversion. -/
theorem SmoothRightMonogenicOnNhd.smoothPartialIter {m k : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hf : SmoothRightMonogenicOnNhd f Ω) (hΩ : IsOpen Ω) (i : Fin k → Fin m) :
    SmoothRightMonogenicOnNhd (CliffordAnalysis.smoothPartialIter i f) Ω := by
  rw [smoothRightMonogenicOnNhd_iff_smoothMonogenicOnNhd_smoothReverse] at hf ⊢
  have hs : CliffordSmoothOn f Ω := by
    have h := ((smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 hf).1
    rw [cliffordSmoothOn_iff, cliffordCoordinates_smoothReverse] at h
    rw [cliffordSmoothOn_iff, show cliffordCoordinates f = (reverseCoordEquiv m).symm ∘
      ((reverseCoordEquiv m) ∘ cliffordCoordinates f) by funext y; simp]
    exact (reverseCoordEquiv m).symm.contDiff.comp_contDiffOn h
  exact (smoothMonogenicOnNhd_congr hΩ (smoothReverse_smoothPartialIter_eqOn hs hΩ i)).2
    (hf.smoothPartialIter hΩ i)

/-- **The derivatives of the Cauchy kernel are right monogenic as well** [BDS82, 12.1.5, p. 87]: the
`∂_{i₁} ⋯ ∂_{iₖ} E` are left and right outer spherical monogenics, `E` being two-sided monogenic off the origin. -/
theorem smoothRightMonogenicOnNhd_cauchyKernelPartial_one {k : ℕ} (i : Fin k → Fin (n + 1)) :
    SmoothRightMonogenicOnNhd (cauchyKernelPartial k i 0 1) {0}ᶜ := by
  have h := smoothRightMonogenicOnNhd_cauchyKernel.smoothPartialIter (m := n + 1) isOpen_compl_singleton i
  rw [smoothRightMonogenicOnNhd_iff_smoothMonogenicOnNhd_smoothReverse] at h ⊢
  refine (smoothMonogenicOnNhd_congr isOpen_compl_singleton fun y hy => ?_).1 h
  simp only [smoothReverse, cauchyKernelPartial_eq_smoothPartialIter i 1 hy, mul_one]


/-! ### The independence half of [BDS82, 12.1.6] -/

/-- **The derivatives of the Cauchy kernel depend on the multiset of directions only**: the
coordinates of `E` are real-analytic off the origin, so their iterated derivatives are symmetric
(`ContDiffAt.iteratedFDeriv_comp_perm`). -/
theorem cauchyKernelPartial_comp_perm (hn : 1 ≤ n) {k : ℕ} (i : Fin k → Fin (n + 1))
    (σ : Equiv.Perm (Fin k)) (c : EuclideanCliffordAlgebra (n + 1)) :
    cauchyKernelPartial k (i ∘ σ) 0 c = cauchyKernelPartial k i 0 c := by
  funext z
  simp only [cauchyKernelPartial]
  split_ifs with hz
  · rfl
  · obtain ⟨hs, hd⟩ := (smoothMonogenicOnNhd_iff_of_isOpen isOpen_compl_singleton).1
      (smoothMonogenicOnNhd_cauchyKernel (n := n + 1))
    have hω : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (cliffordCoordinatesL2 (cauchyKernel (n + 1)))
        ((𝔢).symm z - 0) := (analyticOnNhd_cliffordCoordinatesL2_of_smoothDirac (by omega)
      isOpen_compl_singleton (hs.cliffordContDiffOn 2) hd ((𝔢).symm z - 0) (by
        simpa [map_zero] using hz)).contDiffAt
    congr 2
    exact hω.iteratedFDeriv_comp_perm (fun m => EuclideanSpace.single (i m) 1) σ

/-- **Trading `∂₀` for the spatial derivatives**: `E` being right monogenic,
`∂₀ F = ∑ⱼ ∂ⱼ F eⱼ e₀` for every derivative `F` of `E`, so
`∂₀ ∂_I E c = ∑ⱼ ∂ⱼ ∂_I E (eⱼ e₀ c)`, `j` running over the other coordinates. -/
theorem cauchyKernelPartial_cons_zero {k : ℕ} (i : Fin k → Fin (n + 1))
    (c : EuclideanCliffordAlgebra (n + 1)) :
    cauchyKernelPartial (k + 1) (Fin.cons 0 i) 0 c = ∑ j : Fin n,
      cauchyKernelPartial (k + 1) (Fin.cons j.succ i) 0
        (euclideanCliffordGenerator j.succ * euclideanCliffordGenerator 0 * c) := by
  funext y
  rw [Finset.sum_apply]
  by_cases hy : y = 0
  · subst hy
    simp [cauchyKernelPartial]
  rw [cauchyKernelPartial_eq_smoothPartialIter _ _ hy]
  simp_rw [cauchyKernelPartial_eq_smoothPartialIter _ _ hy]
  simp only [smoothPartialIter, Fin.cons_zero, Fin.tail_cons]
  have hR := (smoothRightMonogenicOnNhd_cauchyKernel (n := n + 1)).smoothPartialIter
    isOpen_compl_singleton i y hy
  have h0 : smoothRightDirac (smoothPartialIter i (cauchyKernel (n + 1))) y = 0 := hR.2
  rw [smoothRightDirac, Fin.sum_univ_succ] at h0
  have hg : ∀ m : Fin (n + 1), CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
      (standardBasisVector m) = euclideanCliffordGenerator m := fun _ => rfl
  simp only [hg] at h0
  have h00 := congrArg (· * euclideanCliffordGenerator (0 : Fin (n + 1))) h0
  simp only [add_mul, zero_mul, mul_assoc, euclideanCliffordGenerator_sq, mul_neg, mul_one,
    Finset.sum_mul] at h00
  rw [neg_add_eq_zero.mp h00, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

/-- The derivatives of `E` in the spatial directions `1, …, n` only, with right Clifford
coefficients. -/
def spatialCauchyKernelSpan (n k : ℕ) :
    Submodule ℝ (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :=
  Submodule.span ℝ (Set.range fun p : (Fin k → Fin n) × EuclideanCliffordAlgebra (n + 1) =>
    cauchyKernelPartial k (Fin.succ ∘ p.1) 0 p.2)

/-- **Every derivative of `E` is a combination of spatial ones**: by induction on the number of
`0`-directions, each moved to the front (`cauchyKernelPartial_comp_perm`) and traded for spatial
ones (`cauchyKernelPartial_cons_zero`). -/
theorem cauchyKernelPartial_mem_spatialCauchyKernelSpan (hn : 1 ≤ n) {k : ℕ}
    (i : Fin k → Fin (n + 1)) (c : EuclideanCliffordAlgebra (n + 1)) :
    cauchyKernelPartial k i 0 c ∈ spatialCauchyKernelSpan n k := by
  classical
  obtain ⟨z, hz⟩ : ∃ z, (∑ m, if i m = 0 then 1 else 0) = z := ⟨_, rfl⟩
  induction z generalizing i c with
  | zero =>
      have hi : ∀ m, i m ≠ 0 := fun m h0 => by
        have := Finset.single_le_sum (f := fun m => if i m = 0 then 1 else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
        simp only [h0, ite_true] at this
        omega
      refine Submodule.subset_span ⟨(fun m => (i m).pred (hi m), c), ?_⟩
      simp only
      congr 1
      funext m
      simp
  | succ z ih =>
      obtain ⟨m₀, hm₀⟩ : ∃ m₀, i m₀ = 0 := by
        by_contra h
        push Not at h
        simp [h] at hz
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := m₀.2; omega⟩
      set σ := Equiv.swap (0 : Fin (k' + 1)) m₀
      have hperm : cauchyKernelPartial (k' + 1) i 0 c =
          cauchyKernelPartial (k' + 1) (i ∘ σ) 0 c := (cauchyKernelPartial_comp_perm hn i σ c).symm
      have hcons : i ∘ σ = Fin.cons 0 (Fin.tail (i ∘ σ)) := by
        rw [← Fin.cons_self_tail (i ∘ σ)]
        simp [σ, hm₀]
      rw [hperm, hcons, cauchyKernelPartial_cons_zero]
      refine Submodule.sum_mem _ fun j _ => ih _ _ ?_
      have hcount : (∑ m, if (i ∘ σ) m = 0 then 1 else 0) = z + 1 := by
        rw [← hz]
        exact Equiv.sum_comp σ (fun m => if i m = 0 then 1 else 0)
      rw [hcons, Fin.sum_univ_succ] at hcount
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ite_true] at hcount ⊢
      simp only [Fin.succ_ne_zero, ite_false]
      omega

/-- The sorted tuple of a multiset of `k` spatial directions. -/
def symSortedTuple {k : ℕ} (s : Sym (Fin n) k) : Fin k → Fin n :=
  fun m => ((s : Multiset (Fin n)).sort (· ≤ ·))[(m : ℕ)]'(by simp)

/-- Sorting the multiset of a tuple is sorting the tuple (`Tuple.sort`). -/
theorem symSortedTuple_ofFn {k : ℕ} (p : Fin k → Fin n) :
    symSortedTuple (Sym.mk (↑(List.ofFn p)) (by simp)) = p ∘ Tuple.sort p := by
  have hsort : (↑(List.ofFn p) : Multiset (Fin n)).sort (· ≤ ·) = List.ofFn (p ∘ Tuple.sort p) := by
    refine List.Perm.eq_of_sortedLE
      (List.sortedLE_iff_pairwise.2 (Multiset.pairwise_sort _ _))
      (List.sortedLE_ofFn_iff.2 (Tuple.monotone_sort p)) ?_
    refine Multiset.coe_eq_coe.1 ?_
    rw [Multiset.sort_eq]
    exact Multiset.coe_eq_coe.2 ((Tuple.sort p).ofFn_comp_perm p).symm
  funext m
  simp only [symSortedTuple, Sym.coe_mk]
  rw [List.getElem_of_eq hsort]
  simp

/-- The derivative in the spatial directions `p` is the one in the sorted directions. -/
theorem cauchyKernelPartial_succ_comp_eq_symSortedTuple (hn : 1 ≤ n) {k : ℕ} (p : Fin k → Fin n)
    (c : EuclideanCliffordAlgebra (n + 1)) :
    cauchyKernelPartial k (Fin.succ ∘ p) 0 c = cauchyKernelPartial k
      (Fin.succ ∘ symSortedTuple (Sym.mk (↑(List.ofFn p)) (by simp))) 0 c := by
  rw [symSortedTuple_ofFn]
  exact (cauchyKernelPartial_comp_perm hn (Fin.succ ∘ p) (Tuple.sort p) c).symm

/-- `∂_I E c` is real-linear in `c`: `∂_I E c = ∑_S c_S ∂_I E e_S`. -/
theorem cauchyKernelPartial_eq_sum_monomial {k : ℕ} (i : Fin k → Fin (n + 1))
    (c : EuclideanCliffordAlgebra (n + 1)) :
    cauchyKernelPartial k i 0 c = ∑ S, (euclideanCliffordBasis (n + 1)).repr c S •
      cauchyKernelPartial k i 0 (euclideanCliffordMonomial (n + 1) S) := by
  funext z
  simp only [Finset.sum_apply, Pi.smul_apply, cauchyKernelPartial]
  split_ifs
  · simp
  · conv_lhs => rw [← (euclideanCliffordBasis (n + 1)).sum_repr c]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [mul_smul_comm, euclideanCliffordBasis_eq_monomial]

/-- The derivatives `∂_{i₁} ⋯ ∂_{iₖ} E e_S`, `i₁ ≤ ⋯ ≤ iₖ` spatial, `S ⊆ {0, …, n}`. -/
def outerCauchyKernelFamily (n k : ℕ) :
    Sym (Fin n) k × Finset (Fin (n + 1)) →
      EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
  fun q => cauchyKernelPartial k (Fin.succ ∘ symSortedTuple q.1) 0
    (euclideanCliffordMonomial (n + 1) q.2)

/-- **The spatial derivatives of `E` span `M⁻(k)`** [BDS82, 12.1.6, p. 87]. -/
theorem span_outerCauchyKernelFamily (hn : 1 ≤ n) (k : ℕ) :
    Submodule.span ℝ (Set.range (outerCauchyKernelFamily n k)) =
      outerSphericalMonogenicSubmodule (n + 1) k := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨q, rfl⟩
    exact isOuterSphericalMonogenic_cauchyKernelPartial hn _ _
  · rw [outerSphericalMonogenicSubmodule_eq_span_cauchyKernelPartial hn k, Submodule.span_le]
    rintro _ ⟨⟨i, c⟩, rfl⟩
    refine (Submodule.span_le.2 ?_) (cauchyKernelPartial_mem_spatialCauchyKernelSpan hn i c)
    rintro _ ⟨⟨p, c'⟩, rfl⟩
    show cauchyKernelPartial k (Fin.succ ∘ p) 0 c' ∈ _
    rw [cauchyKernelPartial_eq_sum_monomial]
    refine Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨(Sym.mk (↑(List.ofFn p)) (by simp), S), ?_⟩)
    exact (cauchyKernelPartial_succ_comp_eq_symSortedTuple hn p _).symm

/-- The family, as vectors of `M⁻(k)`. -/
def outerCauchyKernelFamily' (hn : 1 ≤ n) (k : ℕ) :
    Sym (Fin n) k × Finset (Fin (n + 1)) → outerSphericalMonogenicSubmodule (n + 1) k :=
  fun q => ⟨outerCauchyKernelFamily n k q, by
    rw [← span_outerCauchyKernelFamily hn k]; exact Submodule.subset_span ⟨q, rfl⟩⟩

theorem top_le_span_outerCauchyKernelFamily' (hn : 1 ≤ n) (k : ℕ) :
    ⊤ ≤ Submodule.span ℝ (Set.range (outerCauchyKernelFamily' hn k)) := by
  rintro ⟨x, hx⟩ -
  rw [← span_outerCauchyKernelFamily hn k] at hx
  have : Set.range (outerCauchyKernelFamily n k) =
      (outerSphericalMonogenicSubmodule (n + 1) k).subtype ''
        Set.range (outerCauchyKernelFamily' hn k) := by
    rw [← Set.range_comp]; rfl
  rw [this, ← Submodule.map_span] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  simpa using hy

theorem card_outerCauchyKernelFamily_index (hn : 1 ≤ n) (k : ℕ) :
    Fintype.card (Sym (Fin n) k × Finset (Fin (n + 1))) =
      Module.finrank ℝ (outerSphericalMonogenicSubmodule (n + 1) k) := by
  rw [finrank_outerSphericalMonogenic (by omega) k, Fintype.card_prod, Sym.card_sym_eq_choose,
    Fintype.card_finset, Fintype.card_fin, Fintype.card_fin, mul_comm,
    show n + 1 + k - 2 = n + k - 1 by omega]

/-- **The spatial derivatives of `E` are a basis of `M⁻(k)`** [BDS82, 12.1.6, p. 87], `n + 1 ≥ 2`:
the `∂_{i₁} ⋯ ∂_{iₖ} E e_S`, `1 ≤ i₁ ≤ ⋯ ≤ iₖ ≤ n`, `S ⊆ {0, …, n}`; equivalently the
`∂_{i₁} ⋯ ∂_{iₖ} E` are a basis of `M⁻(k)` as a right `Cl_{0,n+1}`-module.  They span, and there
are `2^{n+1} C(n + k − 1, k) = dim M⁻(k)` of them. -/
noncomputable def outerCauchyKernelBasis (hn : 1 ≤ n) (k : ℕ) :
    Module.Basis (Sym (Fin n) k × Finset (Fin (n + 1))) ℝ
      (outerSphericalMonogenicSubmodule (n + 1) k) :=
  basisOfTopLeSpanOfCardEqFinrank (outerCauchyKernelFamily' hn k)
    (top_le_span_outerCauchyKernelFamily' hn k) (card_outerCauchyKernelFamily_index hn k)

/-- **The independence half of [BDS82, 12.1.6]**: the spatial derivatives of `E` are linearly
independent. -/
theorem linearIndependent_outerCauchyKernelFamily (hn : 1 ≤ n) (k : ℕ) :
    LinearIndependent ℝ (outerCauchyKernelFamily n k) := by
  have h := linearIndependent_of_top_le_span_of_card_eq_finrank
    (top_le_span_outerCauchyKernelFamily' hn k) (card_outerCauchyKernelFamily_index hn k)
  convert h.map' (outerSphericalMonogenicSubmodule (n + 1) k).subtype
    (Submodule.ker_subtype _) using 1
  funext q
  rfl

/-! ### The orthogonality relations [BDS82, 11.2.4, 11.4.5] -/

/-- **[BDS82, 11.2.4, p. 69]**: for `g` right and `f` left monogenic on all of `ℝ^{n+1}` — the inner
spherical monogenics `V` among them — `∫_{|y − c| = R} g dσ f = 0` on every sphere: Cauchy's
theorem (9.2). -/
theorem ballFluxMul_eq_zero_of_entire
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : CliffordContDiffOn 1 g univ) (hf : CliffordContDiffOn 1 f univ)
    (hDg : ∀ x, smoothRightDirac g x = 0) (hDf : ∀ x, smoothDirac f x = 0)
    (c : EuclideanPoint (n + 1)) {R : ℝ} (hR : 0 < R) : ballFluxMul c R g f = 0 :=
  ballFluxMul_eq_zero hR isOpen_univ (subset_univ _) hg hf (fun x _ => hDg x) fun x _ => hDf x

/-- The flux of homogeneous functions over the sphere of radius `R` about `0` is a power of `R`
times the flux over the unit sphere. -/
theorem ballFluxMul_zero_eq_smul_of_homogeneous
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {a b : ℝ}
    (hg : ∀ s : ℝ, 0 < s → ∀ y, g (s • y) = s ^ a • g y)
    (hf : ∀ s : ℝ, 0 < s → ∀ y, f (s • y) = s ^ b • f y) {R : ℝ} (hR : 0 < R) :
    ballFluxMul 0 R g f = (R ^ n * R ^ a * R ^ b) • ballFluxMul 0 1 g f := by
  simp only [ballFluxMul, zero_add, one_smul, one_pow]
  rw [← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [cliffordCoordinates_apply, hg R hR, hf R hR, smul_mul_assoc, mul_smul_comm, map_smul,
    smul_smul]
  ring_nf

/-- **[BDS82, 11.4.5, p. 81], general form**: for `g` right and `f` left monogenic on
`ℝ^{n+1} ∖ {0}`, `n ≥ 1`, homogeneous of the orders `−(k + n)` and `−(t + n)` of outer spherical
monogenics, `∫_{|y| = R} g dσ f = 0`: by Cauchy's theorem on annuli the flux does not depend on `R`, while by
homogeneity it is `R^{−(n+k+t)}` times its value at `R = 1`. -/
theorem ballFluxMul_zero_eq_zero_of_homogeneous (hn : 1 ≤ n)
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hgc : CliffordContDiffOn 1 g {0}ᶜ) (hfc : CliffordContDiffOn 1 f {0}ᶜ)
    (hDg : EqOn (smoothRightDirac g) 0 {0}ᶜ) (hDf : EqOn (smoothDirac f) 0 {0}ᶜ) {k t : ℕ}
    (hg : ∀ s : ℝ, 0 < s → ∀ y, g (s • y) = s ^ (-((k : ℝ) + (n + 1 : ℕ) - 1)) • g y)
    (hf : ∀ s : ℝ, 0 < s → ∀ y, f (s • y) = s ^ (-((t : ℝ) + (n + 1 : ℕ) - 1)) • f y)
    {R : ℝ} (hR : 0 < R) : ballFluxMul 0 R g f = 0 := by
  have hsub : ∀ R₁ R₂ : ℝ, 0 < R₁ →
      euclideanClosedAnnulus (0 : EuclideanPoint (n + 1)) R₁ R₂ ⊆ {0}ᶜ :=
    fun R₁ R₂ h1 x hx h0 => by
      have := hx.1
      rw [Set.mem_singleton_iff.mp h0, sub_zero,
        show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by
          simp [euclideanNorm, euclideanNormSq]]
        at this
      linarith
  have h21 : ballFluxMul 0 2 g f = ballFluxMul 0 1 g f :=
    ballFluxMul_eq_ballFluxMul_of_annulus one_pos one_lt_two isOpen_compl_singleton
      (hsub 1 2 one_pos) hgc hfc hDg hDf
  have hc : (2 : ℝ) ^ n * (2 : ℝ) ^ (-((k : ℝ) + (n + 1 : ℕ) - 1)) *
      (2 : ℝ) ^ (-((t : ℝ) + (n + 1 : ℕ) - 1)) < 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    refine Real.rpow_lt_one_of_one_lt_of_neg one_lt_two ?_
    push_cast
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have h1 : ballFluxMul 0 1 g f = 0 := by
    rw [ballFluxMul_zero_eq_smul_of_homogeneous hg hf two_pos] at h21
    have h' : ((2 : ℝ) ^ n * (2 : ℝ) ^ (-((k : ℝ) + (n + 1 : ℕ) - 1)) *
        (2 : ℝ) ^ (-((t : ℝ) + (n + 1 : ℕ) - 1)) - 1) • ballFluxMul 0 1 g f = 0 := by
      rw [sub_smul, h21, one_smul, sub_self]
    exact (smul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hc.ne)
  rw [ballFluxMul_zero_eq_smul_of_homogeneous hg hf hR, h1, smul_zero]

/-- **[BDS82, 11.4.5, p. 81]**: the derivatives of the Cauchy kernel are orthogonal under the flux,
`∫_{|y| = R} ∂_I E dσ ∂_J E = 0`, `n ≥ 1`. -/
theorem ballFluxMul_cauchyKernelPartial_eq_zero (hn : 1 ≤ n) {k t : ℕ} (i : Fin k → Fin (n + 1))
    (j : Fin t → Fin (n + 1)) {R : ℝ} (hR : 0 < R) :
    ballFluxMul 0 R (cauchyKernelPartial k i 0 1) (cauchyKernelPartial t j 0 1) = 0 := by
  have hW := isOuterSphericalMonogenic_cauchyKernelPartial hn i 1
  have hV := isOuterSphericalMonogenic_cauchyKernelPartial hn j 1
  obtain ⟨hVs, hVd⟩ := (smoothMonogenicOnNhd_iff_of_isOpen isOpen_compl_singleton).1 hV.1
  have hR' := smoothRightMonogenicOnNhd_cauchyKernelPartial_one (n := n) i
  have hWs : CliffordSmoothOn (cauchyKernelPartial k i 0 1) {0}ᶜ :=
    (cliffordSmoothOn_iff_forall_cliffordSmoothAt isOpen_compl_singleton).2 fun x hx => (hR' x hx).1
  exact ballFluxMul_zero_eq_zero_of_homogeneous hn (hWs.cliffordContDiffOn 1)
    (hVs.cliffordContDiffOn 1) (fun x hx => (hR' x hx).2) hVd hW.2 hV.2 hR

end CliffordAnalysis

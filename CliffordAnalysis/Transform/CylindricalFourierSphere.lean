/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CylindricalFourierSpectrum
public import ClassicalAnalysis.Calculus.SphericalCoordinatesThree

/-!
# The cylindrical Fourier transform of distributions on the unit sphere

[BDeSS10b, §5, pp. 10–12].  For `F(x) = δ(r − 1) f(ω)`, a distribution concentrated on the unit
sphere, `𝓕_cyl[F](ξ) = (2π)^{−m/2} ∫_{S^{m−1}} exp(ω ∧ ξ) f(ω) dS(ω)` (`cylFourierSphere`):

* `tendsto_cylFourier_shell` — `δ(r − 1)` read as the limit of the shells
  `ε⁻¹ 1_{1 < r < 1+ε} r^{1−m}`: their cylindrical Fourier transforms tend to `cylFourierSphere f`;
* `cylFourierSphere_monogenic` — the Funk–Hecke argument on spherical monogenics: for
  `f = P|_{S^{m−1}}`, `P` a spherical monogenic of degree `k`, `𝓕_cyl[F](ρη) = c_k(ρ) P(η)` with
  `c_k(ρ) = (2π)^{−m/2}(λ_k(cos(ρ√(1 − t²))) − ρ λ_k(t sinc(ρ√(1 − t²)))
  + ρ λ_{k+1}(sinc(ρ√(1 − t²))))`, for every real `ρ` (`cylKernelR_unit_smul_mul`: `cos` and
  `sinc` are even);
* `cylFourierSphere_octant` — the example of pp. 11–12: for the characteristic function of the
  geodesic triangle `{ω ∈ S² : ω₁, ω₂, ω₃ ≥ 0}` and `ξ = a e₁ + b e₂ + e₃`,
  `𝓕_cyl[F](ξ) = (2π)^{−3/2} ∫₀^{π/2} ∫₀^{π/2} exp(ω(θ, φ) ∧ ξ) sin θ dθ dφ`,
  `ω(θ, φ) = sin θ cos φ e₁ + sin θ sin φ e₂ + cos θ e₃`, through the spherical coordinates on
  `S²` (`integral_unitSphere_three`, from `ClassicalAnalysis/Calculus/SphericalCoordinatesThree.lean`).

The shells are computed in polar coordinates (`integral_cylKernelR_sphereShell`): their transforms
are `(2π)^{−m/2}` times the averages over `[1, 1 + ε]` of the spherical means `cylSphereMean`,
continuous in the radius, and the averages tend to the mean at `r = 1` by the fundamental theorem
of calculus.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- **The cylindrical Fourier transform of `δ(r − 1) f(ω)`**:
`(2π)^{−m/2} ∫_{S^{m−1}} exp(ω ∧ ξ) f(ω) dS(ω)`. -/
def cylFourierSphere (f : unitSphere m → CliffordCoordVec m) (ξ : E) : CliffordCoordVec m :=
  fourierBesselConst m • ∫ ω, cliffordMulC (cylKernelR (ω : E) ξ) (f ω) ∂sphereMeasure m

/-- The shell `ε⁻¹ 1_{1 < |x| < 1+ε} |x|^{1−m} f(x/|x|)`, an `L¹` approximation of
`δ(r − 1) f(ω)`. -/
def cylSphereShell (ε : ℝ) (f : unitSphere m → CliffordCoordVec m) (x : E) : CliffordCoordVec m :=
  if h : 1 < ‖x‖ ∧ ‖x‖ < 1 + ε then
    (ε⁻¹ * ‖x‖ ^ (1 - (m : ℝ))) • f ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (by linarith [h.1])]⟩
  else 0

/-- `p ↦ e^{x(p) ∧ ξ} v(p)` is continuous for continuous `x` and `v`. -/
theorem continuous_cliffordMulC_cylKernelR {X : Type*} [TopologicalSpace X] {x : X → E}
    {v : X → CliffordCoordVec m} (hx : Continuous x) (hv : Continuous v) (ξ : E) :
    Continuous fun p => cliffordMulC (cylKernelR (x p) ξ) (v p) := by
  have h : (fun p => cliffordMulC (cylKernelR (x p) ξ) (v p)) =
      fun p => cliffordCoordMulL m (cylKernel m (x p, ξ)) (v p) := by
    funext p; rw [cliffordCoordMulL_apply, cliffordCoordMul_cylKernel]
  rw [h]
  exact (cliffordCoordMulL m).continuous₂.comp₂ ((continuous_cylKernel_left ξ).comp hx) hv

/-- The spherical mean `r ↦ ∫_{S^{m−1}} e^{rω ∧ ξ} f(ω) dσ(ω)` of the transform. -/
def cylSphereMean (f : unitSphere m → CliffordCoordVec m) (ξ : E) (r : ℝ) : CliffordCoordVec m :=
  ∫ ω, cliffordMulC (cylKernelR (r • (ω : E)) ξ) (f ω) ∂sphereMeasure m

/-- The spherical mean is continuous in `r` for continuous `f`. -/
theorem continuous_cylSphereMean {f : unitSphere m → CliffordCoordVec m} (hf : Continuous f)
    (ξ : E) : Continuous (cylSphereMean f ξ) := by
  have h := continuous_parametric_integral_of_continuous (μ := sphereMeasure m)
    (f := fun (r : ℝ) (ω : unitSphere m) => cliffordMulC (cylKernelR (r • (ω : E)) ξ) (f ω))
    (continuous_cliffordMulC_cylKernelR
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
      (hf.comp continuous_snd) ξ) isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h

/-- **The shells in polar form**: for `ε > 0`, `m ≥ 1`,
`∫ e^{x ∧ ξ} F_ε(x) dx = ε⁻¹ ∫₁^{1+ε} ∫_{S^{m−1}} e^{rω ∧ ξ} f(ω) dσ(ω) dr`. -/
theorem integral_cylKernelR_sphereShell (hm : 1 ≤ m) {f : unitSphere m → CliffordCoordVec m}
    (hf : Continuous f) (ξ : E) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, cliffordMulC (cylKernelR x ξ) (cylSphereShell ε f x) =
      ε⁻¹ • ∫ r in (1 : ℝ)..1 + ε, cylSphereMean f ξ r := by
  set T : Set (Ioi (0 : ℝ)) := Subtype.val ⁻¹' Ioo 1 (1 + ε) with hT
  have hTm : MeasurableSet T := measurable_subtype_coe measurableSet_Ioo
  set H0 : unitSphere m × Ioi (0 : ℝ) → CliffordCoordVec m := fun q =>
    (ε⁻¹ * q.2.1 ^ (1 - (m : ℝ))) • cliffordMulC (cylKernelR (q.2.1 • (q.1 : E)) ξ) (q.1 |> f)
    with hH0
  have hpt : ∀ q : unitSphere m × Ioi (0 : ℝ),
      cliffordMulC (cylKernelR (q.2.1 • (q.1 : E)) ξ) (cylSphereShell ε f (q.2.1 • (q.1 : E))) =
        (univ ×ˢ T).indicator H0 q := by
    rintro ⟨ω, r, hr⟩
    have hr0 : (0 : ℝ) < r := hr
    have hn : ‖r • (ω : E)‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, mem_unitSphere_iff.1 ω.2, mul_one]
    by_cases h : 1 < r ∧ r < 1 + ε
    · have hq : ((ω, ⟨r, hr⟩) : unitSphere m × Ioi (0 : ℝ)) ∈ univ ×ˢ T := ⟨mem_univ _, h⟩
      rw [indicator_of_mem hq, cylSphereShell, dite_eq_left (by rw [hn]; exact h)]
      have hω : (⟨‖r • (ω : E)‖⁻¹ • r • (ω : E), by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (by rw [hn]; linarith [h.1])]⟩ : unitSphere m) = ω := by
        apply Subtype.ext
        simp only [hn, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
      rw [hω, hn, ContinuousLinearMap.map_smul_of_tower]
    · have hq : ((ω, ⟨r, hr⟩) : unitSphere m × Ioi (0 : ℝ)) ∉ univ ×ˢ T :=
        fun hq => h hq.2
      rw [indicator_of_notMem hq, cylSphereShell, dite_eq_right (by rw [hn]; exact h), map_zero]
  have hH0c : Continuous H0 := by
    refine ((continuous_const.mul ((continuous_subtype_val.comp continuous_snd).rpow_const
      fun q => Or.inl q.2.2.ne')).smul ?_)
    exact continuous_cliffordMulC_cylKernelR
      ((continuous_subtype_val.comp continuous_snd).smul (continuous_subtype_val.comp
        continuous_fst)) (hf.comp continuous_fst) ξ
  obtain ⟨C, hC⟩ := (isCompact_range hf).isBounded.exists_norm_le
  have hint : Integrable ((univ ×ˢ T).indicator H0)
      ((sphereMeasure m).prod (Measure.volumeIoiPow (m - 1))) := by
    have hfin : ((sphereMeasure m).prod (Measure.volumeIoiPow (m - 1))) (univ ×ˢ T) ≠ ⊤ := by
      rw [Measure.prod_prod]
      refine ENNReal.mul_ne_top (measure_ne_top _ _) (ne_top_of_le_ne_top ?_
        (measure_mono (s := T) (t := Iio ⟨2 + ε, by simp; linarith⟩) fun r hr => ?_))
      · rw [Measure.volumeIoiPow_apply_Iio]; exact ENNReal.ofReal_ne_top
      · exact show r.1 < 2 + ε by linarith [hr.2]
    refine Integrable.mono' ((integrable_indicator_iff (MeasurableSet.univ.prod hTm)).2
      (integrableOn_const (C := ε⁻¹ * C) hfin))
      (hH0c.aestronglyMeasurable.indicator (MeasurableSet.univ.prod hTm))
      (Eventually.of_forall fun q => ?_)
    by_cases hq : q ∈ univ ×ˢ T
    · rw [indicator_of_mem hq, indicator_of_mem hq, hH0]
      dsimp only
      rw [norm_smul, norm_cliffordMulC_cylKernelR, Real.norm_eq_abs,
        abs_of_nonneg (by have : (0 : ℝ) < q.2.1 := q.2.2; positivity)]
      have h1 : q.2.1 ^ (1 - (m : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hq.2.1.le (by
          have : (1 : ℝ) ≤ m := by exact_mod_cast hm
          linarith)
      have h2 : 0 ≤ q.2.1 ^ (1 - (m : ℝ)) := by
        have : (0 : ℝ) < q.2.1 := q.2.2; positivity
      have h3 := hC (f q.1) (mem_range_self _)
      have h4 : 0 ≤ ε⁻¹ := by positivity
      calc ε⁻¹ * q.2.1 ^ (1 - (m : ℝ)) * ‖f q.1‖ ≤ ε⁻¹ * 1 * C := by gcongr
        _ = ε⁻¹ * C := by ring
    · rw [indicator_of_notMem hq, indicator_of_notMem hq, norm_zero]
  rw [integral_euclideanSpace_eq_integral_unitSphere_prod (by omega)]
  simp only [hpt]
  rw [integral_prod_symm _ hint]
  have hin : ∀ r : Ioi (0 : ℝ), ∫ ω, (univ ×ˢ T).indicator H0 (ω, r) ∂sphereMeasure m =
      (Ioo 1 (1 + ε)).indicator (fun s => (ε⁻¹ * s ^ (1 - (m : ℝ))) • cylSphereMean f ξ s) r.1 := by
    intro r
    by_cases hr : r ∈ T
    · rw [indicator_of_mem (show r.1 ∈ Ioo 1 (1 + ε) from hr), cylSphereMean, ← integral_smul]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only
      rw [indicator_of_mem (show (ω, r) ∈ univ ×ˢ T from ⟨mem_univ _, hr⟩)]
    · rw [indicator_of_notMem (show r.1 ∉ Ioo 1 (1 + ε) from hr)]
      refine (integral_congr_ae (Eventually.of_forall fun ω => ?_)).trans (integral_zero _ _)
      rw [indicator_of_notMem (show (ω, r) ∉ univ ×ˢ T from fun h => hr h.2)]
  simp only [hin]
  rw [integral_volumeIoiPow (m - 1)
    fun r => (Ioo 1 (1 + ε)).indicator (fun s => (ε⁻¹ * s ^ (1 - (m : ℝ))) •
      cylSphereMean f ξ s) r]
  have hcongr : ∀ r ∈ Ioi (0 : ℝ), r ^ (m - 1) • (Ioo 1 (1 + ε)).indicator
      (fun s => (ε⁻¹ * s ^ (1 - (m : ℝ))) • cylSphereMean f ξ s) r =
      (Ioo 1 (1 + ε)).indicator (fun s => ε⁻¹ • cylSphereMean f ξ s) r := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    by_cases h : r ∈ Ioo 1 (1 + ε)
    · rw [indicator_of_mem h, indicator_of_mem h, smul_smul]
      congr 1
      rw [← Real.rpow_natCast, Nat.cast_sub hm, mul_left_comm, ← Real.rpow_add hr0]
      simp
    · rw [indicator_of_notMem h, indicator_of_notMem h, smul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.2 (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one)), integral_smul,
    intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]

/-- **[BDeSS10b, §5, p. 11]**: `𝓕_cyl[δ(r − 1) f(ω)](ξ) = (2π)^{−m/2} ∫ exp(ω ∧ ξ) f(ω) dS(ω)`, as
the limit of the transforms of the shells, for continuous `f`. -/
theorem tendsto_cylFourier_shell (hm : 1 ≤ m) {f : unitSphere m → CliffordCoordVec m}
    (hf : Continuous f) (ξ : E) :
    Tendsto (fun ε : ℝ => cylFourier m (cylSphereShell ε f) ξ) (𝓝[>] 0)
      (𝓝 (cylFourierSphere f ξ)) := by
  have hG := continuous_cylSphereMean hf ξ
  have hD := (hG.integral_hasStrictDerivAt 1 1).hasDerivAt.tendsto_slope_zero_right
  simp only [intervalIntegral.integral_same, sub_zero] at hD
  have hlim : cylFourierSphere f ξ = fourierBesselConst m • cylSphereMean f ξ 1 := by
    simp only [cylFourierSphere, cylSphereMean, one_smul]
  rw [hlim]
  refine (hD.const_smul (fourierBesselConst m)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [cylFourier_eq, integral_cylKernelR_sphereShell hm hf ξ hε]

/-- `|ω ∧ ρη| = |ρ √(1 − ⟨ω, η⟩²)|` for unit vectors `ω`, `η` and every real `ρ`. -/
theorem wedgeNorm_unit_smul_unit {x η : E} (hx : ‖x‖ = 1) (hη : ‖η‖ = 1) (ρ : ℝ) :
    wedgeNorm x (ρ • η) = |ρ * √(1 - ⟪x, η⟫ ^ 2)| := by
  have ht : ⟪x, η⟫ ^ 2 ≤ 1 := by
    have h := abs_real_inner_le_norm x η
    rw [hx, hη, one_mul] at h
    nlinarith [abs_nonneg ⟪x, η⟫, sq_abs ⟪x, η⟫]
  rw [wedgeNorm, wedgeNormSq_smul_right, ← Real.sqrt_sq_eq_abs, mul_pow,
    Real.sq_sqrt (by linarith)]
  congr 2
  simp [wedgeNormSq, hx, hη]

/-- **The kernel on the sphere against a Clifford number**, `|ω| = 1`, `ξ = ρη`, `|η| = 1`,
`t = ⟨ω, η⟩`, any real `ρ`: `e^{ω ∧ ξ} a = cos(ρ√(1 − t²)) a − ρ t sinc(ρ√(1 − t²)) a
− sinc(ρ√(1 − t²)) ξ (ω a)`. -/
theorem cylKernelR_unit_smul_mul {x η : E} (hx : ‖x‖ = 1) (hη : ‖η‖ = 1) (ρ : ℝ)
    (a : EuclideanCliffordAlgebra m) :
    cylKernelR x (ρ • η) * a =
      Real.cos (ρ * √(1 - ⟪x, η⟫ ^ 2)) • a -
        (ρ * ⟪x, η⟫ * Real.sinc (ρ * √(1 - ⟪x, η⟫ ^ 2))) • a -
        Real.sinc (ρ * √(1 - ⟪x, η⟫ ^ 2)) • (euclideanVec (ρ • η) * (euclideanVec x * a)) := by
  have hs : Real.sinc |ρ * √(1 - ⟪x, η⟫ ^ 2)| = Real.sinc (ρ * √(1 - ⟪x, η⟫ ^ 2)) := by
    rcases abs_choice (ρ * √(1 - ⟪x, η⟫ ^ 2)) with h | h <;> rw [h]
    exact Real.sinc_neg _
  rw [cylKernelR_eq_cos_sinc, wedgeNorm_unit_smul_unit hx hη, Real.cos_abs, hs,
    euclideanWedge_eq_neg_inner_sub, real_inner_smul_right, Algebra.algebraMap_eq_smul_one]
  simp only [add_mul, sub_mul, neg_mul, smul_mul_assoc, one_mul, mul_assoc, smul_sub, smul_neg,
    smul_smul]
  module

/-- **[BDeSS10b, §5, p. 11]**, the Funk–Hecke argument on the spherical monogenics: for a spherical
monogenic `P` of degree `k`, `𝓕_cyl[δ(r − 1) P(ω)](ρη) = (2π)^{−m/2}(λ_k(cos(ρ√(1 − t²)))
− ρ λ_k(t sinc(ρ√(1 − t²))) + ρ λ_{k+1}(sinc(ρ√(1 − t²)))) P(η)`. -/
theorem cylFourierSphere_monogenic {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {η : E} (hη : ‖η‖ = 1) (ρ : ℝ) :
    cylFourierSphere (fun ω => cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (ω : E))))
        (ρ • η) =
      (fourierBesselConst m *
        (funkHeckeCoefficient m k (fun t => Real.cos (ρ * √(1 - t ^ 2))) -
          ρ * funkHeckeCoefficient m k (fun t => t * Real.sinc (ρ * √(1 - t ^ 2))) +
          ρ * funkHeckeCoefficient m (k + 1) (fun t => Real.sinc (ρ * √(1 - t ^ 2))))) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
  obtain ⟨hPh, hPm⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  have hPΔ : PolynomialHarmonic P := hPm.polynomialHarmonic
  have hQh := polynomialPosition_mem_homogeneous hPh
  have hQΔ := polynomialHarmonic_polynomialPosition hP
  have hη' : η ∈ unitSphere m := mem_unitSphere_iff.2 hη
  set cP : unitSphere m → CliffordCoordVec m :=
    fun ω => cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (ω : E))) with hcP
  set cQ : unitSphere m → CliffordCoordVec m := fun ω =>
    cliffordC m (cliffordPolynomialRealize m (polynomialPosition P) (WithLp.ofLp (ω : E)))
    with hcQ
  have hcPc : Continuous cP :=
    (hasTemperateGrowth_realizeC P).1.continuous.comp continuous_subtype_val
  have hcQc : Continuous cQ :=
    (hasTemperateGrowth_realizeC (polynomialPosition P)).1.continuous.comp continuous_subtype_val
  have hin : Continuous fun ω : unitSphere m => ⟪(ω : E), η⟫ :=
    continuous_subtype_val.inner continuous_const
  have hpt : ∀ ω : unitSphere m,
      cliffordMulC (cylKernelR (ω : E) (ρ • η)) (cP ω) =
        Real.cos (ρ * √(1 - ⟪(ω : E), η⟫ ^ 2)) • cP ω -
          ρ • ((⟪(ω : E), η⟫ * Real.sinc (ρ * √(1 - ⟪(ω : E), η⟫ ^ 2))) • cP ω) -
          cliffordMulC (euclideanVec (ρ • η))
            (Real.sinc (ρ * √(1 - ⟪(ω : E), η⟫ ^ 2)) • cQ ω) := by
    intro ω
    simp only [hcP, hcQ]
    rw [cliffordMulC_cliffordC, cylKernelR_unit_smul_mul (mem_unitSphere_iff.1 ω.2) hη,
      cliffordPolynomialRealize_polynomialPosition, ContinuousLinearMap.map_smul_of_tower,
      cliffordMulC_cliffordC]
    change _ = _ - _ - _ • cliffordC m (euclideanVec (ρ • η) *
      (euclideanVec (ω : E) * cliffordPolynomialRealize m P (WithLp.ofLp (ω : E))))
    simp only [map_sub, map_smul, smul_smul]
    module
  have h1 : Integrable (fun ω : unitSphere m => Real.cos (ρ * √(1 - ⟪(ω : E), η⟫ ^ 2)) • cP ω)
      (sphereMeasure m) :=
    integrable_sphereMeasure_of_continuous (by fun_prop)
  have h2 : Integrable (fun ω : unitSphere m =>
      (⟪(ω : E), η⟫ * Real.sinc (ρ * √(1 - ⟪(ω : E), η⟫ ^ 2))) • cP ω) (sphereMeasure m) :=
    integrable_sphereMeasure_of_continuous
      ((hin.mul (Real.continuous_sinc.comp (by fun_prop))).smul hcPc)
  have h3 : Integrable (fun ω : unitSphere m =>
      Real.sinc (ρ * √(1 - ⟪(ω : E), η⟫ ^ 2)) • cQ ω) (sphereMeasure m) :=
    integrable_sphereMeasure_of_continuous
      ((Real.continuous_sinc.comp (by fun_prop)).smul hcQc)
  have e1 := integral_comp_inner_smul_cliffordC_realize
    (G := fun t => Real.cos (ρ * √(1 - t ^ 2))) (by fun_prop) hPh hPΔ ⟨η, hη'⟩
  have e2 := integral_comp_inner_smul_cliffordC_realize
    (G := fun t => t * Real.sinc (ρ * √(1 - t ^ 2)))
    ((continuous_id.mul (Real.continuous_sinc.comp (by fun_prop))).continuousOn) hPh hPΔ ⟨η, hη'⟩
  have e3 := integral_comp_inner_smul_cliffordC_realize
    (G := fun t => Real.sinc (ρ * √(1 - t ^ 2)))
    ((Real.continuous_sinc.comp (by fun_prop)).continuousOn) hQh hQΔ ⟨η, hη'⟩
  beta_reduce at e1 e2 e3
  dsimp only at e1 e2 e3
  rw [cylFourierSphere]
  simp only [hpt]
  have h12 : Integrable (fun ω : unitSphere m =>
      Real.cos (ρ * √(1 - ⟪(ω : E), η⟫ ^ 2)) • cP ω -
        ρ • ((⟪(ω : E), η⟫ * Real.sinc (ρ * √(1 - ⟪(ω : E), η⟫ ^ 2))) • cP ω))
      (sphereMeasure m) := h1.sub (h2.smul ρ)
  have h2' : Integrable (fun ω : unitSphere m =>
      ρ • ((⟪(ω : E), η⟫ * Real.sinc (ρ * √(1 - ⟪(ω : E), η⟫ ^ 2))) • cP ω))
      (sphereMeasure m) := h2.smul ρ
  rw [integral_sub h12 ((cliffordMulC _).integrable_comp h3),
    integral_sub h1 h2', integral_smul, (cliffordMulC _).integral_comp_comm h3]
  simp only [hcP, hcQ]
  rw [e1, e2, e3, ContinuousLinearMap.map_smul_of_tower,
    cliffordPolynomialRealize_polynomialPosition]
  change _ = _
  rw [show smoothPosition (cliffordPolynomialRealize m P) (WithLp.ofLp η) =
    euclideanVec η * cliffordPolynomialRealize m P (WithLp.ofLp η) from rfl,
    cliffordMulC_cliffordC, euclideanVec_smul, smul_mul_assoc, ← mul_assoc, euclideanVec_mul_self,
    hη, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, map_smul, smul_smul,
    smul_smul]
  module

/-- The point `ω(θ, φ) = sin θ cos φ e₁ + sin θ sin φ e₂ + cos θ e₃` of `S²`. -/
def sphericalPoint (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- `ω(θ, φ)` lies on `S²`. -/
theorem sphericalPoint_mem (θ φ : ℝ) : sphericalPoint θ φ ∈ unitSphere 3 := by
  rw [mem_unitSphere_iff, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [sphericalPoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
  linear_combination (Real.sin θ ^ 2) * Real.cos_sq_add_sin_sq φ + Real.sin_sq_add_cos_sq θ

/-- `ω(θ, φ)` as a point of `unitSphere 3`. -/
def sphericalPointS (θ φ : ℝ) : unitSphere 3 := ⟨sphericalPoint θ φ, sphericalPoint_mem θ φ⟩

/-- The spherical coordinates `(r, θ, φ)` of `ClassicalAnalysis.sphericalCoord` give
`r ω(θ, φ)`. -/
theorem toLp_sphericalCoord (r θ φ : ℝ) :
    WithLp.toLp 2 (sphericalCoord ![r, θ, φ]) = r • sphericalPoint θ φ := by
  ext i
  fin_cases i <;> simp [sphericalCoord, sphericalPoint] <;> ring

/-- **Spherical coordinates on `S²`**: for every `g`,
`∫_{S²} g dσ = ∫_{(0,π)×(−π,π)} g(ω(θ, φ)) sin θ dθ dφ`.  Proof: `∫_{ℝ³} h(|x|) g(x/|x|) dx` with
`h = 3·1_{(0,1)}` (`∫₀^∞ h(r) r² dr = 1`), once in polar form and once in spherical coordinates
(`ClassicalAnalysis.integral_comp_sphericalCoord_prod`).  No integrability hypothesis. -/
theorem integral_unitSphere_three {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : unitSphere 3 → V) :
    ∫ ω, g ω ∂sphereMeasure 3 =
      ∫ q in Ioo 0 π ×ˢ Ioo (-π) π, Real.sin q.1 • g (sphericalPointS q.1 q.2) := by
  classical
  set h : ℝ → ℝ := (Ioo 0 1).indicator fun _ => 3 with hh_def
  set gE : EuclideanSpace ℝ (Fin 3) → V :=
    fun x => if hx : x ∈ unitSphere 3 then g ⟨x, hx⟩ else 0 with hgE
  set F : EuclideanSpace ℝ (Fin 3) → V := fun x => h ‖x‖ • gE (‖x‖⁻¹ • x) with hF_def
  have hF : ∀ r : ℝ, 0 < r → ∀ ω : unitSphere 3, F (r • (ω : EuclideanSpace ℝ (Fin 3))) =
      h r • g ω := by
    intro r hr ω
    have hn : ‖r • (ω : EuclideanSpace ℝ (Fin 3))‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mem_unitSphere_iff.1 ω.2, mul_one]
    simp only [hF_def, hgE, hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, ω.2,
      dite_true, Subtype.coe_eta]
  have hh : ∫ r in Ioi (0 : ℝ), r ^ 2 * h r = 1 := by
    have : (fun r => r ^ 2 * h r) = (Ioo 0 1).indicator fun r => 3 * r ^ 2 := by
      funext r
      by_cases hr : r ∈ Ioo (0 : ℝ) 1
      · rw [hh_def, indicator_of_mem hr, indicator_of_mem hr]; ring
      · rw [hh_def, indicator_of_notMem hr, indicator_of_notMem hr, mul_zero]
    rw [this, setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 Ioo_subset_Ioi_self,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have e1 : ∫ x, F x = ∫ ω, g ω ∂sphereMeasure 3 := by
    rw [integral_euclideanSpace_eq_integral_unitSphere_prod (by norm_num)]
    have hq : ∀ q : unitSphere 3 × Ioi (0 : ℝ),
        F (q.2.1 • (q.1 : EuclideanSpace ℝ (Fin 3))) = h q.2.1 • g q.1 :=
      fun q => hF _ q.2.2 _
    simp only [hq]
    have hs := integral_prod_swap (μ := Measure.volumeIoiPow (3 - 1)) (ν := sphereMeasure 3)
      (fun w : Ioi (0 : ℝ) × unitSphere 3 => h w.1.1 • g w.2)
    simp only [Prod.fst_swap, Prod.snd_swap] at hs
    rw [hs, integral_prod_smul (fun r : Ioi (0 : ℝ) => h r.1) g,
      integral_volumeIoiPow (3 - 1) h]
    simp only [show 3 - 1 = 2 from rfl, smul_eq_mul, hh, one_smul]
  have e2 : ∫ x, F x = ∫ q in Ioi (0 : ℝ) ×ˢ (Ioo 0 π ×ˢ Ioo (-π) π),
      (q.1 ^ 2 * Real.sin q.2.1) • F (WithLp.toLp 2 (sphericalCoord ![q.1, q.2.1, q.2.2])) := by
    rw [← integral_comp_sphericalCoord_prod (fun y => F (WithLp.toLp 2 y)),
      ← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm.integral_comp']
    rfl
  rw [← e1, e2]
  have hmeas : MeasurableSet (Ioi (0 : ℝ) ×ˢ (Ioo 0 π ×ˢ Ioo (-π) π)) :=
    measurableSet_Ioi.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  rw [setIntegral_congr_fun hmeas (g := fun q : ℝ × ℝ × ℝ => (q.1 ^ 2 * h q.1) •
    (Real.sin q.2.1 • g (sphericalPointS q.2.1 q.2.2))) fun q hq => ?_]
  · rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_smul (fun r : ℝ => r ^ 2 * h r)
        (fun q : ℝ × ℝ => Real.sin q.1 • g (sphericalPointS q.1 q.2)), hh, one_smul]
  · have h1 := hF q.1 hq.1 (sphericalPointS q.2.1 q.2.2)
    simp only [sphericalPointS] at h1
    simp only
    rw [toLp_sphericalCoord, h1, smul_smul, smul_smul]
    congr 1
    ring

/-- The geodesic triangle `{ω ∈ S² : ω₁, ω₂, ω₃ ≥ 0}`. -/
def octantTriangle : Set (unitSphere 3) := {ω | ∀ i, 0 ≤ (ω : EuclideanSpace ℝ (Fin 3)) i}

/-- **[BDeSS10b, §5, p. 12]**: the cylindrical Fourier image of the characteristic function of the
geodesic triangle `{ω ∈ S² : ω₁, ω₂, ω₃ ≥ 0}` at `ξ = a e₁ + b e₂ + e₃` is
`(2π)^{−3/2} ∫₀^{π/2} ∫₀^{π/2} exp(ω ∧ ξ) sin θ dθ dφ`. -/
theorem cylFourierSphere_octant (a b : ℝ) :
    cylFourierSphere (octantTriangle.indicator fun _ => cliffordC 3 1) !₂[a, b, 1] =
      (2 * π) ^ (-(3 / 2 : ℝ)) • ∫ φ in (0 : ℝ)..π / 2, ∫ θ in (0 : ℝ)..π / 2,
        Real.sin θ • cliffordC 3 (cylKernelR (sphericalPoint θ φ) !₂[a, b, 1]) := by
  set ξ : EuclideanSpace ℝ (Fin 3) := !₂[a, b, 1] with hξ
  set S : Set (ℝ × ℝ) := Ioc 0 (π / 2) ×ˢ Icc 0 (π / 2) with hS
  set Φ : ℝ × ℝ → CliffordCoordVec 3 :=
    fun q => Real.sin q.1 • cliffordC 3 (cylKernelR (sphericalPoint q.1 q.2) ξ) with hΦ
  have hpi := Real.pi_pos
  have hpt : ∀ ω : unitSphere 3, cliffordMulC (cylKernelR (ω : EuclideanSpace ℝ (Fin 3)) ξ)
      (octantTriangle.indicator (fun _ => cliffordC 3 1) ω) =
      octantTriangle.indicator (fun ω : unitSphere 3 =>
        cliffordC 3 (cylKernelR (ω : EuclideanSpace ℝ (Fin 3)) ξ)) ω := by
    intro ω
    by_cases hω : ω ∈ octantTriangle
    · rw [indicator_of_mem hω, indicator_of_mem hω, cliffordMulC_cliffordC, mul_one]
    · rw [indicator_of_notMem hω, indicator_of_notMem hω, map_zero]
  have hmem : ∀ q ∈ Ioo 0 π ×ˢ Ioo (-π) π, sphericalPointS q.1 q.2 ∈ octantTriangle ↔ q ∈ S := by
    rintro ⟨θ, φ⟩ ⟨⟨hθ0, hθπ⟩, ⟨hφ0, hφπ⟩⟩
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
    simp only [octantTriangle, sphericalPointS, sphericalPoint, mem_ofPred_eq, Fin.forall_fin_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.forall_iff, and_true,
      hS, mem_prod, mem_Ioc, mem_Icc, mul_nonneg_iff_of_pos_left hs]
    constructor
    · rintro ⟨hc, hsφ, hcθ⟩
      have h1 : θ ≤ π / 2 := by
        by_contra h
        have := Real.cos_neg_of_pi_div_two_lt_of_lt (lt_of_not_ge h) (by linarith)
        linarith
      have h2 : 0 ≤ φ := by
        by_contra h
        have := Real.sin_neg_of_neg_of_neg_pi_lt (lt_of_not_ge h) hφ0
        linarith
      have h3 : φ ≤ π / 2 := by
        by_contra h
        have := Real.cos_neg_of_pi_div_two_lt_of_lt (lt_of_not_ge h) (by linarith)
        linarith
      exact ⟨⟨hθ0, h1⟩, h2, h3⟩
    · rintro ⟨⟨-, h1⟩, h2, h3⟩
      exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith, h3⟩,
        Real.sin_nonneg_of_nonneg_of_le_pi h2 (by linarith),
        Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩⟩
  have hbox : MeasurableSet (Ioo 0 π ×ˢ Ioo (-π) π : Set (ℝ × ℝ)) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hSm : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Icc
  have hSsub : S ⊆ Ioo 0 π ×ˢ Ioo (-π) π := by
    rintro ⟨θ, φ⟩ ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hΦc : Continuous Φ := by
    have hp : Continuous fun q : ℝ × ℝ => sphericalPoint q.1 q.2 := by
      unfold sphericalPoint; fun_prop
    exact (Real.continuous_sin.comp continuous_fst).smul
      ((continuous_cylKernel_left ξ).comp hp)
  rw [cylFourierSphere]
  simp only [hpt]
  rw [integral_unitSphere_three, setIntegral_congr_fun hbox (g := S.indicator Φ) fun q hq => ?_]
  swap
  · by_cases h : q ∈ S
    · rw [indicator_of_mem ((hmem q hq).2 h), indicator_of_mem h]
      rfl
    · rw [indicator_of_notMem (fun h' => h ((hmem q hq).1 h')), indicator_of_notMem h,
        smul_zero]
  rw [setIntegral_indicator hSm, inter_eq_right.2 hSsub]
  have hc : fourierBesselConst 3 = (2 * π) ^ (-(3 / 2 : ℝ)) := by
    rw [fourierBesselConst]; norm_num
  rw [hc]
  congr 1
  have hint : Integrable Φ ((volume.restrict (Ioc 0 (π / 2))).prod
      (volume.restrict (Icc 0 (π / 2)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hΦc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self subset_rfl)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hint,
    intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun φ _ => ?_
  rw [intervalIntegral.integral_of_le (by linarith)]

end CliffordAnalysis

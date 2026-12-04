/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.AnalyticFunctionals

/-!
# Analytic functionals: the bound of `T_u`, its derivatives, the Cauchy-type integral

Further facts on the pairing `T_u f = ∫ u(t) D(φ f)(t) dt` of an indicatrix of Fantappiè `u`
with a monogenic `f` [BDS82, 22.4–22.5, pp. 170–172, (22.2)], in the model `ℝ^{n+1}` with
`Cl_{0,n+1}`, for the pairing `fantappiePairing` of `AnalyticFunctional/AnalyticFunctionals.lean`: `T_u`
is bounded by the supremum of `|f|` over a compact subset of `Ω` [BDS82, 22.5, p. 172], a
coordinate derivative of `u` is the indicatrix of the derivative of the functional
[BDS82, 22.6, pp. 172–173], and `T_u` is the Cauchy-type integral `−∫_{∂K_η} u(t) dσ_t f(t)`
[BDS82, 22.8, p. 174, (22.4)].

## Main results

* `smoothDirac_smul_apply` — the product rule `D(φ f) = (D φ) f + φ D f` for `φ` real.
* `fantappiePairing_eq_integral_mul_smoothDirac_mul` — **the domain of integration restricted
  to `supp φ ∖ ω_φ`** [BDS82, 22.8, p. 174]: for `f` monogenic in `Ω`,
  `∫ u D(φ f) = ∫ u (D φ) f`, and `D φ = 0` where `φ = 1`.
* `exists_norm_fantappiePairing_le` — **`T_u` is bounded** [BDS82, 22.5, p. 172]: for
  `φ ∈ Φ(K)` equal to `1` on the open `V` there is `C ≥ 0` with
  `|T_u f| ≤ C sup_{supp φ ∖ V} |f|` for every `f` monogenic in `Ω`; here
  `C = ‖B‖ ∫ |u D φ|`, `B` the Clifford product in coordinates.
* `tendsto_fantappiePairing_of_tendstoUniformlyOn_right` — so `T_u f_s → T_u f` when
  `f_s → f` uniformly on `supp φ ∖ V`: `T_u` is continuous, `T_u ∈ M*_(r)(Ω; A)`.
* `fantappiePairing_smoothPartial_left` — **the derivatives** [BDS82, 22.6, pp. 172–173], one
  coordinate at a time: `∫ (∂ᵢ u) D(φ f) = −∫ u D(φ ∂ᵢ f)`, i.e. `T_{∂ᵢ u} = ∂ᵢ T_u` with
  `⟨∂ᵢ T, f⟩ = −⟨T, ∂ᵢ f⟩`, by integration by parts, `∂ᵢ D = D ∂ᵢ` and Leibniz's rule.
* `fantappiePairing_eq_neg_ballFluxMul` — **the Cauchy-type integral** [BDS82, 22.8, p. 174,
  (22.3)–(22.4)]: for `K` inside the ball `|t − c| < ρ` whose closure lies where `φ = 1`,
  `∫ u D(φ f) = −∫_{|t − c| = ρ} u(t) dσ_t f(t)` — Stokes' theorem on the annulus between that
  sphere and one outside `supp φ`.

Deviations: the bound is proved from the product rule, not through the distribution `U D` of the
source's proof; its compact set is `supp φ ∖ V`, which avoids `K` and lies in `Ω`, where the
source's is a neighbourhood `K_η ⊂ ω_φ` of `K`; either gives `T_u ∈ M*_(r)(Ω; A)`. The source's
`|·|₀` is read as the sup norm of the coordinates, an equivalent norm. The derivatives are stated
for one coordinate derivative `∂ᵢ` (the source's `∂^β` with `|β| = 1`) and for `u`, `f` smooth; the
iteration to `∂^β` and the remark that `∂^β u` is again right monogenic off `K` are
`AnalyticFunctional/AnalyticFunctionalsDerivatives.lean`. The Cauchy-type integral is stated for a ball `K_η`
(the source's `K` and `K_η` are any suitable compact neighbourhoods of `K_j`); as (22.3) it is the
same identity with `u` the indicatrix `F_j` of 22.2. As in `AnalyticFunctionals.lean`, there is no
regularity at infinity: `u` is only continuous off the compact `K` in the bound, `C¹` and right
monogenic off `K` in the Cauchy-type integral, smooth and right monogenic off `K` in 22.6; `f` is
`C¹` and monogenic in `Ω`, smooth in 22.6.

Not formalized: the measure `μ` and the Cauchy transform `F_j = −μ ⋆ E` of 22.2, hence the
existence of an indicatrix for every bounded `T` (22.3).

Source note: 22.8 asks a compact neighbourhood `K` of `K_j` "for which `K ⊂ supp φ ⊂ ω_φ`";
since `φ = 1` on `ω_φ`, `supp φ ⊂ ω_φ` would make `supp φ` open and closed, so the intended
inclusions are `K ⊂ ω_φ ⊂ supp φ`, as used here (the closed ball inside the set where `φ = 1`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- **The product rule for a real factor**: `D(φ f) = (D φ) f + φ D f` at a point where `φ`
and `f` are differentiable, `D φ` being the Dirac operator of `φ 1`. -/
theorem smoothDirac_smul_apply {φ : EuclideanPoint (n + 1) → ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {x : EuclideanPoint (n + 1)}
    (hφ : DifferentiableAt ℝ φ x) (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothDirac (fun z => φ z • f z) x =
      smoothDirac (fun z => φ z • (1 : EuclideanCliffordAlgebra (n + 1))) x * f x +
        φ x • smoothDirac f x := by
  have hφ1 : DifferentiableAt ℝ
      (cliffordCoordinates fun z => φ z • (1 : EuclideanCliffordAlgebra (n + 1))) x := by
    have h : (cliffordCoordinates fun z => φ z • (1 : EuclideanCliffordAlgebra (n + 1))) =
        fun z => φ z • euclideanCliffordCoordinateEquiv (n + 1) 1 := by
      funext z; rw [cliffordCoordinates_apply, map_smul]
    rw [h]
    exact hφ.smul_const _
  have hmul : (fun z => φ z • f z) =
      fun z => (φ z • (1 : EuclideanCliffordAlgebra (n + 1))) * f z := by
    funext z; rw [smul_mul_assoc, one_mul]
  rw [hmul]
  simp only [smoothDirac]
  rw [Finset.sum_mul, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smoothPartial_mul_apply i hφ1 hf]
  simp only [smul_eq_mul, smul_mul_assoc, one_mul, mul_smul_comm, mul_add, mul_assoc]

/-- **`D(φ f) = (D φ) f` for `f` monogenic**: for `φ` smooth with support in `Ω` open and `f`
of class `C¹` with `D f = 0` in `Ω` — off `Ω` both sides vanish. -/
theorem smoothDirac_smul_eq_mul_of_smoothDirac_eq_zero {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f Ω) (hDf : ∀ t ∈ Ω, smoothDirac f t = 0)
    {φ : EuclideanPoint (n + 1) → ℝ} (hφs : ContDiff ℝ ∞ φ) (hφΩ : tsupport φ ⊆ Ω)
    (x : EuclideanPoint (n + 1)) :
    smoothDirac (fun z => φ z • f z) x =
      smoothDirac (fun z => φ z • (1 : EuclideanCliffordAlgebra (n + 1))) x * f x := by
  by_cases hx : x ∈ Ω
  · have hφd : DifferentiableAt ℝ φ x :=
      ((hφs.of_le (by exact_mod_cast le_top) : ContDiff ℝ 1 φ).differentiable one_ne_zero) x
    have hfd : DifferentiableAt ℝ (cliffordCoordinates f) x :=
      ((show ContDiffOn ℝ 1 (cliffordCoordinates f) Ω from hf).contDiffAt
        (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
    rw [smoothDirac_smul_apply hφd hfd, hDf x hx, smul_zero, add_zero]
  · have hx' : x ∉ tsupport φ := fun h => hx (hφΩ h)
    rw [smoothDirac_smul_eq_zero_of_notMem_tsupport hx',
      smoothDirac_smul_eq_zero_of_notMem_tsupport hx', zero_mul]

/-- **The domain of integration restricted to `supp φ ∖ ω_φ`** [BDS82, 22.8, p. 174]: for
`f` monogenic of class `C¹` in `Ω` and `φ` smooth with support in `Ω`,
`∫ u D(φ f) = ∫ u (D φ) f`; the integrand vanishes where `φ = 1` and off `supp φ`. -/
theorem fantappiePairing_eq_integral_mul_smoothDirac_mul {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f Ω) (hDf : ∀ t ∈ Ω, smoothDirac f t = 0)
    {φ : EuclideanPoint (n + 1) → ℝ} (hφs : ContDiff ℝ ∞ φ) (hφΩ : tsupport φ ⊆ Ω)
    (u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    fantappiePairing u φ f = ∫ t, cliffordCoordinates (fun y => u y *
      smoothDirac (fun z => φ z • (1 : EuclideanCliffordAlgebra (n + 1))) y * f y) t := by
  rw [fantappiePairing]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [cliffordCoordinates_apply]
  rw [smoothDirac_smul_eq_mul_of_smoothDirac_eq_zero hΩ hf hDf hφs hφΩ t, mul_assoc]

/-- `u D φ` is integrable, for `u` continuous off `K` compact and `φ ∈ Φ(K)`: the integrand of
`T_u 1`. -/
theorem integrable_mul_smoothDirac_cutoff {K Ω : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hΩ : IsOpen Ω)
    {u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hu : ContinuousOn (cliffordCoordinates u) Kᶜ) {φ : EuclideanPoint (n + 1) → ℝ}
    (hφ : φ ∈ fantappieCutoffs K Ω) :
    Integrable (cliffordCoordinates fun y =>
      u y * smoothDirac (fun z => φ z • (1 : EuclideanCliffordAlgebra (n + 1))) y) := by
  have h1 : CliffordContDiffOn 1 (fun _ => (1 : EuclideanCliffordAlgebra (n + 1))) Ω :=
    show ContDiffOn ℝ 1 (fun _ => euclideanCliffordCoordinateEquiv (n + 1) 1) Ω from
      contDiffOn_const
  exact integrable_fantappiePairing hK hΩ hu h1 (fun t _ => by simp [smoothDirac]) hφ

/-- The bound `|∫ w g| ≤ ‖B‖ (∫ |w|) M` when `|g| ≤ M` wherever `w ≠ 0`, `B` the Clifford
product in coordinates. -/
theorem norm_integral_mul_le {w g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hw : Integrable (cliffordCoordinates w)) {S : Set (EuclideanPoint (n + 1))}
    (hS : ∀ t ∉ S, w t = 0) {M : ℝ} (hg : ∀ t ∈ S, ‖cliffordCoordinates g t‖ ≤ M) :
    ‖∫ t, cliffordCoordinates (fun y => w y * g y) t‖ ≤
      (‖cliffordMulCoord (n + 1)‖ * ∫ t, ‖cliffordCoordinates w t‖) * M := by
  calc _ ≤ ∫ t, ‖cliffordMulCoord (n + 1)‖ * M * ‖cliffordCoordinates w t‖ :=
        norm_integral_le_of_norm_le (hw.norm.const_mul _) (Eventually.of_forall fun t => ?_)
    _ = _ := by rw [integral_const_mul]; ring
  rw [cliffordCoordinates_mul_eq]
  change ‖cliffordMulCoord (n + 1) (cliffordCoordinates w t) (cliffordCoordinates g t)‖ ≤ _
  by_cases ht : t ∈ S
  · have hB := (cliffordMulCoord (n + 1)).le_opNorm₂ (cliffordCoordinates w t)
      (cliffordCoordinates g t)
    refine hB.trans ?_
    rw [mul_right_comm]
    gcongr
    exact hg t ht
  · simp [cliffordCoordinates_apply, hS t ht]

/-- `u D φ = 0` off `supp φ ∖ V`, for `V` open where `φ = 1`. -/
theorem mul_smoothDirac_cutoff_eq_zero {V : Set (EuclideanPoint (n + 1))} (hV : IsOpen V)
    {φ : EuclideanPoint (n + 1) → ℝ} (hφV : ∀ y ∈ V, φ y = 1)
    (u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) {t : EuclideanPoint (n + 1)}
    (ht : t ∉ tsupport φ \ V) :
    u t * smoothDirac (fun z => φ z • (1 : EuclideanCliffordAlgebra (n + 1))) t = 0 := by
  by_cases htV : t ∈ V
  · rw [smoothDirac_smul_eq_of_eqOn_one hV hφV htV]
    simp [smoothDirac]
  · have hts : t ∉ tsupport φ := fun h => ht ⟨h, htV⟩
    rw [smoothDirac_smul_eq_zero_of_notMem_tsupport hts, mul_zero]

/-- **`T_u` is bounded** [BDS82, 22.5, p. 172]: for `K` compact, `u` continuous off `K`,
`φ ∈ Φ(K)` and `V` open with `φ = 1` on `V`, there is `C ≥ 0` such that
`|∫ u D(φ f)| ≤ C M` for every `f` monogenic of class `C¹` in `Ω` with `|f| ≤ M` on the compact
`supp φ ∖ V ⊆ Ω`; here `C = ‖B‖ ∫ |u D φ|`. -/
theorem exists_norm_fantappiePairing_le {K Ω V : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hV : IsOpen V)
    {u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hu : ContinuousOn (cliffordCoordinates u) Kᶜ) {φ : EuclideanPoint (n + 1) → ℝ}
    (hφ : φ ∈ fantappieCutoffs K Ω) (hφV : ∀ y ∈ V, φ y = 1) :
    ∃ C, 0 ≤ C ∧ ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      CliffordContDiffOn 1 f Ω → (∀ t ∈ Ω, smoothDirac f t = 0) → ∀ M : ℝ,
        (∀ t ∈ tsupport φ, t ∉ V → ‖cliffordCoordinates f t‖ ≤ M) →
          ‖fantappiePairing u φ f‖ ≤ C * M := by
  refine ⟨‖cliffordMulCoord (n + 1)‖ * ∫ t, ‖cliffordCoordinates (fun y => u y *
      smoothDirac (fun z => φ z • (1 : EuclideanCliffordAlgebra (n + 1))) y) t‖,
    by positivity, fun f hf hDf M hfM => ?_⟩
  rw [fantappiePairing_eq_integral_mul_smoothDirac_mul hΩ hf hDf hφ.1 hφ.2.2.1]
  exact norm_integral_mul_le (integrable_mul_smoothDirac_cutoff hK hΩ hu hφ)
    (fun t ht => mul_smoothDirac_cutoff_eq_zero hV hφV u ht) fun t ht => hfM t ht.1 ht.2

/-- **`T_u` is continuous** [BDS82, 22.5, p. 172]: for `K` compact, `u` continuous off `K`,
`φ ∈ Φ(K)` equal to `1` on the open `V`, and `f_s, f` monogenic of class `C¹` in `Ω` with
`f_s → f` uniformly on `supp φ ∖ V`, `∫ u D(φ f_s) → ∫ u D(φ f)`. -/
theorem tendsto_fantappiePairing_of_tendstoUniformlyOn_right {ι : Type*} {l : Filter ι}
    {K Ω V : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (hΩ : IsOpen Ω) (hV : IsOpen V)
    {u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hu : ContinuousOn (cliffordCoordinates u) Kᶜ) {φ : EuclideanPoint (n + 1) → ℝ}
    (hφ : φ ∈ fantappieCutoffs K Ω) (hφV : ∀ y ∈ V, φ y = 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {fs : ι → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f Ω) (hDf : ∀ t ∈ Ω, smoothDirac f t = 0)
    (hfs : ∀ s, CliffordContDiffOn 1 (fs s) Ω) (hDfs : ∀ s, ∀ t ∈ Ω, smoothDirac (fs s) t = 0)
    (hlim : TendstoUniformlyOn (fun s => cliffordCoordinates (fs s)) (cliffordCoordinates f) l
      (tsupport φ \ V)) :
    Tendsto (fun s => fantappiePairing u φ (fs s)) l (𝓝 (fantappiePairing u φ f)) := by
  set C := ‖cliffordMulCoord (n + 1)‖ * ∫ t, ‖cliffordCoordinates (fun y => u y *
      smoothDirac (fun z => φ z • (1 : EuclideanCliffordAlgebra (n + 1))) y) t‖ with hCdef
  have hC : 0 ≤ C := by rw [hCdef]; positivity
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hε' : 0 < ε / (C + 1) := by positivity
  filter_upwards [hlim _ (dist_mem_uniformity hε')] with s hs
  have hdiff : fantappiePairing u φ (fs s) - fantappiePairing u φ f =
      ∫ t, cliffordCoordinates (fun y => (u y *
        smoothDirac (fun z => φ z • (1 : EuclideanCliffordAlgebra (n + 1))) y) *
          (fs s y - f y)) t := by
    rw [fantappiePairing, fantappiePairing,
      ← integral_sub (integrable_fantappiePairing hK hΩ hu (hfs s) (hDfs s) hφ)
        (integrable_fantappiePairing hK hΩ hu hf hDf hφ)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [cliffordCoordinates_apply]
    rw [smoothDirac_smul_eq_mul_of_smoothDirac_eq_zero hΩ (hfs s) (hDfs s) hφ.1 hφ.2.2.1 t,
      smoothDirac_smul_eq_mul_of_smoothDirac_eq_zero hΩ hf hDf hφ.1 hφ.2.2.1 t,
      mul_assoc (u t), mul_sub, mul_sub, map_sub]
  rw [dist_eq_norm, hdiff]
  refine (norm_integral_mul_le (integrable_mul_smoothDirac_cutoff hK hΩ hu hφ)
    (fun t ht => mul_smoothDirac_cutoff_eq_zero hV hφV u ht) (M := ε / (C + 1))
    fun t ht => ?_).trans_lt ?_
  · have h := (hs t ht).le
    rw [dist_eq_norm', cliffordCoordinates_apply, cliffordCoordinates_apply] at h
    rw [cliffordCoordinates_apply, map_sub]
    exact h
  · rw [← hCdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith

/-- **The Cauchy-type integral** [BDS82, 22.8, p. 174, (22.3)–(22.4)]: for `K` compact inside
the ball `|t − c| < ρ`, `u` of class `C¹` and right monogenic off `K`, `f` monogenic of class
`C¹` in `Ω`, and `φ ∈ Φ(K)` equal to `1` on an open `V` containing the closed ball,
`∫ u(t) D(φ f)(t) dt = −∫_{|t − c| = ρ} u(t) dσ_t f(t)`. Stokes' theorem on the annulus between
this sphere and one outside `supp φ`, where `u D = 0`, `D(φ f) = 0` inside the ball and `φ f = 0`
on the outer sphere. -/
theorem fantappiePairing_eq_neg_ballFluxMul {K Ω V : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hV : IsOpen V)
    {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hu : CliffordContDiffOn 1 u Kᶜ) (huD : ∀ t ∉ K, smoothRightDirac u t = 0)
    (hf : CliffordContDiffOn 1 f Ω) (hDf : ∀ t ∈ Ω, smoothDirac f t = 0)
    {φ : EuclideanPoint (n + 1) → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω) (hφV : ∀ y ∈ V, φ y = 1)
    {c : EuclideanPoint (n + 1)} {ρ : ℝ} (hρ : 0 < ρ) (hKρ : K ⊆ euclideanBall c ρ)
    (hρV : euclideanClosedBall c ρ ⊆ V) :
    fantappiePairing u φ f = -ballFluxMul c ρ u f := by
  obtain ⟨hφs, hφc, hφΩ, -⟩ := hφ
  -- a radius `R` with `supp φ` inside `|t − c| < R`
  obtain ⟨C, hC⟩ := hφc.isCompact.exists_bound_of_continuousOn
    (f := fun y => euclideanNorm (y - c))
    (continuous_euclideanNorm.comp (continuous_id.sub continuous_const)).continuousOn
  set R := max C ρ + 1 with hRdef
  have hρR : ρ < R := by rw [hRdef]; linarith [le_max_right C ρ]
  have hout : ∀ y, R ≤ euclideanNorm (y - c) → y ∉ tsupport φ := fun y hy hyφ => by
    have h : ‖euclideanNorm (y - c)‖ ≤ C := hC y hyφ
    rw [Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg _)] at h
    rw [hRdef] at hy
    linarith [le_max_left C ρ]
  have hinV : ∀ y, euclideanNorm (y - c) ≤ ρ → y ∈ V := fun y hy => hρV hy
  set h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun z => φ z • f z
    with hhdef
  have hh : ContDiff ℝ 1 (cliffordCoordinates h) :=
    contDiff_cliffordCoordinates_smul_of_tsupport_subset (m := 1) hφs hΩ hφΩ hf
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hann : euclideanClosedAnnulus c ρ R ⊆ Kᶜ := fun y hy hyK => by
    have h1 : euclideanNorm (y - c) < ρ := hKρ hyK
    exact absurd hy.1 (not_le.2 h1)
  have hS := ballFluxMul_sub_ballFluxMul_eq_integral hρ hρR hKo hann hu
    (show CliffordContDiffOn 1 h Kᶜ from hh.contDiffOn)
  -- the flux through the outer sphere vanishes
  have hR0 : ballFluxMul c R u h = 0 := by
    unfold ballFluxMul
    refine (integral_congr_ae (Eventually.of_forall fun v => ?_)).trans (integral_zero _ _)
    have hv : euclideanNorm (c + R • euclideanSpaceEquiv (n + 1) v - c) = R :=
      euclideanNorm_sphere_point (hρ.trans hρR).le v
    have hφ0 : φ (c + R • euclideanSpaceEquiv (n + 1) v) = 0 :=
      image_eq_zero_of_notMem_tsupport (hout _ hv.ge)
    simp only [cliffordCoordinates_apply, hhdef, hφ0, zero_smul, mul_zero, map_zero, smul_zero]
  -- the flux through the inner sphere sees `f`
  have hρf : ballFluxMul c ρ u h = ballFluxMul c ρ u f := by
    refine ballFluxMul_congr fun v => ⟨rfl, ?_⟩
    have hv : euclideanNorm (c + ρ • euclideanSpaceEquiv (n + 1) v - c) = ρ :=
      euclideanNorm_sphere_point hρ.le v
    show φ (c + ρ • euclideanSpaceEquiv (n + 1) v) • f _ = f _
    rw [hφV _ (hinV _ hv.le), one_smul]
  rw [hR0, zero_sub, hρf] at hS
  rw [hS, fantappiePairing]
  -- on the annulus `u D = 0`; off it `D(φ f) = 0`
  rw [setIntegral_congr_fun (isOpen_euclideanAnnulus c ρ R).measurableSet
    (g := cliffordCoordinates fun y => u y * smoothDirac h y) fun t ht => by
      have htK : t ∉ K := fun htK => absurd (hKρ htK) (not_lt.2 ht.1.le)
      simp only [cliffordCoordinates_apply]
      rw [huD t htK, zero_mul, zero_add]]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
  show euclideanCliffordCoordinateEquiv (n + 1) (u t * smoothDirac (fun z => φ z • f z) t) = 0
  by_cases hρt : euclideanNorm (t - c) ≤ ρ
  · have htV := hinV t hρt
    rw [smoothDirac_smul_eq_of_eqOn_one hV hφV htV,
      hDf t (mem_of_tsupport_subset_of_eq_one hφΩ (hφV t htV)), mul_zero, map_zero]
  · have hRt : R ≤ euclideanNorm (t - c) := by
      by_contra hlt
      exact ht ⟨not_le.1 hρt, not_le.1 hlt⟩
    rw [smoothDirac_smul_eq_zero_of_notMem_tsupport (hout t hRt), mul_zero, map_zero]

/-- **The printed `K ⊂ supp φ ⊂ ω_φ` of [BDS82, 22.8, p. 174] fails**: for `K` nonempty,
`φ ∈ Φ(K)` and an open `V ⊇ K` on which `φ = 1` (the source's `ω_φ`), `supp φ ⊄ V`. Otherwise
`V ⊆ {φ ≠ 0} ⊆ supp φ ⊆ V` would make `V = supp φ` open, closed, nonempty and compact in
`ℝ^{n+1}`; the inclusion runs `ω_φ ⊂ supp φ`. -/
theorem not_tsupport_subset_of_mem_fantappieCutoffs {K Ω : Set (EuclideanPoint (n + 1))}
    (hK : K.Nonempty) {φ : EuclideanPoint (n + 1) → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω)
    {V : Set (EuclideanPoint (n + 1))} (hV : IsOpen V) (hKV : K ⊆ V) (hφV : ∀ y ∈ V, φ y = 1) :
    ¬ tsupport φ ⊆ V := by
  intro hsub
  have hVs : V = tsupport φ := by
    refine Set.Subset.antisymm (fun y hy => subset_tsupport _ ?_) hsub
    rw [Function.mem_support, hφV y hy]
    exact one_ne_zero
  have huniv := IsClopen.eq_univ ⟨hVs ▸ isClosed_tsupport φ, hV⟩ (hK.mono hKV)
  exact noncompact_univ (EuclideanPoint (n + 1)) (huniv ▸ hVs ▸ hφ.2.1.isCompact)

/-! ### The derivatives of 22.6 -/

/-- `∂ᵢ (φ 1) = (∂ᵢ φ) 1` for `φ` real, differentiable at the point. -/
theorem smoothPartial_smul_one_eq_fderiv {φ : EuclideanPoint (n + 1) → ℝ} (i : Fin (n + 1))
    {z : EuclideanPoint (n + 1)} (hφ : DifferentiableAt ℝ φ z) :
    smoothPartial i (fun y => φ y • (1 : EuclideanCliffordAlgebra (n + 1))) z =
      fderiv ℝ φ z (standardBasisVector i) • (1 : EuclideanCliffordAlgebra (n + 1)) := by
  have hc : cliffordCoordinates (fun y => φ y • (1 : EuclideanCliffordAlgebra (n + 1))) =
      fun y => φ y • euclideanCliffordCoordinateEquiv (n + 1) 1 := by
    funext y; rw [cliffordCoordinates_apply, map_smul]
  have hd : DifferentiableAt ℝ
      (cliffordCoordinates fun y => φ y • (1 : EuclideanCliffordAlgebra (n + 1))) z := by
    rw [hc]; exact hφ.smul_const _
  apply (euclideanCliffordCoordinateEquiv (n + 1)).injective
  change cliffordCoordinates
    (smoothPartial i fun y => φ y • (1 : EuclideanCliffordAlgebra (n + 1))) z = _
  rw [cliffordCoordinates_smoothPartial_apply i _ z hd, hc, fderiv_smul_const hφ,
    ContinuousLinearMap.smulRight_apply, map_smul]

/-- `u g` is integrable for `u` continuous off `K` compact and `g` continuous of compact support
vanishing on an open `V ⊇ K`. -/
theorem integrable_mul_of_eq_zero_on {K V : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hV : IsOpen V) (hKV : K ⊆ V)
    {u g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hu : ContinuousOn (cliffordCoordinates u) Kᶜ) (hg : Continuous (cliffordCoordinates g))
    (hgc : HasCompactSupport (cliffordCoordinates g)) (hg0 : ∀ t ∈ V, g t = 0) :
    Integrable (cliffordCoordinates fun y => u y * g y) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · refine continuous_iff_continuousAt.2 fun t => ?_
    by_cases ht : t ∈ V
    · have hev : (cliffordCoordinates fun y => u y * g y) =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [hV.mem_nhds ht] with z hz
        rw [cliffordCoordinates_apply, hg0 z hz, mul_zero, map_zero]
      exact continuousAt_const.congr_of_eventuallyEq hev
    · have htK : t ∈ Kᶜ := fun h => ht (hKV h)
      have hut : ContinuousAt (cliffordCoordinates u) t :=
        hu.continuousAt (hK.isClosed.isOpen_compl.mem_nhds htK)
      rw [cliffordCoordinates_mul_eq]
      exact ((cliffordMulCoord (n + 1)).continuous.continuousAt.comp hut).clm_apply
        hg.continuousAt
  · refine hgc.mono fun t ht h0 => ht ?_
    have hgt : g t = 0 := (euclideanCliffordCoordinateEquiv (n + 1)).injective
      (by rw [map_zero]; exact h0)
    rw [cliffordCoordinates_apply, hgt, mul_zero, map_zero]

/-- **The derivatives of an indicatrix** [BDS82, 22.6, pp. 172–173], for one coordinate
derivative: for `K` compact, `u` smooth and right monogenic off `K`, `f` smooth and monogenic in
`Ω`, and `φ ∈ Φ(K)`, `∫ (∂ᵢ u)(t) D(φ f)(t) dt = −∫ u(t) D(φ ∂ᵢ f)(t) dt`, that is
`⟨T_{∂ᵢ u}, f⟩ = −⟨T_u, ∂ᵢ f⟩`. Integration by parts against `u` made smooth across `K`,
`∂ᵢ D = D ∂ᵢ`, Leibniz's rule `∂ᵢ (φ f) = (∂ᵢ φ) f + φ ∂ᵢ f`, and `∫ u D((∂ᵢ φ) f) = 0` by 22.4,
`φ + ∂ᵢ φ` being another cutoff of `Φ(K)`. -/
theorem fantappiePairing_smoothPartial_left {K Ω : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hΩ : IsOpen Ω)
    {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hu : CliffordSmoothOn u Kᶜ) (huD : ∀ t ∉ K, smoothRightDirac u t = 0)
    (hf : CliffordSmoothOn f Ω) (hDf : ∀ t ∈ Ω, smoothDirac f t = 0)
    {φ : EuclideanPoint (n + 1) → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω) (i : Fin (n + 1)) :
    fantappiePairing (smoothPartial i u) φ f = -fantappiePairing u φ (smoothPartial i f) := by
  have hφmem := hφ
  obtain ⟨hφs, hφc, hφΩ, V, hV, hKV, hφV⟩ := hφ
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hf1 : CliffordContDiffOn 1 f Ω := hf.cliffordContDiffOn 1
  have hu1 : CliffordContDiffOn 1 u Kᶜ := hu.cliffordContDiffOn 1
  have huc : ContinuousOn (cliffordCoordinates u) Kᶜ := hu1.continuousOn
  have hφ1 : ContDiff ℝ 1 φ := hφs.of_le (by exact_mod_cast le_top)
  -- `ũ = (1 − χ) u`, smooth, equal to `u` off `V`
  obtain ⟨δ, hδ, -, χ, hχ, -, hχV, -, hχ1⟩ := exists_contDiff_cutoff hK hV hKV
  set ũ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun y => (1 - χ y) • u y
    with hũdef
  have hũc : ContDiff ℝ ∞ (cliffordCoordinates ũ) := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ thickening δ K
    · have hev : cliffordCoordinates ũ =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [isOpen_thickening.mem_nhds hy] with z hz
        rw [cliffordCoordinates_apply, hũdef]
        simp [hχ1 z hz]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hyK : y ∈ Kᶜ := fun h => hy (self_subset_thickening hδ K h)
      have hcoord : cliffordCoordinates ũ = fun z => (1 - χ z) • cliffordCoordinates u z := by
        funext z; rw [cliffordCoordinates_apply, cliffordCoordinates_apply, map_smul]
      rw [hcoord]
      exact (contDiffAt_const.sub hχ.contDiffAt).smul
        ((show ContDiffOn ℝ ∞ (cliffordCoordinates u) Kᶜ from hu).contDiffAt (hKo.mem_nhds hyK))
  have hũ : CliffordSmooth ũ := hũc
  have hũu : ∀ t ∉ V, ũ =ᶠ[𝓝 t] u := fun t ht => by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => ht (hχV h)] with z hz
    rw [hũdef]; simp [hz]
  have hũu' : ∀ t ∉ V, ũ t = u t := fun t ht => (hũu t ht).self_of_nhds
  -- `h = φ f` and `G = D h`, smooth of compact support, `G = 0` on `V`
  set h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun z => φ z • f z
    with hhdef
  have hh : CliffordSmooth h := contDiff_infty.2 fun m =>
    contDiff_cliffordCoordinates_smul_of_tsupport_subset hφs hΩ hφΩ (hf.cliffordContDiffOn m)
  have hh0 : ∀ t ∉ tsupport φ, h =ᶠ[𝓝 t] fun _ => 0 := fun t ht => by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 ht] with z hz
    rw [hhdef]; simp [hz]
  set G := smoothDirac h with hGdef
  have hG : CliffordSmooth G := cliffordSmoothOn_univ.1
    (CliffordSmoothOn.smoothDirac (cliffordSmoothOn_univ.2 hh) isOpen_univ)
  have hGc' : ContDiff ℝ ∞ (cliffordCoordinates G) := hG
  have hG0 : ∀ t ∈ V, G t = 0 := fun t ht => by
    rw [hGdef, hhdef, smoothDirac_smul_eq_of_eqOn_one hV hφV ht,
      hDf t (mem_of_tsupport_subset_of_eq_one hφΩ (hφV t ht))]
  have hGs : ∀ t ∉ tsupport φ, G t = 0 := fun t ht =>
    smoothDirac_eq_zero_of_eventuallyEq_zero (hh0 t ht)
  have hGc : HasCompactSupport (cliffordCoordinates G) :=
    hφc.mono' fun t ht => by
      by_contra hc
      exact ht (by rw [cliffordCoordinates_apply, hGs t hc, map_zero])
  have hGd : ∀ t ∈ V, smoothPartial i G t = 0 := fun t ht => by
    have hev : G =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [hV.mem_nhds ht] with z hz
      exact hG0 z hz
    rw [smoothPartial_congr_of_eventuallyEq i hev, smoothPartial_const]
  -- `ψ = ∂ᵢ φ`: smooth, of compact support in `Ω`, `0` on `V`
  set ψ : EuclideanPoint (n + 1) → ℝ := fun z => fderiv ℝ φ z (standardBasisVector i) with hψdef
  have hψs : ContDiff ℝ ∞ ψ := (hφs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hψt : tsupport ψ ⊆ tsupport φ := tsupport_fderiv_apply_subset ℝ _
  have hψc : HasCompactSupport ψ := hφc.fderiv_apply ℝ _
  have hψV : ∀ y ∈ V, ψ y = 0 := fun y hy => by
    have hev : φ =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
      filter_upwards [hV.mem_nhds hy] with z hz
      exact hφV z hz
    show fderiv ℝ φ y (standardBasisVector i) = 0
    rw [hev.fderiv_eq]; simp
  -- Leibniz's rule `∂ᵢ (φ f) = ψ f + φ ∂ᵢ f`, everywhere
  have hleib : ∀ z, smoothPartial i h z = ψ z • f z + φ z • smoothPartial i f z := by
    intro z
    by_cases hz : z ∈ Ω
    · have hfd : DifferentiableAt ℝ (cliffordCoordinates f) z :=
        ((show ContDiffOn ℝ 1 (cliffordCoordinates f) Ω from hf1).contDiffAt
          (hΩ.mem_nhds hz)).differentiableAt one_ne_zero
      have hφd : DifferentiableAt ℝ φ z := hφ1.differentiable one_ne_zero z
      have hd1 : DifferentiableAt ℝ
          (cliffordCoordinates fun y => φ y • (1 : EuclideanCliffordAlgebra (n + 1))) z := by
        have hc : cliffordCoordinates (fun y => φ y • (1 : EuclideanCliffordAlgebra (n + 1))) =
            fun y => φ y • euclideanCliffordCoordinateEquiv (n + 1) 1 := by
          funext y; rw [cliffordCoordinates_apply, map_smul]
        rw [hc]; exact hφd.smul_const _
      have hmul : h = fun y => (φ y • (1 : EuclideanCliffordAlgebra (n + 1))) * f y := by
        rw [hhdef]; funext y; rw [smul_mul_assoc, one_mul]
      rw [hmul, smoothPartial_mul_apply i hd1 hfd, smoothPartial_smul_one_eq_fderiv i hφd,
        smul_mul_assoc, one_mul, smul_mul_assoc, one_mul]
    · have hz' : z ∉ tsupport φ := fun h' => hz (hφΩ h')
      rw [smoothPartial_congr_of_eventuallyEq i (hh0 z hz'), smoothPartial_const,
        image_eq_zero_of_notMem_tsupport hz', image_eq_zero_of_notMem_tsupport
          (fun h' => hz' (hψt h')), zero_smul, zero_smul, add_zero]
  -- `∂ᵢ G = D(∂ᵢ h)`
  have hcomm : ∀ t, smoothPartial i G t = smoothDirac (smoothPartial i h) t := by
    intro t
    rw [hGdef, smoothPartial_smoothDirac i hh]
    simp only [smoothDirac]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smoothPartial_comm i j hh]
  -- `ψ f` is `C¹`, and `∫ u D(ψ f) = 0` by 22.4 for the cutoffs `φ + ψ` and `φ`
  have hψf : ContDiff ℝ 1 (cliffordCoordinates fun z => ψ z • f z) :=
    contDiff_cliffordCoordinates_smul_of_tsupport_subset hψs hΩ (hψt.trans hφΩ) hf1
  have hφf : ContDiff ℝ 1 (cliffordCoordinates fun z => φ z • f z) :=
    contDiff_cliffordCoordinates_smul_of_tsupport_subset hφs hΩ hφΩ hf1
  have hDψf : Continuous (cliffordCoordinates (smoothDirac fun z => ψ z • f z)) :=
    continuousOn_univ.1 (continuousOn_cliffordCoordinates_smoothDirac isOpen_univ hψf.contDiffOn)
  have hDψfc : HasCompactSupport (cliffordCoordinates (smoothDirac fun z => ψ z • f z)) :=
    hψc.mono' fun t ht => by
      by_contra hc
      exact ht (by rw [cliffordCoordinates_apply,
        smoothDirac_smul_eq_zero_of_notMem_tsupport hc, map_zero])
  have hDψf0 : ∀ t ∈ V, smoothDirac (fun z => ψ z • f z) t = 0 := fun t ht =>
    smoothDirac_eq_zero_of_eventuallyEq_zero (by
      filter_upwards [hV.mem_nhds ht] with z hz
      rw [hψV z hz, zero_smul])
  have hIψ := integrable_mul_of_eq_zero_on hK hV hKV huc hDψf hDψfc hDψf0
  have hφψ : (φ + ψ) ∈ fantappieCutoffs K Ω :=
    ⟨hφs.add hψs, hφc.add hψc, (tsupport_add φ ψ).trans (union_subset hφΩ (hψt.trans hφΩ)),
      V, hV, hKV, fun y hy => by rw [Pi.add_apply, hφV y hy, hψV y hy, add_zero]⟩
  have hψ0 : ∫ t, cliffordCoordinates (fun y => u y * smoothDirac (fun z => ψ z • f z) y) t =
      0 := by
    have h22 := fantappiePairing_eq_of_mem_fantappieCutoffs hK hΩ hu1 huD hf1 hDf hφψ hφmem
    rw [fantappiePairing, fantappiePairing] at h22
    have hsplit : (fun t => cliffordCoordinates
        (fun y => u y * smoothDirac (fun z => (φ + ψ) z • f z) y) t) =
        fun t => cliffordCoordinates (fun y => u y * smoothDirac (fun z => φ z • f z) y) t +
          cliffordCoordinates (fun y => u y * smoothDirac (fun z => ψ z • f z) y) t := by
      funext t
      have hfun : (fun z => (φ + ψ) z • f z) = fun z => φ z • f z + ψ z • f z := by
        funext z; rw [Pi.add_apply, add_smul]
      simp only [cliffordCoordinates_apply]
      rw [hfun, smoothDirac_add_apply (hφf.differentiable one_ne_zero t)
        (hψf.differentiable one_ne_zero t), mul_add, map_add]
    rw [hsplit, integral_add (integrable_fantappiePairing hK hΩ huc hf1 hDf hφmem) hIψ] at h22
    exact add_eq_left.1 h22
  -- the left side, by parts
  have h1 : fantappiePairing (smoothPartial i u) φ f =
      ∫ t, cliffordCoordinates (fun y => smoothPartial i ũ y * G y) t := by
    rw [fantappiePairing]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show euclideanCliffordCoordinateEquiv (n + 1) (smoothPartial i u t * G t) =
      euclideanCliffordCoordinateEquiv (n + 1) (smoothPartial i ũ t * G t)
    by_cases ht : t ∈ V
    · rw [hG0 t ht, mul_zero, mul_zero]
    · rw [smoothPartial_congr_of_eventuallyEq i (hũu t ht)]
  have hũd := cliffordCoordinates_smoothPartial i hũ
  have hGd' := cliffordCoordinates_smoothPartial i hG
  have hcont1 : Continuous fun x => fderiv ℝ (cliffordCoordinates ũ) x (standardBasisVector i) :=
    (hũc.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcont2 : Continuous fun x => fderiv ℝ (cliffordCoordinates G) x (standardBasisVector i) :=
    (hGc'.continuous_fderiv (by simp)).clm_apply continuous_const
  have hIBP := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := volume)
    (f := cliffordCoordinates ũ) (g := cliffordCoordinates G) (v := standardBasisVector i)
    (B := cliffordMulCoord (n + 1))
    (((cliffordMulCoord (n + 1)).continuous.comp hcont1).clm_apply
      hGc'.continuous |>.integrable_of_hasCompactSupport
        (hGc.mono fun x hx h0 => hx (by
          change cliffordMulCoord (n + 1) _ (cliffordCoordinates G x) = 0
          rw [h0, map_zero])))
    (((cliffordMulCoord (n + 1)).continuous.comp hũc.continuous).clm_apply
      hcont2 |>.integrable_of_hasCompactSupport
        ((hGc.fderiv_apply ℝ (standardBasisVector i)).mono fun x hx h0 => hx (by
          change cliffordMulCoord (n + 1) _
            (fderiv ℝ (cliffordCoordinates G) x (standardBasisVector i)) = 0
          rw [show fderiv ℝ (cliffordCoordinates G) x (standardBasisVector i) = 0 from h0,
            map_zero])))
    (((cliffordMulCoord (n + 1)).continuous.comp hũc.continuous).clm_apply
      hGc'.continuous |>.integrable_of_hasCompactSupport
        (hGc.mono fun x hx h0 => hx (by
          change cliffordMulCoord (n + 1) _ (cliffordCoordinates G x) = 0
          rw [h0, map_zero])))
    (fun x _ => hũc.differentiable (by simp) x) (fun x _ => hGc'.differentiable (by simp) x)
  have h2 : ∫ t, cliffordCoordinates (fun y => smoothPartial i ũ y * G y) t =
      -∫ t, cliffordCoordinates (fun y => ũ y * smoothPartial i G y) t := by
    rw [cliffordCoordinates_mul_eq, cliffordCoordinates_mul_eq, hũd, hGd']
    beta_reduce
    rw [hIBP, neg_neg]
  -- `ũ ∂ᵢ G = u D(∂ᵢ h)`
  have hcommf : smoothDirac (smoothPartial i h) = smoothPartial i G :=
    funext fun t => (hcomm t).symm
  have h3 : ∫ t, cliffordCoordinates (fun y => ũ y * smoothPartial i G y) t =
      ∫ t, cliffordCoordinates (fun y => u y * smoothDirac (smoothPartial i h) y) t := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show euclideanCliffordCoordinateEquiv (n + 1) (ũ t * smoothPartial i G t) =
      euclideanCliffordCoordinateEquiv (n + 1) (u t * smoothDirac (smoothPartial i h) t)
    rw [← hcomm t]
    by_cases ht : t ∈ V
    · rw [hGd t ht, mul_zero, mul_zero]
    · rw [hũu' t ht]
  -- the right side, by Leibniz's rule
  have hI1 : Integrable (cliffordCoordinates fun y => u y * smoothDirac (smoothPartial i h) y) := by
    rw [hcommf]
    refine integrable_mul_of_eq_zero_on hK hV hKV huc (hG.smoothPartial i).continuous ?_ hGd
    rw [hGd']
    exact hGc.fderiv_apply ℝ _
  have hhd : Differentiable ℝ (cliffordCoordinates (smoothPartial i h)) :=
    (hh.smoothPartial i).differentiable_cliffordCoordinates
  have h4 : fantappiePairing u φ (smoothPartial i f) =
      (∫ t, cliffordCoordinates (fun y => u y * smoothDirac (smoothPartial i h) y) t) -
        ∫ t, cliffordCoordinates (fun y => u y * smoothDirac (fun z => ψ z • f z) y) t := by
    rw [fantappiePairing]
    refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans (integral_sub hI1 hIψ)
    have hfun : (fun z => φ z • smoothPartial i f z) =
        fun z => smoothPartial i h z + -(ψ z • f z) := by
      funext z; rw [hleib z]; abel
    have hnd : DifferentiableAt ℝ (cliffordCoordinates fun z => -(ψ z • f z)) t := by
      rw [show (cliffordCoordinates fun z => -(ψ z • f z)) =
        -cliffordCoordinates fun z => ψ z • f z by funext y; simp [cliffordCoordinates_apply]]
      exact (hψf.differentiable one_ne_zero t).neg
    simp only [cliffordCoordinates_apply]
    rw [hfun, smoothDirac_add_apply (hhd t) hnd,
      smoothDirac_neg_apply (hψf.differentiable one_ne_zero t), mul_add, mul_neg, map_add,
      map_neg, sub_eq_add_neg]
  rw [h1, h2, h3, h4, hψ0, sub_zero]

end CliffordAnalysis

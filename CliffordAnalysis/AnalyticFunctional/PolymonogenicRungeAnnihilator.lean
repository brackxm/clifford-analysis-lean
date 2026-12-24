/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.PolymonogenicAnalyticFunctionalsRepresentation
public import CliffordAnalysis.FunctionTheory.CK.CKKernelDerivatives

/-!
# Annihilating measures of `(k)`-monogenic functions

The measure-theoretic side of Runge's theorem for the solutions of `Dᵏ` [DB80b], in the CK model,
the paper's `k` written `k + 1`: `A = Cl_{0,n}`, `D = ∂₀ + ∑ eᵢ∂ᵢ` on `ℝ^{n+1}`, an `A`-valued
measure `μ = ∑_B e_B (μ_B⁺ − μ_B⁻)` carried by a compact `K` as in [DB80], `∫ dμ(x) f(x)` is
`ckMeasureIntegralRightCoords` and the right Cauchy transform `μ ∗ E_k` is
`ckCauchyTransformRightCoords`.

## Main results

* `ckMeasureConv`, `ckPartialWord_ckMeasureConv`, `ckPointRightDirac_iterate_ckMeasureConv` —
  `μ ∗ G(b) = ∫ dμ(x) G(b − x)` for a kernel `G` smooth off `0`, differentiated under the integral
  sign off `K`.
* `ckMeasureIntegralRightCoords_eq_zero_iff` — **[DB80b, Lemma 3.1]**: `μ` annihilates `M_k(K; A)`
  iff `μ ∗ E_k = 0` in `∁K`.
* `ckRungeX`, `ckRungePoles` — the functions `X_{l₁…l_q}` and the set `𝓡(a)` of the
  `((x₀ − a₀)ˢ/s!) X_{l₁…l_q}(x − a)`, `s < k`, the `(k)`-poles at `a`.
* `eqOn_zero_of_forall_ckRungePoles` — **the analytic continuation of the proofs of Lemma 3.3 and
  Theorem 4.1**: if `μ` annihilates `𝓡(a)`, `a ∉ K`, then `μ ∗ E_k = 0` on every preconnected open
  set off `K` through `a`.
* `exists_norm_sub_lt_of_forall_ckMeasure` — **the Hahn–Banach and Riesz theorems** of [DB80b]:
  `f` is a uniform limit on `K` of elements of a right `A`-module `S` once every `A`-valued
  measure on `K` annihilating `S` annihilates `f`.

## The argument

`μ ∗ E_k` is smooth and right `(k)`-monogenic off `K` [DB79, §4]; its reverse is left
`(k)`-monogenic, hence analytic [DB78, Theorem 2.2 (i)], and its Taylor coefficients at `a`
[DB78, Theorem 2.2 (ii)] are `∂^{p−s}((μ ∗ E_k) Dˢ)/∂x_{l₁}⋯∂x_{l_{p−s}}(a) =
∫ dμ(x) ∂^{p−s}E_{k−s}/∂x_{l₁}⋯∂x_{l_{p−s}}(a − x)`, multiples of `∫ dμ h`, `h ∈ 𝓡(a)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "rev" => CliffordAlgebra.reverse (Q := euclideanQuadraticForm n)
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## [DB80b, Proposition 2.1]: the left regular representation -/

/-- **The left regular representation `Θ(λ)`** [DB80b, §2, p. 201]: the `2ⁿ × 2ⁿ` real matrix of
`a ↦ λ a` in the basis `(e_A)` of `A`. -/
def cliffordLeftRegular (c : EuclideanCliffordAlgebra n) :
    Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  LinearMap.toMatrix (euclideanCliffordBasis n) (euclideanCliffordBasis n) (LinearMap.mulLeft ℝ c)

/-- `Θ(λ)ᵀ = Θ(λ̄)`: the coefficient `[ē_A λ e_B]₀` is the scalar part of its conjugate
`ē_B λ̄ e_A`. -/
theorem cliffordLeftRegular_transpose (c : EuclideanCliffordAlgebra n) :
    (cliffordLeftRegular c).transpose = cliffordLeftRegular (cliffordConj c) := by
  ext B A
  simp only [Matrix.transpose_apply, cliffordLeftRegular, LinearMap.toMatrix_apply,
    LinearMap.mulLeft_apply, euclideanCliffordBasis_repr_eq_cliffordScalarCoord,
    euclideanCliffordBasis_eq_monomial]
  rw [← cliffordScalarCoord_cliffordConj, cliffordConj_mul, cliffordConj_mul,
    cliffordConj_cliffordConj, mul_assoc]

/-- `Θ(λμ) = Θ(λ)Θ(μ)`. -/
theorem cliffordLeftRegular_mul (c d : EuclideanCliffordAlgebra n) :
    cliffordLeftRegular (c * d) = cliffordLeftRegular c * cliffordLeftRegular d := by
  rw [cliffordLeftRegular, cliffordLeftRegular, cliffordLeftRegular, ← LinearMap.toMatrix_mul,
    LinearMap.mulLeft_mul]
  rfl

/-- `Θ(r) = r I` for real `r`. -/
theorem cliffordLeftRegular_algebraMap (r : ℝ) :
    cliffordLeftRegular (algebraMap ℝ (EuclideanCliffordAlgebra n) r) = r • 1 := by
  rw [cliffordLeftRegular, show LinearMap.mulLeft ℝ (algebraMap ℝ (EuclideanCliffordAlgebra n) r) =
      r • LinearMap.id from LinearMap.ext fun a => by simp [Algebra.smul_def],
    map_smul, LinearMap.toMatrix_id]

/-- **[DB80b, Proposition 2.1], p. 201**: the system of differential equations associated with
`D` is strongly elliptic: with `Θ` the left regular representation, `Θ(e_j)` is skew-symmetric,
`Θ(e₀) = I`, and for the symbol `ξ = ξ₀ + ∑ ξⱼeⱼ` of `D`, `Θ(ξ)ᵀΘ(ξ) = Θ(ξ̄ξ) = |ξ|² I` and
`(det Θ(ξ))² = |ξ|^{2·2ⁿ}`, nonzero for `ξ ≠ 0`. -/
theorem cliffordLeftRegular_strongly_elliptic :
    (∀ j : Fin n, (cliffordLeftRegular (CliffordAlgebra.ι (euclideanQuadraticForm n)
      (standardBasisVector j))).transpose = -cliffordLeftRegular (CliffordAlgebra.ι
        (euclideanQuadraticForm n) (standardBasisVector j))) ∧
    cliffordLeftRegular (1 : EuclideanCliffordAlgebra n) = 1 ∧
    ∀ ξ : EuclideanPoint (n + 1),
      (cliffordLeftRegular (ckParavectorPoint ξ)).transpose *
        cliffordLeftRegular (ckParavectorPoint ξ) = euclideanNormSq ξ • 1 ∧
      (cliffordLeftRegular (ckParavectorPoint ξ)).det ^ 2 = euclideanNormSq ξ ^ (2 ^ n) := by
  have h1 : cliffordLeftRegular (1 : EuclideanCliffordAlgebra n) = 1 := by
    rw [← map_one (algebraMap ℝ (EuclideanCliffordAlgebra n)), cliffordLeftRegular_algebraMap,
      one_smul]
  have hsym : ∀ ξ : EuclideanPoint (n + 1),
      (cliffordLeftRegular (ckParavectorPoint ξ)).transpose *
        cliffordLeftRegular (ckParavectorPoint ξ) = euclideanNormSq ξ • 1 := fun ξ => by
    rw [cliffordLeftRegular_transpose, ← cliffordLeftRegular_mul, cliffordConj_ckParavectorPoint,
      ckParavectorConjLinear_mul_ckParavectorPoint, cliffordLeftRegular_algebraMap]
  refine ⟨fun j => ?_, h1, fun ξ => ⟨hsym ξ, ?_⟩⟩
  · rw [cliffordLeftRegular_transpose, cliffordConj_ι, ← neg_one_smul ℝ
      (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)),
      cliffordLeftRegular, show LinearMap.mulLeft ℝ ((-1 : ℝ) • CliffordAlgebra.ι
        (euclideanQuadraticForm n) (standardBasisVector j)) = (-1 : ℝ) • LinearMap.mulLeft ℝ
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)) from
        LinearMap.ext fun a => by simp, map_smul, neg_one_smul]
    rfl
  · have h := congrArg Matrix.det (hsym ξ)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_finset, Fintype.card_fin] at h
    rw [sq, h]

/-! ## Integrals over a measure carried by a compact set -/

section Carried

variable {ν : Measure (EuclideanPoint (n + 1))} {K : Set (EuclideanPoint (n + 1))}

private theorem restrict_eq_of_carried (hν : ν Kᶜ = 0) : ν.restrict K = ν :=
  Measure.restrict_eq_self_of_ae_mem ((measure_eq_zero_iff_ae_notMem.1 hν).mono fun _ hx => by
    simpa using hx)

private theorem integrable_of_continuousOn_carried [IsFiniteMeasure ν] (hK : IsCompact K)
    (hν : ν Kᶜ = 0) {E : Type*} [NormedAddCommGroup E] {f : EuclideanPoint (n + 1) → E}
    (hf : ContinuousOn f K) : Integrable f ν := by
  have h := hf.integrableOn_compact (μ := ν) hK
  rwa [IntegrableOn, restrict_eq_of_carried hν] at h

private theorem aestronglyMeasurable_of_continuousOn_carried (hK : IsCompact K) (hν : ν Kᶜ = 0)
    {E : Type*} [NormedAddCommGroup E] {f : EuclideanPoint (n + 1) → E}
    (hf : ContinuousOn f K) : AEStronglyMeasurable f ν := by
  have h := hf.aestronglyMeasurable (μ := ν) hK.measurableSet
  rwa [restrict_eq_of_carried hν] at h

/-- Off the support, `b − x` stays a positive distance from `0`: a ball about `b ∉ K` whose
differences with `K` lie in a compact set avoiding `0`. -/
private theorem exists_ball_sub_subset (hK : IsCompact K) {b : EuclideanPoint (n + 1)}
    (hb : b ∉ K) : ∃ δ > 0, ∃ C : Set (EuclideanPoint (n + 1)), IsCompact C ∧ C ⊆ {0}ᶜ ∧
      ∀ c ∈ ball b δ, ∀ x ∈ K, c - x ∈ C := by
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ > 0, ∀ x ∈ K, 2 * δ ≤ dist b x := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun x hx => hx.elim⟩
    have hpos : 0 < infDist b K := (hK.isClosed.notMem_iff_infDist_pos hne).1 hb
    exact ⟨infDist b K / 2, by positivity, fun x hx => by
      have := infDist_le_dist_of_mem (x := b) hx; linarith⟩
  refine ⟨δ, hδ, (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) => p.1 - p.2) ''
    (closedBall b δ ×ˢ K), ((isCompact_closedBall b δ).prod hK).image
      (continuous_fst.sub continuous_snd), ?_, fun c hc x hx =>
        ⟨(c, x), ⟨ball_subset_closedBall hc, hx⟩, rfl⟩⟩
  rintro _ ⟨⟨c, x⟩, ⟨hc, hx⟩, rfl⟩ h0
  have h0' : c = x := sub_eq_zero.1 (mem_singleton_iff.1 h0)
  have h1 := hδK x hx
  have h2 : dist c b ≤ δ := mem_closedBall.1 hc
  rw [h0'] at h2
  rw [dist_comm] at h1
  linarith

/-- **Differentiation under the integral sign**: for a finite measure `ν` carried by `K`, a kernel
`H` of class `C¹` off `0` and `b ∉ K`, `c ↦ ∫ H(c − x) dν(x)` has the derivative
`∫ dH(b − x) dν(x)` at `b`. -/
private theorem hasFDerivAt_integral_sub [IsFiniteMeasure ν] (hK : IsCompact K) (hν : ν Kᶜ = 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : EuclideanPoint (n + 1) → E} (hH : ContDiffOn ℝ 1 H {0}ᶜ) {b : EuclideanPoint (n + 1)}
    (hb : b ∉ K) :
    HasFDerivAt (fun c => ∫ x, H (c - x) ∂ν) (∫ x, fderiv ℝ H (b - x) ∂ν) b := by
  obtain ⟨δ, hδ, C, hC, hC0, hsub⟩ := exists_ball_sub_subset hK hb
  have hopen : IsOpen ({0}ᶜ : Set (EuclideanPoint (n + 1))) := isOpen_compl_singleton
  have hH' : ContinuousOn (fderiv ℝ H) {0}ᶜ := hH.continuousOn_fderiv_of_isOpen hopen le_rfl
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn (hH'.mono hC0)
  have hcont : ∀ c ∈ ball b δ, ContinuousOn (fun x => H (c - x)) K := fun c hc =>
    hH.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
      fun x hx => hC0 (hsub c hc x hx)
  have hcont' : ContinuousOn (fun x => fderiv ℝ H (b - x)) K :=
    hH'.comp (continuous_const.sub continuous_id).continuousOn
      fun x hx => hC0 (hsub b (mem_ball_self hδ) x hx)
  have hae : ∀ᵐ x ∂ν, x ∈ K := (measure_eq_zero_iff_ae_notMem.1 hν).mono fun _ hx => by
    simpa using hx
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F := fun c x => H (c - x)) (F' := fun c x => fderiv ℝ H (c - x)) (bound := fun _ => M)
    (ball_mem_nhds b hδ) ?_ ?_ ?_ ?_ (integrable_const (μ := ν) M) ?_
  · filter_upwards [ball_mem_nhds b hδ] with c hc
    exact aestronglyMeasurable_of_continuousOn_carried hK hν (hcont c hc)
  · exact integrable_of_continuousOn_carried hK hν (hcont b (mem_ball_self hδ))
  · exact aestronglyMeasurable_of_continuousOn_carried hK hν hcont'
  · filter_upwards [hae] with x hx c hc
    exact hM _ (hsub c hc x hx)
  · filter_upwards [hae] with x hx c hc
    have hd : DifferentiableAt ℝ H (c - x) :=
      (hH.differentiableOn one_ne_zero _ (hC0 (hsub c hc x hx))).differentiableAt
        (hopen.mem_nhds (hC0 (hsub c hc x hx)))
    have h := HasFDerivAt.comp (𝕜 := ℝ) c hd.hasFDerivAt ((hasFDerivAt_id (𝕜 := ℝ) c).sub_const x)
    rwa [ContinuousLinearMap.comp_id] at h

end Carried

/-! ## The measure convolution `μ ∗ G` -/

/-- **`μ ∗ G(b) = ∫ dμ(x) G(b − x)`**, the right Cauchy-type transform of the `A`-valued measure
`μ = ∑_B e_B (μ_B⁺ − μ_B⁻)` with the kernel `G`; for `G = E_k` this is `μ ∗ E_k`
(`ckMeasureConv_ckPolyFundamentalSolution`). -/
def ckMeasureConv (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    (G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (b : EuclideanPoint (n + 1)) :
    EuclideanCliffordAlgebra n :=
  (𝔈 n).symm (ckMeasureIntegralRightCoords μp μm fun x => G (b - x))

section Conv

variable (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
  [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)] {K : Set (EuclideanPoint (n + 1))}

omit [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)] in
/-- `μ ∗ E_k` is the right Cauchy transform. -/
theorem ckMeasureConv_ckPolyFundamentalSolution (k : ℕ) (b : EuclideanPoint (n + 1)) :
    𝔈 n (ckMeasureConv μp μm (ckPolyFundamentalSolution n k) b) =
      ckCauchyTransformRightCoords k μp μm b := by
  rw [ckMeasureConv, LinearEquiv.apply_symm_apply]
  rfl

omit [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)] in
/-- `∫ dμ (c h) = c ∫ dμ h` for real `c`. -/
theorem ckMeasureIntegralRightCoords_smul (c : ℝ)
    (h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    ckMeasureIntegralRightCoords μp μm (fun x => c • h x) =
      c • ckMeasureIntegralRightCoords μp μm h := by
  simp only [ckMeasureIntegralRightCoords, mul_smul_comm, map_smul, integral_smul, smul_sub,
    Finset.smul_sum]

omit [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)] in
/-- `∫ dμ (h c) = (∫ dμ h) c`, for `h` with coordinates integrable against each part of `μ`. -/
theorem ckMeasureIntegralRightCoords_mul_const
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hp : ∀ s, Integrable (fun x => 𝔈 n (euclideanCliffordMonomial n s * h x)) (μp s))
    (hm : ∀ s, Integrable (fun x => 𝔈 n (euclideanCliffordMonomial n s * h x)) (μm s))
    (c : EuclideanCliffordAlgebra n) :
    ckMeasureIntegralRightCoords μp μm (fun x => h x * c) =
      cliffordCoordMulRight c (ckMeasureIntegralRightCoords μp μm h) := by
  have hpt : ∀ x s, 𝔈 n (euclideanCliffordMonomial n s * (h x * c)) =
      cliffordCoordMulRight c (𝔈 n (euclideanCliffordMonomial n s * h x)) := fun x s => by
    rw [cliffordCoordMulRight_apply, mul_assoc]
  simp only [ckMeasureIntegralRightCoords, hpt, map_sum, map_sub]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ContinuousLinearMap.integral_comp_comm _ (hp s),
    ContinuousLinearMap.integral_comp_comm _ (hm s)]

omit [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)] in
/-- `∫ dμ (h₁ + h₂) = ∫ dμ h₁ + ∫ dμ h₂` for integrable `h₁`, `h₂`. -/
theorem ckMeasureIntegralRightCoords_add {h₁ h₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hp₁ : ∀ s, Integrable (fun x => 𝔈 n (euclideanCliffordMonomial n s * h₁ x)) (μp s))
    (hm₁ : ∀ s, Integrable (fun x => 𝔈 n (euclideanCliffordMonomial n s * h₁ x)) (μm s))
    (hp₂ : ∀ s, Integrable (fun x => 𝔈 n (euclideanCliffordMonomial n s * h₂ x)) (μp s))
    (hm₂ : ∀ s, Integrable (fun x => 𝔈 n (euclideanCliffordMonomial n s * h₂ x)) (μm s)) :
    ckMeasureIntegralRightCoords μp μm (fun x => h₁ x + h₂ x) =
      ckMeasureIntegralRightCoords μp μm h₁ + ckMeasureIntegralRightCoords μp μm h₂ := by
  simp only [ckMeasureIntegralRightCoords, mul_add, map_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_add (hp₁ s) (hp₂ s), integral_add (hm₁ s) (hm₂ s)]
  abel

/-- Functions with coordinates continuous on `K` are integrable against a measure carried by
`K`. -/
theorem integrable_monomial_mul_of_continuousOn (hK : IsCompact K)
    {ν : Measure (EuclideanPoint (n + 1))} [IsFiniteMeasure ν] (hν : ν Kᶜ = 0)
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : ContinuousOn (fun x => 𝔈 n (h x)) K) (s : Finset (Fin n)) :
    Integrable (fun x => 𝔈 n (euclideanCliffordMonomial n s * h x)) ν := by
  refine integrable_of_continuousOn_carried hK hν ?_
  simp only [← cliffordCoordMulLeft_apply]
  exact (cliffordCoordMulLeft _).continuous.comp_continuousOn hh

omit [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)] in
/-- The integral sees `h` on `K` only. -/
theorem ckMeasureIntegralRightCoords_congr (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0)
    {h₁ h₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (h : EqOn h₁ h₂ K) :
    ckMeasureIntegralRightCoords μp μm h₁ = ckMeasureIntegralRightCoords μp μm h₂ := by
  have hc : ∀ (ν : Measure (EuclideanPoint (n + 1))), ν Kᶜ = 0 → ∀ s,
      ∫ x, 𝔈 n (euclideanCliffordMonomial n s * h₁ x) ∂ν =
        ∫ x, 𝔈 n (euclideanCliffordMonomial n s * h₂ x) ∂ν := fun ν hν s =>
    integral_congr_ae ((measure_eq_zero_iff_ae_notMem.1 hν).mono fun x hx => by
      simp only
      rw [h (by simpa using hx)])
  simp only [ckMeasureIntegralRightCoords, hc _ (hKs _).1, hc _ (hKs _).2]

variable {μp μm}

/-- **The partial derivatives of `μ ∗ G`** off `K`: `∂ⱼ(μ ∗ G)(b) = (μ ∗ ∂ⱼG)(b)`, for `G` of
class `C¹` off `0`. -/
theorem ckPartial_ckMeasureConv (hK : IsCompact K) (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0)
    {G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hG : ContDiffOn ℝ 1 (fun y => 𝔈 n (G y)) {0}ᶜ) {b : EuclideanPoint (n + 1)} (hb : b ∉ K)
    (j : Fin (n + 1)) :
    ckPartial j (ckMeasureConv μp μm G) b = ckMeasureConv μp μm (ckPartial j G) b := by
  set L : Finset (Fin n) → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
    fun s => cliffordCoordMulLeft (euclideanCliffordMonomial n s)
  have hH : ∀ s, ContDiffOn ℝ 1 (fun y => L s (𝔈 n (G y))) {0}ᶜ := fun s =>
    (L s).contDiff.comp_contDiffOn hG
  have hfd : ∀ s, ∀ y ∈ ({0}ᶜ : Set (EuclideanPoint (n + 1))),
      fderiv ℝ (fun y => L s (𝔈 n (G y))) y = (L s).comp (fderiv ℝ (fun y => 𝔈 n (G y)) y) :=
    fun s y hy => ((L s).hasFDerivAt.comp y ((hG.differentiableOn one_ne_zero y hy).differentiableAt
      (isOpen_compl_singleton.mem_nhds hy)).hasFDerivAt).fderiv
  have hcoord : (fun c => 𝔈 n (ckMeasureConv μp μm G c)) = ∑ s : Finset (Fin n),
      ((fun c => ∫ x, L s (𝔈 n (G (c - x))) ∂μp s) - fun c => ∫ x, L s (𝔈 n (G (c - x))) ∂μm s) := by
    funext c
    rw [Finset.sum_apply]
    simp only [Pi.sub_apply, ckMeasureConv, LinearEquiv.apply_symm_apply,
      ckMeasureIntegralRightCoords, L, cliffordCoordMulLeft_apply]
  have hD := HasFDerivAt.sum (u := Finset.univ) fun s _ =>
    (hasFDerivAt_integral_sub hK (hKs s).1 (hH s) hb).sub
      (hasFDerivAt_integral_sub hK (hKs s).2 (hH s) hb)
  have hint : ∀ (ν : Measure (EuclideanPoint (n + 1))) [IsFiniteMeasure ν], ν Kᶜ = 0 → ∀ s,
      (∫ x, fderiv ℝ (fun y => L s (𝔈 n (G y))) (b - x) ∂ν) (standardBasisVector j) =
        ∫ x, 𝔈 n (euclideanCliffordMonomial n s * ckPartial j G (b - x)) ∂ν := by
    intro ν _ hν s
    obtain ⟨δ, hδ, C, hC, hC0, hsub⟩ := exists_ball_sub_subset hK hb
    have hcont : ContinuousOn (fun x => fderiv ℝ (fun y => L s (𝔈 n (G y))) (b - x)) K :=
      ((hH s).continuousOn_fderiv_of_isOpen isOpen_compl_singleton le_rfl).comp
        (continuous_const.sub continuous_id).continuousOn
          fun x hx => hC0 (hsub b (mem_ball_self hδ) x hx)
    rw [ContinuousLinearMap.integral_apply (integrable_of_continuousOn_carried hK hν hcont)]
    refine integral_congr_ae ((measure_eq_zero_iff_ae_notMem.1 hν).mono fun x hx => ?_)
    have hx' : b - x ∈ ({0}ᶜ : Set (EuclideanPoint (n + 1))) :=
      hC0 (hsub b (mem_ball_self hδ) x (by simpa using hx))
    simp only
    rw [hfd s _ hx', ContinuousLinearMap.comp_apply, ← coords_ckPartial]
    exact cliffordCoordMulLeft_apply _ _
  rw [ckPartial, hcoord, hD.fderiv, sum_apply, ckMeasureConv]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sub_apply, hint _ (hKs s).1, hint _ (hKs s).2]

omit [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)] in
/-- `μ ∗ G` sees `G` off `0` only, at points off `K`. -/
theorem ckMeasureConv_congr (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0)
    {G₁ G₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (h : EqOn G₁ G₂ {0}ᶜ)
    {b : EuclideanPoint (n + 1)} (hb : b ∉ K) :
    ckMeasureConv μp μm G₁ b = ckMeasureConv μp μm G₂ b := by
  rw [ckMeasureConv, ckMeasureConv, ckMeasureIntegralRightCoords_congr μp μm hKs
    (h₂ := fun x => G₂ (b - x)) fun x hx => h (by
      rw [mem_compl_singleton_iff, sub_ne_zero]
      rintro rfl
      exact hb hx)]

/-- Functions agreeing on an open set have the same partial derivatives there. -/
theorem ckPartialWord_eqOn {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) {r : ℕ}
    (w : Fin r → Fin (n + 1)) {F₁ F₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (h : EqOn F₁ F₂ U) : EqOn (ckPartialWord w F₁) (ckPartialWord w F₂) U := by
  induction r generalizing F₁ F₂ with
  | zero => exact h
  | succ r ih =>
    refine ih (Fin.tail w) fun y hy => ?_
    simp only [ckPartial]
    have he : (fun y => 𝔈 n (F₁ y)) =ᶠ[𝓝 y] fun y => 𝔈 n (F₂ y) :=
      Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => by simp only [h hz]
    rw [he.fderiv_eq]

/-- **The partial derivatives of `μ ∗ G` of every order** off `K`:
`∂_{w}(μ ∗ G) = μ ∗ ∂_{w}G` for `G` smooth off `0`. -/
theorem ckPartialWord_ckMeasureConv (hK : IsCompact K) (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0)
    {r : ℕ} (w : Fin r → Fin (n + 1)) {G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hG : ContDiffOn ℝ ∞ (fun y => 𝔈 n (G y)) {0}ᶜ) :
    EqOn (ckPartialWord w (ckMeasureConv μp μm G)) (ckMeasureConv μp μm (ckPartialWord w G))
      Kᶜ := by
  induction r generalizing G with
  | zero => exact fun _ _ => rfl
  | succ r ih =>
    intro b hb
    have h1 : EqOn (ckPartial (w 0) (ckMeasureConv μp μm G))
        (ckMeasureConv μp μm (ckPartial (w 0) G)) Kᶜ := fun c hc =>
      ckPartial_ckMeasureConv hK hKs (hG.of_le (by exact_mod_cast le_top)) hc (w 0)
    change ckPartialWord (Fin.tail w) (ckPartial (w 0) (ckMeasureConv μp μm G)) b =
      ckMeasureConv μp μm (ckPartialWord (Fin.tail w) (ckPartial (w 0) G)) b
    rw [ckPartialWord_eqOn hK.isClosed.isOpen_compl (Fin.tail w) h1 hb]
    exact ih (Fin.tail w) (contDiffOn_coords_ckPartial isOpen_compl_singleton hG (w 0)) hb

/-- `μ ∗ G` has coordinates continuous off `K` for `G` continuous off `0`. -/
theorem integrable_conv_kernel (hK : IsCompact K) {ν : Measure (EuclideanPoint (n + 1))}
    [IsFiniteMeasure ν] (hν : ν Kᶜ = 0) {G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hG : ContinuousOn (fun y => 𝔈 n (G y)) {0}ᶜ) {b : EuclideanPoint (n + 1)} (hb : b ∉ K)
    (s : Finset (Fin n)) :
    Integrable (fun x => 𝔈 n (euclideanCliffordMonomial n s * G (b - x))) ν :=
  integrable_monomial_mul_of_continuousOn hK hν (hG.comp
    (continuous_const.sub continuous_id).continuousOn fun x hx => by
      change b - x ∈ ({0}ᶜ : Set (EuclideanPoint (n + 1)))
      rw [mem_compl_singleton_iff, sub_ne_zero]
      rintro rfl
      exact hb hx) s

/-- `μ ∗ (G₁ + G₂) = μ ∗ G₁ + μ ∗ G₂` off `K`, for kernels continuous off `0`. -/
theorem ckMeasureConv_add (hK : IsCompact K) (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0)
    {G₁ G₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (h₁ : ContinuousOn (fun y => 𝔈 n (G₁ y)) {0}ᶜ) (h₂ : ContinuousOn (fun y => 𝔈 n (G₂ y)) {0}ᶜ)
    {b : EuclideanPoint (n + 1)} (hb : b ∉ K) :
    ckMeasureConv μp μm (fun y => G₁ y + G₂ y) b =
      ckMeasureConv μp μm G₁ b + ckMeasureConv μp μm G₂ b := by
  apply (𝔈 n).injective
  rw [map_add]
  simp only [ckMeasureConv, LinearEquiv.apply_symm_apply]
  exact ckMeasureIntegralRightCoords_add μp μm
    (fun s => integrable_conv_kernel hK (hKs s).1 h₁ hb s)
    (fun s => integrable_conv_kernel hK (hKs s).2 h₁ hb s)
    (fun s => integrable_conv_kernel hK (hKs s).1 h₂ hb s)
    (fun s => integrable_conv_kernel hK (hKs s).2 h₂ hb s)

/-- `μ ∗ ∑ᵢ Gᵢ = ∑ᵢ μ ∗ Gᵢ` off `K`. -/
theorem ckMeasureConv_sum (hK : IsCompact K) (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) {ι : Type*}
    (t : Finset ι) {G : ι → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hG : ∀ i ∈ t, ContinuousOn (fun y => 𝔈 n (G i y)) {0}ᶜ) {b : EuclideanPoint (n + 1)}
    (hb : b ∉ K) :
    ckMeasureConv μp μm (fun y => ∑ i ∈ t, G i y) b = ∑ i ∈ t, ckMeasureConv μp μm (G i) b := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply (𝔈 n).injective
    simp [ckMeasureConv, ckMeasureIntegralRightCoords]
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    rw [ckMeasureConv_add hK hKs (hG i (Finset.mem_insert_self i t)) ?_ hb,
      ih fun j hj => hG j (Finset.mem_insert_of_mem hj)]
    simp only [map_sum]
    exact continuousOn_finsetSum _ fun j hj => hG j (Finset.mem_insert_of_mem hj)

/-- `μ ∗ (G c) = (μ ∗ G) c` off `K`. -/
theorem ckMeasureConv_mul_const (hK : IsCompact K) (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0)
    {G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hG : ContinuousOn (fun y => 𝔈 n (G y)) {0}ᶜ) {b : EuclideanPoint (n + 1)} (hb : b ∉ K)
    (c : EuclideanCliffordAlgebra n) :
    ckMeasureConv μp μm (fun y => G y * c) b = ckMeasureConv μp μm G b * c := by
  apply (𝔈 n).injective
  rw [← cliffordCoordMulRight_apply]
  simp only [ckMeasureConv, LinearEquiv.apply_symm_apply]
  exact ckMeasureIntegralRightCoords_mul_const μp μm
    (fun s => integrable_conv_kernel hK (hKs s).1 hG hb s)
    (fun s => integrable_conv_kernel hK (hKs s).2 hG hb s) c

/-- **The right Dirac operator on `μ ∗ G`** off `K`: `(μ ∗ G) D = μ ∗ (G D)`. -/
theorem ckPointRightDirac_ckMeasureConv (hK : IsCompact K) (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0)
    {G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hG : ContDiffOn ℝ 1 (fun y => 𝔈 n (G y)) {0}ᶜ) {b : EuclideanPoint (n + 1)} (hb : b ∉ K) :
    ckPointRightDirac (ckMeasureConv μp μm G) b = ckMeasureConv μp μm (ckPointRightDirac G) b := by
  have hc : ∀ j, ContinuousOn (fun y => 𝔈 n (ckPartial j G y)) {0}ᶜ := fun j => by
    simp only [coords_ckPartial]
    exact (hG.continuousOn_fderiv_of_isOpen isOpen_compl_singleton le_rfl).clm_apply
      continuousOn_const
  have hci : ∀ (i : Fin n), ContinuousOn
      (fun y => 𝔈 n (ckPartial i.succ G y * ιₙ (standardBasisVector i))) {0}ᶜ := fun i => by
    simp only [← cliffordCoordMulRight_apply]
    exact (cliffordCoordMulRight _).continuous.comp_continuousOn (hc i.succ)
  have hsum : ContinuousOn (fun y => 𝔈 n (∑ i : Fin n,
      ckPartial i.succ G y * ιₙ (standardBasisVector i))) {0}ᶜ := by
    simp only [map_sum]
    exact continuousOn_finsetSum _ fun i _ => hci i
  simp only [ckPointRightDirac, ckPartial_ckMeasureConv hK hKs hG hb]
  rw [show ckPointRightDirac G = fun y => ckPartial 0 G y + ∑ i : Fin n, ckPartial i.succ G y *
      ιₙ (standardBasisVector i) from rfl,
    ckMeasureConv_add hK hKs (hc 0) hsum hb, ckMeasureConv_sum hK hKs _ (fun i _ => hci i) hb]
  simp only [ckMeasureConv_mul_const hK hKs (hc _) hb]

/-- **`(μ ∗ G) Dʲ = μ ∗ (G Dʲ)`** off `K`, for `G` smooth off `0`. -/
theorem ckPointRightDirac_iterate_ckMeasureConv (hK : IsCompact K)
    (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) (j : ℕ)
    {G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hG : ContDiffOn ℝ ∞ (fun y => 𝔈 n (G y)) {0}ᶜ) :
    EqOn (ckPointRightDirac^[j] (ckMeasureConv μp μm G))
      (ckMeasureConv μp μm (ckPointRightDirac^[j] G)) Kᶜ := by
  have hs : ∀ i, ContDiffOn ℝ ∞ (fun y => 𝔈 n ((ckPointRightDirac^[i] G) y)) {0}ᶜ := fun i =>
    contDiffOn_infty.2 fun m => contDiffOn_ckPointRightDirac_iterate i isOpen_compl_singleton
      (hG.of_le (by exact_mod_cast le_top))
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j ih =>
    intro b hb
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 : ckPointRightDirac (ckPointRightDirac^[j] (ckMeasureConv μp μm G)) b =
        ckPointRightDirac (ckMeasureConv μp μm (ckPointRightDirac^[j] G)) b := by
      simp only [ckPointRightDirac, ckPartial]
      congr 1
      · rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem
          (hK.isClosed.isOpen_compl.mem_nhds hb) fun z hz => by rw [ih hz])]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem
          (hK.isClosed.isOpen_compl.mem_nhds hb) fun z hz => by rw [ih hz])]
    rw [h1]
    exact ckPointRightDirac_ckMeasureConv hK hKs ((hs j).of_le (by exact_mod_cast le_top)) hb

end Conv

/-! ## [DB80b, Lemma 3.1] -/

/-- **`M_k(K; A)`** [DB80b, Definition 3.1, p. 202]: the functions `(k+1)`-monogenic in an open
neighbourhood of `K`. -/
def ckPolymonogenicNhdSet (k : ℕ) (K : Set (EuclideanPoint (n + 1))) :
    Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :=
  {f | ∃ W, IsOpen W ∧ K ⊆ W ∧ f ∈ ckPolymonogenicSet k W}

section Lemma31

variable (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
  [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)] {K : Set (EuclideanPoint (n + 1))}

/-- The direction "if" of [DB80b, Lemma 3.1]: `μ ∗ E_k = 0` off `K` makes `μ` annihilate
`M_k(K; A)`: `∫ dμ f = ∫ t_μ Dᵏ(fφ)` [DB80, (3.1)], with `t_μ = ±μ ∗ E_k = 0` off `K` and
`Dᵏ(fφ) = Dᵏf = 0` near `K`. -/
theorem ckMeasureIntegralRightCoords_eq_zero_of_eqOn (k : ℕ) (hK : IsCompact K)
    (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0)
    (h0 : ∀ a ∉ K, ckCauchyTransformRightCoords k μp μm a = 0)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicNhdSet k K) :
    ckMeasureIntegralRightCoords μp μm f = 0 := by
  obtain ⟨W, hW, hKW, hfW⟩ := hf
  obtain ⟨φ, hφ⟩ := exists_mem_fantappieCutoffs hK hW hKW
  rw [ckMeasureIntegralRightCoords_eq_ckFantappiePairing μp μm hK hKs hW hfW hφ, ckFantappiePairing]
  obtain ⟨-, -, -, V, hV, hKV, hφV⟩ := hφ
  have hz : ∀ t, ckMeasureIndicatrix k μp μm t *
      (ckPointDirac^[k + 1] fun z => φ z • f z) t = 0 := fun t => by
    by_cases ht : t ∈ K
    · rw [ckPointDirac_iterate_smul_eq_of_eqOn_one hV hφV (hKV ht), hfW.2 (hKW ht), Pi.zero_apply,
        mul_zero]
    · rw [ckMeasureIndicatrix_eq, h0 t ht, map_zero, smul_zero, zero_mul]
  simp only [hz, map_zero, integral_zero]

/-- **[DB80b, Lemma 3.1], p. 202**: an `A`-valued measure `μ` carried by the compact `K`
annihilates `M_k(K; A)`, `∫ dμ(x) f(x) = 0` for all `f ∈ M_k(K; A)`, iff `μ ∗ E_k = 0` in `∁K`. -/
theorem forall_ckMeasureIntegralRightCoords_eq_zero_iff (k : ℕ) (hK : IsCompact K)
    (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) :
    (∀ f ∈ ckPolymonogenicNhdSet k K, ckMeasureIntegralRightCoords μp μm f = 0) ↔
      ∀ a ∉ K, ckCauchyTransformRightCoords k μp μm a = 0 := by
  refine ⟨fun h a ha => ?_, fun h f hf => ckMeasureIntegralRightCoords_eq_zero_of_eqOn μp μm k hK
    hKs h hf⟩
  have hmem : (fun x => ckPolyFundamentalSolution n k (x - a)) ∈ ckPolymonogenicNhdSet k K :=
    ⟨{a}ᶜ, isOpen_compl_singleton, fun x hx hxa => ha (hxa ▸ hx),
      ckPolyFundamentalSolution_sub_mem_ckPolymonogenicSet k a⟩
  have hneg : (fun x => ckPolyFundamentalSolution n k (a - x)) =
      fun x => (-1 : ℝ) ^ (k + 1) • ckPolyFundamentalSolution n k (x - a) := funext fun x => by
    rw [← neg_sub, ckPolyFundamentalSolution_neg]
  change ckMeasureIntegralRightCoords μp μm (fun x => ckPolyFundamentalSolution n k (a - x)) = 0
  rw [hneg, ckMeasureIntegralRightCoords_smul, h _ hmem, smul_zero]

end Lemma31

/-! ## The `(k)`-poles `𝓡(a)` -/

/-- **`X_{l₁…l_q}(x) = ∂^q/∂u_{l₁}⋯∂u_{l_q} ((ū − x̄)/ρ^{m+1})|_{u=0}`**, `ρ = |u − x|`
[DB80b, Remark 3, p. 205]: `u ↦ (ū − x̄)/ρ^{m+1}` is the unnormalized Cauchy kernel at `u − x`
(`ckCauchyKernelPoint`). -/
def ckRungeX {q : ℕ} (l : Fin q → Fin n) (x : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  ckPartialWord (Fin.succ ∘ l) (fun u => ckCauchyKernelPoint n (u - x)) 0

/-- **`𝓡(a)`** [DB80b, p. 205]: the functions `((x₀ − a₀)ˢ/s!) X_{l₁…l_q}(x − a)`, `s ≤ k` (the
paper's `p ∈ ℕ`, `0 ≤ s ≤ min(p, k − 1)`, `q = p − s`, its `k` being our `k + 1`). -/
def ckRungePoles (k : ℕ) (a : EuclideanPoint (n + 1)) :
    Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :=
  {h | ∃ s ≤ k, ∃ (q : ℕ) (l : Fin q → Fin n),
    h = fun x => ckAxisMonomial s (x - a) • ckRungeX l (x - a)}

/-- Translating the argument commutes with the partial derivatives. -/
theorem ckPartialWord_comp_sub {r : ℕ} (w : Fin r → Fin (n + 1))
    (G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (a : EuclideanPoint (n + 1)) :
    ckPartialWord w (fun z => G (z - a)) = fun y => ckPartialWord w G (y - a) := by
  induction r generalizing G with
  | zero => rfl
  | succ r ih =>
    change ckPartialWord (Fin.tail w) (ckPartial (w 0) fun z => G (z - a)) = _
    rw [show ckPartial (w 0) (fun z => G (z - a)) = fun z => ckPartial (w 0) G (z - a) from
      funext fun y => ckPartial_comp_sub (w 0) G a y, ih]
    rfl

/-- `X_{l}(x) = ∂_{l}(ū ↦ ū/|u|^{m+1})(−x)`. -/
theorem ckRungeX_eq {q : ℕ} (l : Fin q → Fin n) (x : EuclideanPoint (n + 1)) :
    ckRungeX l x = ckPartialWord (Fin.succ ∘ l) (ckCauchyKernelPoint n) (-x) := by
  rw [ckRungeX, ckPartialWord_comp_sub]
  simp only [zero_sub]

/-- A real factor depending on `x₀` only passes through the spatial derivatives. -/
private theorem fderiv_ckAxisMonomial_succ (r : ℕ) (i : Fin n) (y : EuclideanPoint (n + 1)) :
    fderiv ℝ (ckAxisMonomial (n := n) r) y (standardBasisVector i.succ) = 0 := by
  rcases r with _ | r
  · rw [show ckAxisMonomial (n := n) 0 = fun _ => 1 from funext ckAxisMonomial_zero]
    simp
  · rw [(hasFDerivAt_ckAxisMonomial_succ r y).fderiv, smul_apply]
    simp [standardBasisVector_succ_apply_zero]

private theorem ckPartial_succ_smul {φ : EuclideanPoint (n + 1) → ℝ}
    (hφ : ∀ y, DifferentiableAt ℝ φ y) (hφ0 : ∀ (i : Fin n) y, fderiv ℝ φ y (standardBasisVector i.succ) = 0)
    {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {y : EuclideanPoint (n + 1)}
    (hF : DifferentiableAt ℝ (fun z => 𝔈 n (F z)) y) (i : Fin n) :
    ckPartial i.succ (fun z => φ z • F z) y = φ y • ckPartial i.succ F y := by
  apply (𝔈 n).injective
  simp only [coords_ckPartial, map_smul]
  rw [fderiv_fun_smul (hφ y) hF]
  simp [hφ0]

/-- **Spatial derivatives of `φ F`**, `φ` real depending on `x₀` only: `∂_{l}(φ F) = φ ∂_{l}F` on
an open set where `F` is smooth. -/
private theorem ckPartialWord_succ_smul {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    {φ : EuclideanPoint (n + 1) → ℝ} (hφ : ∀ y, DifferentiableAt ℝ φ y)
    (hφ0 : ∀ (i : Fin n) y, fderiv ℝ φ y (standardBasisVector i.succ) = 0) {q : ℕ}
    (l : Fin q → Fin n) {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ContDiffOn ℝ ∞ (fun z => 𝔈 n (F z)) U) :
    EqOn (ckPartialWord (Fin.succ ∘ l) fun z => φ z • F z)
      (fun z => φ z • ckPartialWord (Fin.succ ∘ l) F z) U := by
  induction q generalizing F with
  | zero => exact fun _ _ => rfl
  | succ q ih =>
    intro y hy
    have h1 : EqOn (ckPartial (l 0).succ fun z => φ z • F z)
        (fun z => φ z • ckPartial (l 0).succ F z) U := fun z hz =>
      ckPartial_succ_smul hφ hφ0 ((hF.differentiableOn (by simp) z hz).differentiableAt
        (hU.mem_nhds hz)) (l 0)
    change ckPartialWord (Fin.tail (Fin.succ ∘ l)) (ckPartial (l 0).succ fun z => φ z • F z) y =
      φ y • ckPartialWord (Fin.tail (Fin.succ ∘ l)) (ckPartial (l 0).succ F) y
    rw [ckPartialWord_eqOn hU _ h1 hy]
    exact ih (Fin.tail l) (contDiffOn_coords_ckPartial hU hF _) hy

private theorem contDiffOn_ckCauchyKernelPoint (hn : 1 ≤ n) :
    ContDiffOn ℝ ∞ (fun y => 𝔈 n (ckCauchyKernelPoint n y)) {0}ᶜ := by
  have hσ : (sphereMeasure (n + 1)).real univ ≠ 0 := (sphereMeasure_real_univ_pos (by omega)).ne'
  have h : (fun y => 𝔈 n (ckCauchyKernelPoint n y)) =
      fun y => (sphereMeasure (n + 1)).real univ • 𝔈 n (ckPolyFundamentalSolution n 0 y) :=
    funext fun y => by
      rw [ckPolyFundamentalSolution_zero, ckFundamentalSolution, map_smul, smul_smul,
        mul_inv_cancel₀ hσ, one_smul]
  rw [h]
  exact (contDiffOn_ckPolyFundamentalSolution 0).const_smul _

/-- **The spatial derivatives of `E_{r+1}`** [DB80b, p. 206]: off `0`,
`∂^q E_{r+1}/∂x_{l₁}⋯∂x_{l_q} = (1/ω_{m+1}) (x₀ʳ/r!) X_{l₁…l_q}(−x)`, `X` read at `−x` as in
`ckRungeX_eq`. -/
theorem ckPartialWord_succ_ckPolyFundamentalSolution (hn : 1 ≤ n) (r : ℕ) {q : ℕ}
    (l : Fin q → Fin n) {y : EuclideanPoint (n + 1)} (hy : y ≠ 0) :
    ckPartialWord (Fin.succ ∘ l) (ckPolyFundamentalSolution n r) y =
      ((sphereMeasure (n + 1)).real univ)⁻¹ • (ckAxisMonomial r y • ckRungeX l (-y)) := by
  have hφ : ∀ y, DifferentiableAt ℝ (fun z : EuclideanPoint (n + 1) =>
      ((sphereMeasure (n + 1)).real univ)⁻¹ * ckAxisMonomial r z) y := fun y =>
    ((contDiff_ckAxisMonomial r).differentiable (by simp) y).const_mul _
  have hφ0 : ∀ (i : Fin n) y, fderiv ℝ (fun z : EuclideanPoint (n + 1) =>
      ((sphereMeasure (n + 1)).real univ)⁻¹ * ckAxisMonomial r z) y
        (standardBasisVector i.succ) = 0 := fun i y => by
    rw [fderiv_const_mul ((contDiff_ckAxisMonomial r).differentiable (by simp) y),
      smul_apply, fderiv_ckAxisMonomial_succ, smul_zero]
  have hE : ckPolyFundamentalSolution n r = fun z =>
      (((sphereMeasure (n + 1)).real univ)⁻¹ * ckAxisMonomial r z) • ckCauchyKernelPoint n z :=
    funext fun z => by rw [ckPolyFundamentalSolution, ckFundamentalSolution, smul_smul, mul_comm]
  rw [hE, ckPartialWord_succ_smul isOpen_compl_singleton hφ hφ0 l
    (contDiffOn_ckCauchyKernelPoint hn) hy, ckRungeX_eq, neg_neg]
  simp only [mul_smul]

theorem ckAxisMonomial_neg (r : ℕ) (y : EuclideanPoint (n + 1)) :
    ckAxisMonomial r (-y) = (-1 : ℝ) ^ r * ckAxisMonomial r y := by
  show (-y 0) ^ r / _ = _
  rw [neg_pow, ckAxisMonomial, mul_div_assoc]

/-- `∂^q E_{r+1}/∂x_{l₁}⋯∂x_{l_q}(a − x)` is a real multiple of an element of `𝓡(a)`. -/
theorem ckPartialWord_succ_ckPolyFundamentalSolution_sub (hn : 1 ≤ n) (r : ℕ) {q : ℕ}
    (l : Fin q → Fin n) {a x : EuclideanPoint (n + 1)} (hax : a ≠ x) :
    ckPartialWord (Fin.succ ∘ l) (ckPolyFundamentalSolution n r) (a - x) =
      (((sphereMeasure (n + 1)).real univ)⁻¹ * (-1 : ℝ) ^ r) •
        (ckAxisMonomial r (x - a) • ckRungeX l (x - a)) := by
  rw [ckPartialWord_succ_ckPolyFundamentalSolution hn r l (sub_ne_zero.2 hax), neg_sub,
    ← neg_sub x a, ckAxisMonomial_neg, mul_smul, smul_smul]

/-- **The display of [DB80b, p. 206] as printed is false**: the printed
`∂^{p−s}DˢE_k/∂x_{l₁}⋯∂x_{l_{p−s}} = (1/ω_{m+1}) (x₀^{k−s−1}/(k−s−1)!) X_{l₁…l_{p−s}}` fails for
`k = 1`, `p = s = 0` at `x = e₀`: there `E₁(e₀) = (1/ω) ē₀/|e₀|^{m+1}` while
`X(e₀) = (0̄ − ē₀)/|e₀|^{m+1} = −ē₀`; the correct factor is `X(−x)`
(`ckPartialWord_succ_ckPolyFundamentalSolution`), `(−1)^{p−s+1} X(x)`. -/
theorem not_forall_ckPartialWord_ckPolyFundamentalSolution_printed (hn : 1 ≤ n) :
    ¬ ∀ (k s : ℕ), s ≤ k → ∀ (q : ℕ) (l : Fin q → Fin n) (x : EuclideanPoint (n + 1)), x ≠ 0 →
      ckPartialWord (Fin.succ ∘ l) (ckPointDirac^[s] (ckPolyFundamentalSolution n k)) x =
        ((sphereMeasure (n + 1)).real univ)⁻¹ • (ckAxisMonomial (k - s) x • ckRungeX l x) := by
  intro h
  set x : EuclideanPoint (n + 1) := standardBasisVector 0
  have hx : x ≠ 0 := fun h0 => by simpa [x, standardBasisVector] using congrFun h0 0
  have h0 := h 0 0 le_rfl 0 Fin.elim0 x hx
  have hσ : (sphereMeasure (n + 1)).real univ ≠ 0 := (sphereMeasure_real_univ_pos (by omega)).ne'
  have hC : ckCauchyKernelPoint n x ≠ 0 := fun hC => by
    have := ckToVector_ckCauchyKernelPoint (n := n) x
    rw [hC, map_zero, eq_comm, neg_eq_zero] at this
    exact cauchyKernel_ne_zero (n := n + 1) 0 this
  have hodd : ckCauchyKernelPoint n (-x) = -ckCauchyKernelPoint n x := by
    have := ckFundamentalSolution_neg (n := n) x
    rw [ckFundamentalSolution, ckFundamentalSolution, ← smul_neg] at this
    exact smul_right_injective _ (inv_ne_zero hσ) this
  rw [ckRungeX_eq] at h0
  change ckPolyFundamentalSolution n 0 x = ((sphereMeasure (n + 1)).real univ)⁻¹ •
    (ckAxisMonomial 0 x • ckCauchyKernelPoint n (-x)) at h0
  rw [ckPolyFundamentalSolution_zero, ckAxisMonomial_zero, one_smul, ckFundamentalSolution, hodd,
    smul_neg] at h0
  have h2 : (2 : ℝ) • (((sphereMeasure (n + 1)).real univ)⁻¹ • ckCauchyKernelPoint n x) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h0]
    exact neg_add_cancel _
  rcases smul_eq_zero.1 h2 with h | h
  · norm_num at h
  · exact hC ((smul_eq_zero.1 h).resolve_left (inv_ne_zero hσ))

/-- **`M_k(K; A)` is a right `A`-module** [DB80b, p. 202]. -/
theorem add_mul_const_mem_ckPolymonogenicNhdSet {k : ℕ} {K : Set (EuclideanPoint (n + 1))}
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicNhdSet k K)
    (hg : g ∈ ckPolymonogenicNhdSet k K) (c : EuclideanCliffordAlgebra n) :
    (fun x => f x + g x) ∈ ckPolymonogenicNhdSet k K ∧
      (fun x => f x * c) ∈ ckPolymonogenicNhdSet k K := by
  obtain ⟨W₁, hW₁, hKW₁, hf₁⟩ := hf
  obtain ⟨W₂, hW₂, hKW₂, hg₂⟩ := hg
  refine ⟨⟨W₁ ∩ W₂, hW₁.inter hW₂, subset_inter hKW₁ hKW₂, add_mem_ckPolymonogenicSet
    (hW₁.inter hW₂) ⟨hf₁.1.mono inter_subset_left, hf₁.2.mono inter_subset_left⟩
      ⟨hg₂.1.mono inter_subset_right, hg₂.2.mono inter_subset_right⟩⟩,
    ⟨W₁, hW₁, hKW₁, mul_const_mem_ckPolymonogenicSet hW₁ hf₁ c⟩⟩

/-- **The display of [DB80b, p. 206]**, with `X(−x)`: off `0`, for `s ≤ k`,
`∂^q DˢE_{k+1}/∂x_{l₁}⋯∂x_{l_q} = (1/ω_{m+1}) (x₀^{k−s}/(k−s)!) X_{l₁…l_q}(−x)`. -/
theorem ckPartialWord_succ_ckPointDirac_iterate_ckPolyFundamentalSolution (hn : 1 ≤ n) {k s : ℕ}
    (hs : s ≤ k) {q : ℕ} (l : Fin q → Fin n) {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) :
    ckPartialWord (Fin.succ ∘ l) (ckPointDirac^[s] (ckPolyFundamentalSolution n k)) x =
      ((sphereMeasure (n + 1)).real univ)⁻¹ • (ckAxisMonomial (k - s) x • ckRungeX l (-x)) := by
  rw [ckPartialWord_eqOn isOpen_compl_singleton _ (F₂ := ckPolyFundamentalSolution n (k - s))
    (fun y hy => by
      have := ckPointDirac_iterate_ckPolyFundamentalSolution s (k - s) hy
      rwa [Nat.sub_add_cancel hs] at this) hx]
  exact ckPartialWord_succ_ckPolyFundamentalSolution hn (k - s) l hx

/-! ## The functions of `𝓡(a)` are `(k)`-monogenic off `a` -/

/-- `∂ⱼ(H ∘ (−·)) = −(∂ⱼH) ∘ (−·)`. -/
theorem ckPartial_comp_neg (j : Fin (n + 1))
    (H : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (y : EuclideanPoint (n + 1)) :
    ckPartial j (fun x => H (-x)) y = -ckPartial j H (-y) := by
  apply (𝔈 n).injective
  rw [coords_ckPartial, map_neg, coords_ckPartial]
  have h := (ContinuousLinearEquiv.neg ℝ (M := EuclideanPoint (n + 1))).comp_right_fderiv
    (f := fun x => 𝔈 n (H x)) (x := y)
  rw [show (fun x => 𝔈 n (H (-x))) = (fun x => 𝔈 n (H x)) ∘
    (ContinuousLinearEquiv.neg ℝ (M := EuclideanPoint (n + 1))) from rfl, h]
  simp

private theorem ckPointDirac_comp_neg (H : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (y : EuclideanPoint (n + 1)) :
    ckPointDirac (fun x => H (-x)) y = -ckPointDirac H (-y) := by
  simp only [ckPointDirac, ckPartial_comp_neg, mul_neg, Finset.sum_neg_distrib, neg_add]

/-- `D` commutes with the partial derivatives of a smooth function. -/
private theorem ckPointDirac_ckPartialWord_eqOn {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    {r : ℕ} (w : Fin r → Fin (n + 1)) {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ContDiffOn ℝ ∞ (fun y => 𝔈 n (F y)) U) :
    EqOn (ckPointDirac (ckPartialWord w F)) (ckPartialWord w (ckPointDirac F)) U := by
  induction r generalizing F with
  | zero => exact fun _ _ => rfl
  | succ r ih =>
    intro y hy
    change ckPointDirac (ckPartialWord (Fin.tail w) (ckPartial (w 0) F)) y =
      ckPartialWord (Fin.tail w) (ckPartial (w 0) (ckPointDirac F)) y
    rw [ih (Fin.tail w) (contDiffOn_coords_ckPartial hU hF _) hy]
    refine ckPartialWord_eqOn hU _ (fun z hz => ?_) hy
    exact ckPointDirac_ckPartial_eq (w 0) (hF.contDiffAt (hU.mem_nhds hz))

/-- The partial derivatives of a smooth function are smooth. -/
theorem contDiffOn_ckPartialWord {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    {r : ℕ} (w : Fin r → Fin (n + 1)) {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ContDiffOn ℝ ∞ (fun y => 𝔈 n (F y)) U) :
    ContDiffOn ℝ ∞ (fun y => 𝔈 n (ckPartialWord w F y)) U := by
  induction r generalizing F with
  | zero => exact hF
  | succ r ih => exact ih (Fin.tail w) (contDiffOn_coords_ckPartial hU hF _)

/-- **`x ↦ X_{l₁…l_q}(x − c)` is smooth and monogenic off `c`**. -/
theorem ckRungeX_sub_smooth_monogenic (hn : 1 ≤ n) {q : ℕ} (l : Fin q → Fin n)
    (c : EuclideanPoint (n + 1)) :
    ContDiffOn ℝ ∞ (fun x => 𝔈 n (ckRungeX l (x - c))) {c}ᶜ ∧
      EqOn (ckPointDirac fun x => ckRungeX l (x - c)) 0 {c}ᶜ := by
  have hC := contDiffOn_ckCauchyKernelPoint (n := n) hn
  have hW := contDiffOn_ckPartialWord isOpen_compl_singleton (Fin.succ ∘ l) hC
  have hnegm : ∀ x ∈ ({c}ᶜ : Set (EuclideanPoint (n + 1))), -(x - c) ∈ ({0}ᶜ : Set _) :=
    fun x hx => by
      rw [mem_compl_singleton_iff, neg_ne_zero, sub_ne_zero]
      exact hx
  refine ⟨?_, fun x hx => ?_⟩
  · simp only [ckRungeX_eq]
    exact hW.comp (contDiff_id.sub contDiff_const).neg.contDiffOn fun x hx => hnegm x hx
  · simp only [ckRungeX_eq]
    rw [show (fun x => ckPartialWord (Fin.succ ∘ l) (ckCauchyKernelPoint n) (-(x - c))) =
        fun x => (fun y => ckPartialWord (Fin.succ ∘ l) (ckCauchyKernelPoint n) (-y)) (x - c)
        from rfl]
    have hsub : ckPointDirac (fun x => (fun y => ckPartialWord (Fin.succ ∘ l)
        (ckCauchyKernelPoint n) (-y)) (x - c)) x =
        ckPointDirac (fun y => ckPartialWord (Fin.succ ∘ l) (ckCauchyKernelPoint n) (-y)) (x - c) := by
      simp only [ckPointDirac, ckPartial_comp_sub
        (G := fun y => ckPartialWord (Fin.succ ∘ l) (ckCauchyKernelPoint n) (-y))]
    rw [hsub, ckPointDirac_comp_neg, ckPointDirac_ckPartialWord_eqOn isOpen_compl_singleton _ hC
      (hnegm x hx)]
    have hD0 : EqOn (ckPointDirac (ckCauchyKernelPoint n)) 0 {0}ᶜ := fun y hy => by
      have hσ : (sphereMeasure (n + 1)).real univ ≠ 0 :=
        (sphereMeasure_real_univ_pos (by omega)).ne'
      have h1 : ckCauchyKernelPoint n = fun z =>
          (sphereMeasure (n + 1)).real univ • ckPolyFundamentalSolution n 0 z := funext fun z => by
        rw [ckPolyFundamentalSolution_zero, ckFundamentalSolution, smul_smul,
          mul_inv_cancel₀ hσ, one_smul]
      rw [h1, ckPointDirac_smul ((contDiffOn_ckPolyFundamentalSolution 0).differentiableOn
        (by simp) y hy |>.differentiableAt (isOpen_compl_singleton.mem_nhds hy)),
        show ckPointDirac (ckPolyFundamentalSolution n 0) y = 0 from
          ckPointDirac_iterate_ckPolyFundamentalSolution_self 0 hy, smul_zero, Pi.zero_apply]
    rw [ckPartialWord_eqOn isOpen_compl_singleton _ hD0 (hnegm x hx),
      show (0 : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) = fun _ => 0 from rfl,
      ckPartialWord_zero_fun, neg_zero]

/-- **The elements of `𝓡(c)` are `(k)`-monogenic off `c`** [DB80b, p. 205]: they belong to
`M_k(ℝ^{m+1} ∖ {c}; A)`, and are smooth there. -/
theorem mem_ckPolymonogenicSet_of_mem_ckRungePoles (hn : 1 ≤ n) {k : ℕ}
    {c : EuclideanPoint (n + 1)} {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : h ∈ ckRungePoles k c) :
    h ∈ ckPolymonogenicSet k {c}ᶜ ∧ ContDiffOn ℝ ∞ (fun x => 𝔈 n (h x)) {c}ᶜ := by
  obtain ⟨s, hs, q, l, rfl⟩ := hh
  obtain ⟨hX, hXD⟩ := ckRungeX_sub_smooth_monogenic hn l c
  have hsm : ContDiffOn ℝ ∞ (fun x => 𝔈 n (ckAxisMonomial s (x - c) • ckRungeX l (x - c))) {c}ᶜ := by
    simp only [map_smul]
    exact ((contDiff_ckAxisMonomial s).comp (contDiff_id.sub contDiff_const)).contDiffOn.smul hX
  refine ⟨⟨hsm.of_le (by exact_mod_cast le_top), fun y hy => ?_⟩, hsm⟩
  have h0 := ckPointDirac_iterate_ckAxisMonomial_sub_smul_eqOn isOpen_compl_singleton
    (hX.of_le (by exact_mod_cast le_top)) hXD c s
  have hev : (ckPointDirac^[s + 1] fun x => ckAxisMonomial s (x - c) • ckRungeX l (x - c)) =ᶠ[𝓝 y]
      fun _ => 0 := Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hy) fun z hz => h0 hz
  rw [show k + 1 = (k - s) + (s + 1) by omega, Function.iterate_add_apply,
    (ckPointDirac_iterate_eventuallyEq (k - s) hev).eq_of_nhds, ckPointDirac_iterate_zero_fun]
  rfl

/-- **`μ ∗ E_k` is analytic in `∁[μ]`** [DB80b, §2, p. 202]: off a compact `K` carrying `μ`, its
reverse is smooth and left `(k)`-monogenic [DB79, §4], so analytic [DB78, Theorem 2.2 (i)]. -/
theorem analyticOnNhd_ckCauchyTransformRightCoords (hn : 1 ≤ n) (k : ℕ)
    (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)] {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) :
    AnalyticOnNhd ℝ (ckCauchyTransformRightCoords k μp μm) Kᶜ := by
  obtain ⟨hs, hD⟩ := ckCauchyTransformRight_monogenic_compl μp μm hn k hK hKs
  set F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n :=
    fun x => (𝔈 n).symm (ckCauchyTransformRightCoords k μp μm x)
  have hgs : ContDiffOn ℝ ∞ (fun z => 𝔈 n (rev (F z))) Kᶜ := by
    rw [contDiffOn_coords_reverse_iff]
    simpa [F] using hs
  have hDk : EqOn (ckPointDirac^[k + 1] fun z => rev (F z)) 0 Kᶜ := fun x hx => by
    have h := ckPointRightDirac_iterate_eq_reverse (k + 1) F x
    rw [show (ckPointRightDirac^[k + 1] F) x = 0 from hD hx] at h
    rw [← CliffordAlgebra.reverse_reverse ((ckPointDirac^[k + 1] fun z => rev (F z)) x), ← h,
      map_zero, Pi.zero_apply]
  have han := analyticOnNhd_of_ckPointDirac_iterate_eqOn_zero hn hK.isClosed.isOpen_compl hgs hDk
  intro z hz
  have heq : ckCauchyTransformRightCoords k μp μm =
      fun z => reverseCoordEquiv n (𝔈 n (rev (F z))) := funext fun z => by
    rw [← coords_reverse, CliffordAlgebra.reverse_reverse, LinearEquiv.apply_symm_apply]
  rw [heq]
  exact (reverseCoordEquiv n).toContinuousLinearMap.analyticAt _ |>.comp (han z hz)

/-! ## Analytic continuation of `μ ∗ E_k` -/

section Continuation

variable {μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1))}
  [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)] {K : Set (EuclideanPoint (n + 1))}

/-- **The analytic continuation in the proofs of [DB80b, Lemma 3.3 and Theorem 4.1]**, pp. 206,
210: if the `A`-valued measure `μ` carried by `K` annihilates `𝓡(a)`, `a ∉ K`, then
`μ ∗ E_k = 0` on every preconnected open set `U ∌ K` through `a`. The reverse of `μ ∗ E_k` is
left `(k)`-monogenic off `K` [DB79, §4], so analytic [DB78, Theorem 2.2 (i)]; its Taylor
coefficients at `a` [DB78, Theorem 2.2 (ii)] are the reverses of
`∂^{p−s}((μ ∗ E_k)Dˢ)/∂x_{l₁}⋯∂x_{l_{p−s}}(a) = μ ∗ ∂^{p−s}E_{k−s}/∂x_{l₁}⋯∂x_{l_{p−s}}(a)`,
real multiples of `∫ dμ h`, `h ∈ 𝓡(a)`. -/
theorem eqOn_zero_of_forall_ckRungePoles (hn : 1 ≤ n) (k : ℕ) (hK : IsCompact K)
    (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) {U : Set (EuclideanPoint (n + 1))}
    (hUc : IsPreconnected U) (hUK : U ⊆ Kᶜ) {a : EuclideanPoint (n + 1)} (ha : a ∈ U)
    (hann : ∀ h ∈ ckRungePoles k a, ckMeasureIntegralRightCoords μp μm h = 0) :
    EqOn (ckCauchyTransformRightCoords k μp μm) 0 U := by
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have haK : a ∈ Kᶜ := hUK ha
  set F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n :=
    fun x => (𝔈 n).symm (ckCauchyTransformRightCoords k μp μm x) with hFdef
  have hFconv : F = ckMeasureConv μp μm (ckPolyFundamentalSolution n k) := funext fun b => by
    apply (𝔈 n).injective
    rw [ckMeasureConv_ckPolyFundamentalSolution, hFdef, LinearEquiv.apply_symm_apply]
  obtain ⟨hs, hD⟩ := ckCauchyTransformRight_monogenic_compl μp μm hn k hK hKs
  set g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n := fun z => rev (F z) with hgdef
  have hgs : ContDiffOn ℝ ∞ (fun z => 𝔈 n (g z)) Kᶜ := by
    rw [hgdef, contDiffOn_coords_reverse_iff]
    simpa [hFdef] using hs
  have hDg : ∀ j, ckPointDirac^[j] g = fun t => rev ((ckPointRightDirac^[j] F) t) :=
    fun j => funext fun t => by
      rw [ckPointRightDirac_iterate_eq_reverse j F t, CliffordAlgebra.reverse_reverse]
  have hDk : EqOn (ckPointDirac^[k + 1] g) 0 Kᶜ := fun x hx => by
    rw [hDg]
    show rev ((ckPointRightDirac^[k + 1] F) x) = 0
    rw [show (ckPointRightDirac^[k + 1] F) x = 0 from hD hx, map_zero]
  have hEs : ContDiffOn ℝ ∞ (fun y => 𝔈 n (ckPolyFundamentalSolution n k y)) {0}ᶜ :=
    (contDiffOn_ckPolyFundamentalSolution k).mono fun x hx => hx
  have hRs : ∀ j, ContDiffOn ℝ ∞
      (fun y => 𝔈 n ((ckPointRightDirac^[j] (ckPolyFundamentalSolution n k)) y)) {0}ᶜ := fun j =>
    contDiffOn_infty.2 fun m => contDiffOn_ckPointRightDirac_iterate j isOpen_compl_singleton
      (hEs.of_le (by exact_mod_cast le_top))
  -- the Taylor coefficients at `a` vanish
  have hcoef : ∀ j ≤ k, ∀ (q : ℕ) (l : Fin q → Fin n),
      ckPartialWord (Fin.succ ∘ l) (ckPointDirac^[j] g) a = 0 := by
    intro j hj q l
    rw [hDg, ckPartialWord_reverse]
    have h1 : EqOn (ckPointRightDirac^[j] F)
        (ckMeasureConv μp μm (ckPointRightDirac^[j] (ckPolyFundamentalSolution n k))) Kᶜ := by
      rw [hFconv]
      exact ckPointRightDirac_iterate_ckMeasureConv hK hKs j hEs
    have h2 : EqOn
        (ckPartialWord (Fin.succ ∘ l) (ckPointRightDirac^[j] (ckPolyFundamentalSolution n k)))
        (ckPartialWord (Fin.succ ∘ l) (ckPolyFundamentalSolution n (k - j))) {0}ᶜ :=
      ckPartialWord_eqOn isOpen_compl_singleton _ fun y hy => by
        have := ckPointRightDirac_iterate_ckPolyFundamentalSolution j (k - j) hy
        rwa [Nat.sub_add_cancel hj] at this
    have h3 : ckMeasureIntegralRightCoords μp μm
        (fun x => ckPartialWord (Fin.succ ∘ l) (ckPolyFundamentalSolution n (k - j)) (a - x)) =
        (((sphereMeasure (n + 1)).real univ)⁻¹ * (-1 : ℝ) ^ (k - j)) •
          ckMeasureIntegralRightCoords μp μm
            (fun x => ckAxisMonomial (k - j) (x - a) • ckRungeX l (x - a)) := by
      rw [← ckMeasureIntegralRightCoords_smul]
      exact ckMeasureIntegralRightCoords_congr μp μm hKs fun x hx =>
        ckPartialWord_succ_ckPolyFundamentalSolution_sub hn (k - j) l fun h => haK (h ▸ hx)
    simp only
    rw [ckPartialWord_eqOn hKo _ h1 haK, ckPartialWord_ckMeasureConv hK hKs _ (hRs j) haK,
      ckMeasureConv_congr hKs h2 haK, ckMeasureConv, h3,
      hann _ ⟨k - j, Nat.sub_le k j, q, l, rfl⟩, smul_zero, map_zero, map_zero]
  -- so `μ ∗ E_k` vanishes near `a`
  obtain ⟨Ωa, hΩo, haΩ, -, hsum⟩ := exists_isOpen_hasSum_ckFueterSeries hn hKo (k := k + 1)
    (by omega) (hgs.of_le (by exact_mod_cast le_top)) hDk haK
  have hloc : ∀ x ∈ Ωa, 𝔈 n (g x) = 0 := fun x hx => by
    have h0 : HasSum (fun _ : ℕ => (0 : EuclideanCliffordCoordinates n)) (𝔈 n (g x)) := by
      convert hsum x hx using 1
      funext p
      rw [Finset.sum_eq_zero, map_zero]
      intro j hj
      rw [Finset.mem_range] at hj
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [hcoef j (by omega) _ s, mul_zero, smul_zero, smul_zero]
    exact h0.unique hasSum_zero
  have hz := ((analyticOnNhd_of_ckPointDirac_iterate_eqOn_zero hn hKo hgs hDk).mono
    hUK).eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc ha
      (Filter.eventually_of_mem (hΩo.mem_nhds haΩ) hloc)
  intro x hx
  have hgx : g x = 0 := (𝔈 n).map_eq_zero_iff.1 (hz hx)
  have hFx : F x = 0 := by
    rw [← CliffordAlgebra.reverse_reverse (F x)]
    change rev (g x) = 0
    rw [hgx, map_zero]
  rw [Pi.zero_apply, ← (𝔈 n).apply_symm_apply (ckCauchyTransformRightCoords k μp μm x)]
  change 𝔈 n (F x) = 0
  rw [hFx, map_zero]

end Continuation

/-! ## The Hahn–Banach and Riesz theorems -/

section Density

variable {K : Set (EuclideanPoint (n + 1))}

/-- `x = y` once `τ(x a) = τ(y a)` for all `a`. -/
private theorem eq_of_forall_cliffordTrace_mul_eq {x y : EuclideanCliffordAlgebra n}
    (h : ∀ a, cliffordTrace n (x * a) = cliffordTrace n (y * a)) : x = y := by
  rw [eq_sum_cliffordTrace_mul_smul x, eq_sum_cliffordTrace_mul_smul y]
  simp only [h]

open Classical in
/-- The coordinates of `h` restricted to `K`, `0` unless they are continuous there. -/
private def restrictCoords (K : Set (EuclideanPoint (n + 1)))
    (h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) : C(K, EuclideanCliffordCoordinates n) :=
  if hh : ContinuousOn (fun x => 𝔈 n (h x)) K then
    ⟨fun x => 𝔈 n (h x), continuousOn_iff_continuous_domRestrict.1 hh⟩ else 0

private theorem restrictCoords_apply {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : ContinuousOn (fun x => 𝔈 n (h x)) K) (x : K) : restrictCoords K h x = 𝔈 n (h x) := by
  rw [restrictCoords]
  simp only [hh, ↓reduceDIte]
  rfl

private theorem continuousOn_mul_const {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : ContinuousOn (fun x => 𝔈 n (h x)) K) (c : EuclideanCliffordAlgebra n) :
    ContinuousOn (fun x => 𝔈 n (h x * c)) K := by
  simp only [← cliffordCoordMulRight_apply]
  exact (cliffordCoordMulRight c).continuous.comp_continuousOn hh

private theorem continuousOn_add {h₁ h₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (h₁c : ContinuousOn (fun x => 𝔈 n (h₁ x)) K) (h₂c : ContinuousOn (fun x => 𝔈 n (h₂ x)) K) :
    ContinuousOn (fun x => 𝔈 n (h₁ x + h₂ x)) K := by
  simp only [map_add]
  exact h₁c.add h₂c

private theorem restrictCoords_add {h₁ h₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (h₁c : ContinuousOn (fun x => 𝔈 n (h₁ x)) K) (h₂c : ContinuousOn (fun x => 𝔈 n (h₂ x)) K) :
    restrictCoords K (fun x => h₁ x + h₂ x) = restrictCoords K h₁ + restrictCoords K h₂ := by
  ext1 x
  rw [ContinuousMap.add_apply, restrictCoords_apply (continuousOn_add h₁c h₂c),
    restrictCoords_apply h₁c, restrictCoords_apply h₂c, map_add]

private theorem restrictCoords_mul_sum {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : ContinuousOn (fun x => 𝔈 n (h x)) K) (c : Finset (Fin n) → ℝ)
    (e : Finset (Fin n) → EuclideanCliffordAlgebra n) :
    restrictCoords K (fun x => h x * ∑ s, c s • e s) =
      ∑ s, c s • restrictCoords K (fun x => h x * e s) := by
  ext1 x
  rw [restrictCoords_apply (continuousOn_mul_const hh _), ContinuousMap.sum_apply]
  simp only [ContinuousMap.smul_apply, restrictCoords_apply (continuousOn_mul_const hh _),
    Finset.mul_sum, mul_smul_comm, map_sum, map_smul]

/-- The right `A`-linear functional `T h = ∑_A 2⁻ⁿ L(h ē_A) e_A` of a real functional `L` on
`C(K)`. -/
private def traceDual (L : StrongDual ℝ C(K, EuclideanCliffordCoordinates n))
    (h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) : EuclideanCliffordAlgebra n :=
  ∑ s, (((2 : ℝ) ^ n)⁻¹ * L (restrictCoords K fun x => h x *
    cliffordConj (euclideanCliffordMonomial n s))) • euclideanCliffordMonomial n s

private theorem cliffordTrace_traceDual_mul (L : StrongDual ℝ C(K, EuclideanCliffordCoordinates n))
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : ContinuousOn (fun x => 𝔈 n (h x)) K) (a : EuclideanCliffordAlgebra n) :
    cliffordTrace n (traceDual L h * a) = L (restrictCoords K fun x => h x * a) := by
  conv_rhs => rw [eq_sum_cliffordTrace_mul_smul a]
  rw [restrictCoords_mul_sum hh, map_sum]
  simp only [traceDual, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [cliffordTrace_mul_comm (euclideanCliffordMonomial n s) a]
  ring

private theorem traceDual_add (L : StrongDual ℝ C(K, EuclideanCliffordCoordinates n))
    {h₁ h₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (h₁c : ContinuousOn (fun x => 𝔈 n (h₁ x)) K) (h₂c : ContinuousOn (fun x => 𝔈 n (h₂ x)) K) :
    traceDual L (fun x => h₁ x + h₂ x) = traceDual L h₁ + traceDual L h₂ :=
  eq_of_forall_cliffordTrace_mul_eq fun a => by
    rw [cliffordTrace_traceDual_mul L (continuousOn_add h₁c h₂c), add_mul, map_add,
      cliffordTrace_traceDual_mul L h₁c, cliffordTrace_traceDual_mul L h₂c, ← map_add,
      ← restrictCoords_add (continuousOn_mul_const h₁c a) (continuousOn_mul_const h₂c a)]
    simp only [add_mul]

private theorem traceDual_mul (L : StrongDual ℝ C(K, EuclideanCliffordCoordinates n))
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : ContinuousOn (fun x => 𝔈 n (h x)) K) (c : EuclideanCliffordAlgebra n) :
    traceDual L (fun x => h x * c) = traceDual L h * c :=
  eq_of_forall_cliffordTrace_mul_eq fun a => by
    rw [cliffordTrace_traceDual_mul L (continuousOn_mul_const hh c), mul_assoc,
      cliffordTrace_traceDual_mul L hh]
    simp only [mul_assoc]

private theorem norm_traceDual_le [CompactSpace K] (L : StrongDual ℝ C(K, EuclideanCliffordCoordinates n))
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : ContinuousOn (fun x => 𝔈 n (h x)) K) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ K, ‖𝔈 n (h x)‖ ≤ M) :
    ‖𝔈 n (traceDual L h)‖ ≤ (∑ s, ((2 : ℝ) ^ n)⁻¹ * ‖L‖ *
      ‖cliffordCoordMulRight (cliffordConj (euclideanCliffordMonomial n s))‖ *
        ‖𝔈 n (euclideanCliffordMonomial n s)‖) * M := by
  have hs : ∀ s, |L (restrictCoords K fun x => h x * cliffordConj (euclideanCliffordMonomial n s))|
      ≤ ‖L‖ * (‖cliffordCoordMulRight (cliffordConj (euclideanCliffordMonomial n s))‖ * M) := by
    intro s
    rw [← Real.norm_eq_abs]
    refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    rw [restrictCoords_apply (continuousOn_mul_const hh _), ← cliffordCoordMulRight_apply]
    exact ((cliffordCoordMulRight _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hM x x.2) (norm_nonneg _))
  simp only [traceDual, map_sum, map_smul]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹)]
  calc ((2 : ℝ) ^ n)⁻¹ * |L (restrictCoords K fun x => h x *
        cliffordConj (euclideanCliffordMonomial n s))| * ‖𝔈 n (euclideanCliffordMonomial n s)‖
      ≤ ((2 : ℝ) ^ n)⁻¹ * (‖L‖ * (‖cliffordCoordMulRight
          (cliffordConj (euclideanCliffordMonomial n s))‖ * M)) *
        ‖𝔈 n (euclideanCliffordMonomial n s)‖ := by gcongr; exact hs s
    _ = _ := by ring

/-- **Density through annihilating measures** [DB80b, pp. 203, 206, 209: "by means of the
Hahn–Banach and Riesz representation theorems, it clearly suffices…"]: let `S` be a family of
functions with coordinates continuous on the compact `K`, containing `0` and closed under sums and
right multiplication by constants, and `f` with coordinates continuous on `K`. If every `A`-valued
measure `μ` carried by `K` with `∫ dμ g = 0` for all `g ∈ S` has `∫ dμ f = 0`, then `f` is, on `K`,
a uniform limit of elements of `S`. A real functional `L` on `C(K)` separating `f` from the closure
of `S` (Hahn–Banach) gives the right `A`-linear `T h = ∑_A 2⁻ⁿ L(h ē_A) e_A`, `τ(T(h) a) = L(h a)`,
vanishing on `S`, and `T` is `∫ dμ` (`exists_ckMeasure_eq_of_le`, Riesz). -/
theorem exists_norm_sub_lt_of_forall_ckMeasure (hK : IsCompact K)
    {S : Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)}
    (hS0 : (fun _ => 0) ∈ S) (hSadd : ∀ f ∈ S, ∀ g ∈ S, (fun x => f x + g x) ∈ S)
    (hSmul : ∀ f ∈ S, ∀ a, (fun x => f x * a) ∈ S)
    (hScont : ∀ g ∈ S, ContinuousOn (fun x => 𝔈 n (g x)) K)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContinuousOn (fun x => 𝔈 n (f x)) K)
    (hann : ∀ μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)),
      (∀ s, IsFiniteMeasure (μp s)) → (∀ s, IsFiniteMeasure (μm s)) →
      (∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) → (∀ g ∈ S, ckMeasureIntegralRightCoords μp μm g = 0) →
      ckMeasureIntegralRightCoords μp μm f = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ g ∈ S, ∀ x ∈ K, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨_, hS0, fun x hx => hx.elim⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  by_contra hne
  push Not at hne
  -- the subspace of the restrictions of `S`
  let Asub : Submodule ℝ C(K, EuclideanCliffordCoordinates n) :=
    { carrier := {φ | ∃ g ∈ S, φ = restrictCoords K g}
      zero_mem' := ⟨_, hS0, by ext1 x; rw [restrictCoords_apply continuousOn_const]; simp⟩
      add_mem' := by
        rintro φ ψ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
        exact ⟨_, hSadd g hg h hh, (restrictCoords_add (hScont g hg) (hScont h hh)).symm⟩
      smul_mem' := by
        rintro r φ ⟨g, hg, rfl⟩
        refine ⟨_, hSmul g hg (algebraMap ℝ _ r), ?_⟩
        ext1 x
        rw [ContinuousMap.smul_apply, restrictCoords_apply (hScont g hg),
          restrictCoords_apply (continuousOn_mul_const (hScont g hg) _), ← Algebra.commutes,
          ← Algebra.smul_def, map_smul] }
  have hnot : restrictCoords K f ∉ Asub.topologicalClosure := by
    intro hmem
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
    obtain ⟨φ, ⟨g, hg, rfl⟩, hd⟩ := hmem ε hε
    obtain ⟨x, hx, hxε⟩ := hne g hg
    have h := ContinuousMap.dist_apply_le_dist (f := restrictCoords K f)
      (g := restrictCoords K g) ⟨x, hx⟩
    rw [restrictCoords_apply hf, restrictCoords_apply (hScont g hg), dist_eq_norm] at h
    exact absurd (h.trans_lt hd) (not_lt.2 hxε)
  obtain ⟨L, u, hLf, hLA⟩ := geometric_hahn_banach_point_closed
    Asub.topologicalClosure.convex Asub.isClosed_topologicalClosure hnot
  have hL0 : ∀ φ ∈ Asub, L φ = 0 := fun φ hφ => by
    have hφ' := Asub.le_topologicalClosure hφ
    by_contra h0
    have hc := hLA (((u - 1) / L φ) • φ) (Submodule.smul_mem _ _ hφ')
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h0] at hc
    linarith
  have hu : u < 0 := by simpa using hLA 0 (Submodule.zero_mem _)
  have hTS : ∀ h ∈ S, traceDual L h = 0 := fun h hS => eq_of_forall_cliffordTrace_mul_eq fun a => by
    rw [cliffordTrace_traceDual_mul L (hScont h hS) a, zero_mul, map_zero]
    exact hL0 _ ⟨_, hSmul h hS a, rfl⟩
  obtain ⟨μp, μm, hp, hm, hKs, hrep⟩ := exists_ckMeasure_eq_of_le hK
    (S := {h | ContinuousOn (fun x => 𝔈 n (h x)) K}) continuousOn_const
    (fun h₁ h₁c h₂ h₂c => continuousOn_add h₁c h₂c) (fun h hc c => continuousOn_mul_const hc c)
    (fun h hc => hc) (fun h₁ h₁c h₂ h₂c => traceDual_add L h₁c h₂c)
    (fun h hc c => traceDual_mul L hc c)
    (fun h hc M hM => norm_traceDual_le L hc ((norm_nonneg _).trans (hM x₀ hx₀)) hM)
  have hfz := hann μp μm hp hm hKs fun g hg => by
    rw [← hrep g (hScont g hg), hTS g hg, map_zero]
  have hTf : traceDual L f = 0 := (𝔈 n).map_eq_zero_iff.1 ((hrep f hf).trans hfz)
  have h1 := cliffordTrace_traceDual_mul L hf 1
  rw [hTf, zero_mul, map_zero] at h1
  simp only [mul_one] at h1
  linarith

end Density

end CliffordAnalysis

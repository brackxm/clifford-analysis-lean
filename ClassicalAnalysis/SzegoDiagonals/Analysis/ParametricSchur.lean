/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import ClassicalAnalysis.SzegoDiagonals.Geometry.SphereTransport

@[expose] public section

/-!
# Parameter differentiation of Schur integral operators

Pointwise Taylor remainders dominated by a common Schur-integrable kernel
control the remainder in operator norm.  The derivative is assembled from
the actual integral operators of the coordinate kernel derivatives.
No operator-norm regularity is assumed as a hypothesis.  At the end, the Schur majorant
for the weak singularity `|η − θ|^{−α}` on the unit sphere.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace ClassicalAnalysis.SzegoDiagonals.ExistingParametricSchur

variable {X V W : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Operator-valued integral kernels `k(ξ, ζ) : V →L[ℝ] W` on `X × X`. -/
abbrev Kernel (X V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] := X → X → V →L[ℝ] W

/-- Bounded real linear operators `L²(μ; V) → L²(μ; W)`. -/
abbrev Operator (μ : Measure X) (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] := Lp V 2 μ →L[ℝ] Lp W 2 μ

/-- Actual almost-everywhere integral representation, including convergence
for every L² input.  This contains no parameter-smoothness assertion. -/
structure IntegralRepresentation (T : Operator μ V W) (k : Kernel X V W) : Prop where
  integrable : ∀ f : Lp V 2 μ, ∀ᵐ ξ ∂μ, Integrable (fun ζ => k ξ ζ (f ζ)) μ
  ae_eq : ∀ f : Lp V 2 μ, T f =ᵐ[μ] schurIntegral μ k f

theorem IntegralRepresentation.schur {k : Kernel X V W}
    (hk : AEStronglyMeasurable (Function.uncurry k) (μ.prod μ))
    {A : ℝ≥0} (h1 : ∀ ξ, ∫⁻ ζ, ‖k ξ ζ‖ₑ ∂μ ≤ A)
    (h2 : ∀ ζ, ∫⁻ ξ, ‖k ξ ζ‖ₑ ∂μ ≤ A) :
    IntegralRepresentation (schurOperator hk h1 h2) k :=
  ⟨fun f => ae_integrable_schurIntegral hk h1 h2 (Lp.memLp f),
    schurOperator_apply hk h1 h2⟩

omit [SFinite μ] in
theorem IntegralRepresentation.eq_of_same_kernel
    {T S : Operator μ V W} {k : Kernel X V W}
    (hT : IntegralRepresentation T k) (hS : IntegralRepresentation S k) : T = S := by
  ext f : 1
  apply Lp.ext
  exact (hT.ae_eq f).trans (hS.ae_eq f).symm

omit [SFinite μ] in
theorem IntegralRepresentation.sub {T S : Operator μ V W} {k l : Kernel X V W}
    (hT : IntegralRepresentation T k) (hS : IntegralRepresentation S l) :
    IntegralRepresentation (T - S) (k - l) := by
  constructor
  · intro f
    filter_upwards [hT.integrable f, hS.integrable f] with ξ hξT hξS
    exact hξT.sub hξS
  · intro f
    filter_upwards [hT.ae_eq f, hS.ae_eq f, hT.integrable f, hS.integrable f,
      Lp.coeFn_sub (T f) (S f)] with ξ hξT hξS hiT hiS hsub
    change (T f - S f) ξ = _
    rw [hsub, Pi.sub_apply, hξT, hξS]
    exact (integral_sub hiT hiS).symm

omit [SFinite μ] in
theorem IntegralRepresentation.smul {T : Operator μ V W} {k : Kernel X V W}
    (hT : IntegralRepresentation T k) (c : ℝ) :
    IntegralRepresentation (c • T) (c • k) := by
  constructor
  · intro f
    filter_upwards [hT.integrable f] with ξ hξ
    exact hξ.smul c
  · intro f
    filter_upwards [hT.ae_eq f, Lp.coeFn_smul c (T f)] with ξ hξ hsmul
    change (c • T f) ξ = _
    rw [hsmul, Pi.smul_apply, hξ]
    exact (integral_smul c (fun ζ => k ξ ζ (f ζ))).symm

omit [SFinite μ] in
theorem IntegralRepresentation.sum {ι : Type*} (s : Finset ι)
    (T : ι → Operator μ V W) (k : ι → Kernel X V W)
    (h : ∀ i ∈ s, IntegralRepresentation (T i) (k i)) :
    IntegralRepresentation (∑ i ∈ s, T i) (∑ i ∈ s, k i) := by
  constructor
  · intro f
    have hi : ∀ᵐ ξ ∂μ, ∀ i ∈ s, Integrable (fun ζ => k i ξ ζ (f ζ)) μ :=
      (s.eventually_all).mpr fun i his => (h i his).integrable f
    filter_upwards [hi] with ξ hξ
    simpa only [Finset.sum_apply, sum_apply] using
      integrable_finsetSum s hξ
  · intro f
    have hi : ∀ᵐ ξ ∂μ, ∀ i ∈ s, Integrable (fun ζ => k i ξ ζ (f ζ)) μ :=
      (s.eventually_all).mpr fun i his => (h i his).integrable f
    have he : ∀ᵐ ξ ∂μ, ∀ i ∈ s, T i f ξ = schurIntegral μ (k i) f ξ :=
      (s.eventually_all).mpr fun i his => (h i his).ae_eq f
    filter_upwards [hi, he, Lp.coeFn_fun_finsetSum s (fun i => T i f)] with ξ hξ eξ hs
    simp only [sum_apply]
    rw [hs]
    simp_rw [schurIntegral] at eξ ⊢
    rw [show (∫ ζ, (∑ i ∈ s, k i) ξ ζ (f ζ) ∂μ) =
        ∑ i ∈ s, ∫ ζ, k i ξ ζ (f ζ) ∂μ by
      simp only [Finset.sum_apply, sum_apply]
      exact integral_finsetSum s hξ]
    exact Finset.sum_congr rfl eξ

/-- A common nonnegative majorant with uniformly finite row and column
integrals, including weakly singular kernels on compact hypersurfaces. -/
structure SchurMajorant (μ : Measure X) where
  /-- The nonnegative majorant `w(ξ, ζ)`. -/
  weight : X → X → ℝ≥0∞
  /-- The common bound on the row and column integrals of the majorant. -/
  bound : ℝ≥0
  row : ∀ ξ, ∫⁻ ζ, weight ξ ζ ∂μ ≤ bound
  column : ∀ ζ, ∫⁻ ξ, weight ξ ζ ∂μ ≤ bound

omit [SFinite μ] in
theorem SchurMajorant.row_bound (M : SchurMajorant μ) {k : Kernel X V W}
    (c : ℝ≥0) (h : ∀ ξ ζ, ‖k ξ ζ‖ₑ ≤ c * M.weight ξ ζ) :
    ∀ ξ, ∫⁻ ζ, ‖k ξ ζ‖ₑ ∂μ ≤ c * M.bound := by
  intro ξ
  calc
    ∫⁻ ζ, ‖k ξ ζ‖ₑ ∂μ ≤ ∫⁻ ζ, (c : ℝ≥0∞) * M.weight ξ ζ ∂μ :=
      lintegral_mono (h ξ)
    _ = c * ∫⁻ ζ, M.weight ξ ζ ∂μ := lintegral_const_mul' _ _ (by simp)
    _ ≤ c * M.bound := mul_le_mul_right (M.row ξ) _

omit [SFinite μ] in
theorem SchurMajorant.column_bound (M : SchurMajorant μ) {k : Kernel X V W}
    (c : ℝ≥0) (h : ∀ ξ ζ, ‖k ξ ζ‖ₑ ≤ c * M.weight ξ ζ) :
    ∀ ζ, ∫⁻ ξ, ‖k ξ ζ‖ₑ ∂μ ≤ c * M.bound := by
  intro ζ
  calc
    ∫⁻ ξ, ‖k ξ ζ‖ₑ ∂μ ≤ ∫⁻ ξ, (c : ℝ≥0∞) * M.weight ξ ζ ∂μ :=
      lintegral_mono (fun ξ => h ξ ζ)
    _ = c * ∫⁻ ξ, M.weight ξ ζ ∂μ := lintegral_const_mul' _ _ (by simp)
    _ ≤ c * M.bound := mul_le_mul_right (M.column ζ) _

/-- Construct the actual released Schur operator from a dominated kernel.
The domination constant may be chosen separately for every parameter;
its dependence on that parameter need not be regular. -/
def SchurMajorant.operator (M : SchurMajorant μ) (k : Kernel X V W)
    (hk : AEStronglyMeasurable (Function.uncurry k) (μ.prod μ))
    (hbound : ∃ C : ℝ≥0, ∀ ξ ζ, ‖k ξ ζ‖ₑ ≤ C * M.weight ξ ζ) :
    Operator μ V W :=
  schurOperator hk (M.row_bound hbound.choose hbound.choose_spec)
    (M.column_bound hbound.choose hbound.choose_spec)

theorem SchurMajorant.operator_representation (M : SchurMajorant μ) (k : Kernel X V W)
    (hk : AEStronglyMeasurable (Function.uncurry k) (μ.prod μ))
    (hbound : ∃ C : ℝ≥0, ∀ ξ ζ, ‖k ξ ζ‖ₑ ≤ C * M.weight ξ ζ) :
    IntegralRepresentation (M.operator k hk hbound) k :=
  IntegralRepresentation.schur hk _ _

/-- Kernel domination gives an operator-norm estimate for the actual
represented operator, independent of how that operator was constructed. -/
theorem norm_le_of_representation_majorant {T : Operator μ V W} {k : Kernel X V W}
    (hT : IntegralRepresentation T k)
    (hk : AEStronglyMeasurable (Function.uncurry k) (μ.prod μ))
    (M : SchurMajorant μ) (c : ℝ≥0)
    (h : ∀ ξ ζ, ‖k ξ ζ‖ₑ ≤ c * M.weight ξ ζ) :
    ‖T‖ ≤ (c : ℝ) * M.bound := by
  have h1 := M.row_bound c h
  have h2 := M.column_bound c h
  have he : T = schurOperator hk h1 h2 := by
    ext f : 1
    apply Lp.ext
    exact (hT.ae_eq f).trans (schurOperator_apply hk h1 h2 f).symm
  rw [he]
  exact norm_schurOperator_le hk h1 h2

section Parameters

variable {d : ℕ}

/-- The derivative operator assembled from its coordinate integral
operators.  Each coefficient is an actual bounded operator on L². -/
def coordinateDerivative (A : Fin d → Operator μ V W) :
    (Fin d → ℝ) →L[ℝ] Operator μ V W :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (A i)

omit [SFinite μ] in
@[simp] theorem coordinateDerivative_apply (A : Fin d → Operator μ V W)
    (h : Fin d → ℝ) : coordinateDerivative A h = ∑ i, h i • A i := by
  simp [coordinateDerivative, sum_apply]

/-- The kernel `∑ᵢ hᵢ kᵢ`, linear in the increment `h`. -/
def linearKernel (k : Fin d → Kernel X V W) (h : Fin d → ℝ) : Kernel X V W :=
  ∑ i, h i • k i

omit [SFinite μ] in
theorem IntegralRepresentation.coordinateDerivative
    (A : Fin d → Operator μ V W) (k : Fin d → Kernel X V W)
    (hA : ∀ i, IntegralRepresentation (A i) (k i)) (h : Fin d → ℝ) :
    IntegralRepresentation (coordinateDerivative A h) (linearKernel k h) := by
  rw [coordinateDerivative_apply]
  exact IntegralRepresentation.sum Finset.univ _ _ (fun i _ => (hA i).smul (h i))

omit [SFinite μ] in
theorem aestronglyMeasurable_linearKernel
    {k : Fin d → Kernel X V W}
    (hk : ∀ i, AEStronglyMeasurable (Function.uncurry (k i)) (μ.prod μ))
    (h : Fin d → ℝ) :
    AEStronglyMeasurable (Function.uncurry (linearKernel k h)) (μ.prod μ) := by
  change AEStronglyMeasurable (fun p : X × X => (∑ i, h i • k i) p.1 p.2) (μ.prod μ)
  simpa only [Finset.sum_apply, Pi.smul_apply, Function.uncurry] using
    Finset.aestronglyMeasurable_fun_sum Finset.univ (fun i _ => (hk i).const_smul (h i))

/-- A concrete, uniform-in-the-boundary-variables Taylor remainder bound.
The majorant may be weakly singular; only its two Schur integral bounds
are used.  This condition concerns explicit kernels, not operator norms. -/
def KernelDifferentiates (M : SchurMajorant μ)
    (k : (Fin d → ℝ) → Kernel X V W) (k' : Fin d → Kernel X V W)
    (x : Fin d → ℝ) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ h in 𝓝 (0 : Fin d → ℝ), ∀ ξ ζ,
    ‖(k (x + h) - k x - linearKernel k' h) ξ ζ‖ₑ ≤
      (ε : ℝ≥0∞) * (‖h‖₊ : ℝ≥0∞) * M.weight ξ ζ

/-- The kernel Taylor criterion gives a genuine Fréchet derivative in
operator norm.  In particular it justifies differentiating a weakly
singular Schur operator, rather than only each scalar matrix element. -/
theorem hasFDerivAt_of_kernelDifferentiates
    (A : (Fin d → ℝ) → Operator μ V W)
    (k : (Fin d → ℝ) → Kernel X V W)
    (A' : Fin d → Operator μ V W) (k' : Fin d → Kernel X V W)
    (hA : ∀ t, IntegralRepresentation (A t) (k t))
    (hA' : ∀ i, IntegralRepresentation (A' i) (k' i))
    (hk : ∀ t, AEStronglyMeasurable (Function.uncurry (k t)) (μ.prod μ))
    (hk' : ∀ i, AEStronglyMeasurable (Function.uncurry (k' i)) (μ.prod μ))
    (M : SchurMajorant μ) (x : Fin d → ℝ)
    (hTaylor : KernelDifferentiates M k k' x) :
    HasFDerivAt A (coordinateDerivative A') x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hB : 0 < (M.bound : ℝ) + 1 := by positivity
  let δ : ℝ≥0 := ⟨ε / ((M.bound : ℝ) + 1), (div_pos hε hB).le⟩
  have hδ : 0 < δ := div_pos hε hB
  have hδB : (δ : ℝ) * M.bound ≤ ε := by
    have he : (δ : ℝ) * ((M.bound : ℝ) + 1) = ε := div_mul_cancel₀ _ hB.ne'
    nlinarith [δ.coe_nonneg]
  filter_upwards [hTaylor δ hδ] with h hh
  have hrep := ((hA (x + h)).sub (hA x)).sub
    (IntegralRepresentation.coordinateDerivative A' k' hA' h)
  have hmeas := ((hk (x + h)).sub (hk x)).sub
    (aestronglyMeasurable_linearKernel hk' h)
  have hnorm := norm_le_of_representation_majorant hrep hmeas M (δ * ‖h‖₊)
    (fun ξ ζ => by simpa only [ENNReal.coe_mul] using hh ξ ζ)
  calc
    ‖A (x + h) - A x - coordinateDerivative A' h‖ ≤
        ((δ * ‖h‖₊ : ℝ≥0) : ℝ) * M.bound := hnorm
    _ = ((δ : ℝ) * M.bound) * ‖h‖ := by simp only [NNReal.coe_mul, coe_nnNorm]; ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hδB (norm_nonneg _)

/-- Uniform weighted continuity of the explicit kernel.  Together with
the Schur bounds this implies continuity in operator norm. -/
def KernelContinuous (M : SchurMajorant μ)
    (k : (Fin d → ℝ) → Kernel X V W) (x : Fin d → ℝ) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ t in 𝓝 x, ∀ ξ ζ,
    ‖(k t - k x) ξ ζ‖ₑ ≤ (ε : ℝ≥0∞) * M.weight ξ ζ

theorem continuousAt_of_kernelContinuous
    (A : (Fin d → ℝ) → Operator μ V W)
    (k : (Fin d → ℝ) → Kernel X V W)
    (hA : ∀ t, IntegralRepresentation (A t) (k t))
    (hk : ∀ t, AEStronglyMeasurable (Function.uncurry (k t)) (μ.prod μ))
    (M : SchurMajorant μ) (x : Fin d → ℝ)
    (hcont : KernelContinuous M k x) : ContinuousAt A x := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hB : 0 < (M.bound : ℝ) + 1 := by positivity
  let δ : ℝ≥0 := ⟨(ε / 2) / ((M.bound : ℝ) + 1), (div_pos (half_pos hε) hB).le⟩
  have hδ : 0 < δ := div_pos (half_pos hε) hB
  have hδB : (δ : ℝ) * M.bound ≤ ε / 2 := by
    have he : (δ : ℝ) * ((M.bound : ℝ) + 1) = ε / 2 := div_mul_cancel₀ _ hB.ne'
    nlinarith [δ.coe_nonneg]
  filter_upwards [hcont δ hδ] with t ht
  rw [dist_eq_norm]
  exact (norm_le_of_representation_majorant ((hA t).sub (hA x))
    ((hk t).sub (hk x)) M δ ht).trans_lt (hδB.trans_lt (half_lt_self hε))

omit [SFinite μ] in
theorem contDiffOn_coordinateDerivative
    {A : Fin d → (Fin d → ℝ) → Operator μ V W}
    {U : Set (Fin d → ℝ)} {r : ℕ∞ω}
    (hA : ∀ i, ContDiffOn ℝ r (A i) U) :
    ContDiffOn ℝ r (fun t => coordinateDerivative (fun i => A i t)) U := by
  apply ContDiffOn.sum
  intro i _
  exact contDiffOn_const.smulRight (hA i)

/-- A finite kernel-jet criterion for operator-norm C^q regularity.

For each word of at most q coordinate labels, supply the explicit kernel
and its integral operator.  Weighted continuity is checked for those
kernels; for words of length below q, check the first-order pointwise
Taylor remainder against the same Schur majorant.  These are concrete
kernel estimates, and no regularity of the operator family is assumed.

The word i::w labels the i-th coordinate derivative of the w-th kernel.
Taking q=4 supplies exactly the operator-norm regularity needed by the
moving-kernel criterion, once the estimates for that kernel are proved.
-/
theorem contDiffOn_of_schur_kernel_jets
    (q : ℕ) (U : Set (Fin d → ℝ)) (hU : IsOpen U)
    (A : List (Fin d) → (Fin d → ℝ) → Operator μ V W)
    (k : List (Fin d) → (Fin d → ℝ) → Kernel X V W)
    (hA : ∀ w t, IntegralRepresentation (A w t) (k w t))
    (hk : ∀ w t, AEStronglyMeasurable (Function.uncurry (k w t)) (μ.prod μ))
    (M : SchurMajorant μ)
    (hcont : ∀ w, w.length ≤ q → ∀ x ∈ U, KernelContinuous M (k w) x)
    (hTaylor : ∀ w, w.length < q → ∀ x ∈ U,
      KernelDifferentiates M (k w) (fun i => k (i :: w) x) x) :
    ContDiffOn ℝ q (A []) U := by
  have hderiv (w : List (Fin d)) (hw : w.length < q)
      (x : Fin d → ℝ) (hx : x ∈ U) :
      HasFDerivAt (A w) (coordinateDerivative (fun i => A (i :: w) x)) x :=
    hasFDerivAt_of_kernelDifferentiates (A w) (k w) _ _
      (hA w) (fun i => hA (i :: w) x) (hk w) (fun i => hk (i :: w) x)
      M x (hTaylor w hw x hx)
  have hsmooth : ∀ r : ℕ, ∀ w : List (Fin d), w.length + r ≤ q →
      ContDiffOn ℝ r (A w) U := by
    intro r
    induction r with
    | zero =>
        intro w hw
        simp only [Nat.cast_zero, contDiffOn_zero]
        intro x hx
        exact (continuousAt_of_kernelContinuous (A w) (k w) (hA w) (hk w)
          M x (hcont w (by simpa using hw) x hx)).continuousWithinAt
    | succ r ih =>
        intro w hw
        have hw' : w.length < q := by omega
        rw [show ((r + 1 : ℕ) : ℕ∞ω) = (r : ℕ∞ω) + 1 by simp,
          contDiffOn_succ_iff_fderiv_of_isOpen hU]
        refine ⟨fun x hx => (hderiv w hw' x hx).differentiableAt.differentiableWithinAt,
          (by simp), ?_⟩
        apply (contDiffOn_coordinateDerivative (fun i =>
          ih (i :: w) (by simp only [List.length_cons]; omega))).congr
        intro x hx
        exact (hderiv w hw' x hx).fderiv
  exact hsmooth q [] (by simp)

omit [SFinite μ] in
/-- A local weighted Lipschitz bound is enough for the kernel continuity
condition; the constant may depend on the parameter base point. -/
theorem kernelContinuous_of_lipschitzBound
    (M : SchurMajorant μ) (k : (Fin d → ℝ) → Kernel X V W)
    (x : Fin d → ℝ) (C : ℝ≥0)
    (hbound : ∀ᶠ t in 𝓝 x, ∀ ξ ζ,
      ‖(k t - k x) ξ ζ‖ₑ ≤
        (C : ℝ≥0∞) * (‖t - x‖₊ : ℝ≥0∞) * M.weight ξ ζ) :
    KernelContinuous M k x := by
  intro ε hε
  have hlim : Tendsto (fun t : Fin d → ℝ => (C : ℝ) * ‖t - x‖) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun t : Fin d → ℝ => (C : ℝ) * ‖t - x‖) := by fun_prop
    simpa using hc.tendsto x
  have hsmall : ∀ᶠ t in 𝓝 x, (C : ℝ) * ‖t - x‖ < ε :=
    (tendsto_order.1 hlim).2 _ hε
  filter_upwards [hbound, hsmall] with t ht hs
  have he : (C : ℝ≥0∞) * (‖t - x‖₊ : ℝ≥0∞) ≤ ε := by
    rw [← ENNReal.coe_mul, ENNReal.coe_le_coe]
    exact_mod_cast hs.le
  intro ξ ζ
  exact (ht ξ ζ).trans (mul_le_mul_left he _)

omit [SFinite μ] in
/-- A local quadratic weighted Taylor bound gives the required uniform
little-o remainder.  This is a direct quantitative hypothesis that can be
obtained from parameter second-derivative estimates of an explicit kernel. -/
theorem kernelDifferentiates_of_quadraticBound
    (M : SchurMajorant μ) (k : (Fin d → ℝ) → Kernel X V W)
    (k' : Fin d → Kernel X V W) (x : Fin d → ℝ) (C : ℝ≥0)
    (hbound : ∀ᶠ h in 𝓝 (0 : Fin d → ℝ), ∀ ξ ζ,
      ‖(k (x + h) - k x - linearKernel k' h) ξ ζ‖ₑ ≤
        (C : ℝ≥0∞) * (‖h‖₊ : ℝ≥0∞) ^ 2 * M.weight ξ ζ) :
    KernelDifferentiates M k k' x := by
  intro ε hε
  have hlim : Tendsto (fun h : Fin d → ℝ => (C : ℝ) * ‖h‖)
      (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun h : Fin d → ℝ => (C : ℝ) * ‖h‖) := by fun_prop
    simpa using hc.tendsto (0 : Fin d → ℝ)
  have hsmall : ∀ᶠ h in 𝓝 (0 : Fin d → ℝ), (C : ℝ) * ‖h‖ < ε :=
    (tendsto_order.1 hlim).2 _ hε
  filter_upwards [hbound, hsmall] with h hh hs
  have he : (C : ℝ≥0∞) * (‖h‖₊ : ℝ≥0∞) ≤ ε := by
    rw [← ENNReal.coe_mul, ENNReal.coe_le_coe]
    exact_mod_cast hs.le
  intro ξ ζ
  calc
    ‖(k (x + h) - k x - linearKernel k' h) ξ ζ‖ₑ ≤
        (C : ℝ≥0∞) * (‖h‖₊ : ℝ≥0∞) ^ 2 * M.weight ξ ζ := hh ξ ζ
    _ = ((C : ℝ≥0∞) * (‖h‖₊ : ℝ≥0∞)) *
        (‖h‖₊ : ℝ≥0∞) * M.weight ξ ζ := by rw [pow_two, ← mul_assoc]
    _ ≤ (ε : ℝ≥0∞) * (‖h‖₊ : ℝ≥0∞) * M.weight ξ ζ :=
      mul_le_mul_left (mul_le_mul_left he _) _

/-- A fully quantitative C^q criterion: locally Lipschitz kernel jets
through order q and quadratic Taylor remainders below order q, all
dominated by one weakly singular Schur majorant. -/
theorem contDiffOn_of_lipschitz_quadratic_schur_estimates
    (q : ℕ) (U : Set (Fin d → ℝ)) (hU : IsOpen U)
    (A : List (Fin d) → (Fin d → ℝ) → Operator μ V W)
    (k : List (Fin d) → (Fin d → ℝ) → Kernel X V W)
    (hA : ∀ w t, IntegralRepresentation (A w t) (k w t))
    (hk : ∀ w t, AEStronglyMeasurable (Function.uncurry (k w t)) (μ.prod μ))
    (M : SchurMajorant μ)
    (hlip : ∀ w, w.length ≤ q → ∀ x ∈ U, ∃ C : ℝ≥0,
      ∀ᶠ t in 𝓝 x, ∀ ξ ζ,
        ‖(k w t - k w x) ξ ζ‖ₑ ≤
          (C : ℝ≥0∞) * (‖t - x‖₊ : ℝ≥0∞) * M.weight ξ ζ)
    (hquad : ∀ w, w.length < q → ∀ x ∈ U, ∃ C : ℝ≥0,
      ∀ᶠ h in 𝓝 (0 : Fin d → ℝ), ∀ ξ ζ,
        ‖(k w (x + h) - k w x - linearKernel (fun i => k (i :: w) x) h) ξ ζ‖ₑ ≤
          (C : ℝ≥0∞) * (‖h‖₊ : ℝ≥0∞) ^ 2 * M.weight ξ ζ) :
    ContDiffOn ℝ q (A []) U := by
  apply contDiffOn_of_schur_kernel_jets q U hU A k hA hk M
  · intro w hw x hx
    obtain ⟨C, hC⟩ := hlip w hw x hx
    exact kernelContinuous_of_lipschitzBound M (k w) x C hC
  · intro w hw x hx
    obtain ⟨C, hC⟩ := hquad w hw x hx
    exact kernelDifferentiates_of_quadraticBound M (k w) _ x C hC

/-- End-to-end kernel criterion.  Every derivative operator is constructed
as an actual Schur integral operator from its dominated kernel.  An
existing bounded operator with the zeroth kernel then inherits C^q
operator-norm regularity by equality of its L² representatives.

Only explicit kernel measurability, domination, weighted continuity and
Taylor estimates are supplied.  There is no existence or regularity
hypothesis for the derivative operator family.
-/
theorem contDiffOn_of_dominated_kernel_jets
    (q : ℕ) (U : Set (Fin d → ℝ)) (hU : IsOpen U)
    (k : List (Fin d) → (Fin d → ℝ) → Kernel X V W)
    (hk : ∀ w t, AEStronglyMeasurable (Function.uncurry (k w t)) (μ.prod μ))
    (M : SchurMajorant μ)
    (hbound : ∀ w t, ∃ C : ℝ≥0, ∀ ξ ζ,
      ‖k w t ξ ζ‖ₑ ≤ (C : ℝ≥0∞) * M.weight ξ ζ)
    (hcont : ∀ w, w.length ≤ q → ∀ x ∈ U, KernelContinuous M (k w) x)
    (hTaylor : ∀ w, w.length < q → ∀ x ∈ U,
      KernelDifferentiates M (k w) (fun i => k (i :: w) x) x)
    (A : (Fin d → ℝ) → Operator μ V W)
    (hA : ∀ t ∈ U, ∀ f : Lp V 2 μ, A t f =ᵐ[μ] schurIntegral μ (k [] t) f) :
    ContDiffOn ℝ q A U := by
  let J (w : List (Fin d)) (t : Fin d → ℝ) : Operator μ V W :=
    M.operator (k w t) (hk w t) (hbound w t)
  have hJ (w : List (Fin d)) (t : Fin d → ℝ) :
      IntegralRepresentation (J w t) (k w t) :=
    M.operator_representation (k w t) (hk w t) (hbound w t)
  apply (contDiffOn_of_schur_kernel_jets q U hU J k hJ hk M hcont hTaylor).congr
  intro t ht
  apply IntegralRepresentation.eq_of_same_kernel (k := k [] t) _ (hJ [] t)
  exact ⟨(hJ [] t).integrable, hA t ht⟩

/-- Quantitative form of the end-to-end criterion.  In particular q=4
applies once weighted Lipschitz and quadratic-remainder estimates for the
explicit transported kernel and its finite jets have been established. -/
theorem contDiffOn_of_dominated_lipschitz_quadratic_kernel_jets
    (q : ℕ) (U : Set (Fin d → ℝ)) (hU : IsOpen U)
    (k : List (Fin d) → (Fin d → ℝ) → Kernel X V W)
    (hk : ∀ w t, AEStronglyMeasurable (Function.uncurry (k w t)) (μ.prod μ))
    (M : SchurMajorant μ)
    (hbound : ∀ w t, ∃ C : ℝ≥0, ∀ ξ ζ,
      ‖k w t ξ ζ‖ₑ ≤ (C : ℝ≥0∞) * M.weight ξ ζ)
    (hlip : ∀ w, w.length ≤ q → ∀ x ∈ U, ∃ C : ℝ≥0,
      ∀ᶠ t in 𝓝 x, ∀ ξ ζ,
        ‖(k w t - k w x) ξ ζ‖ₑ ≤
          (C : ℝ≥0∞) * (‖t - x‖₊ : ℝ≥0∞) * M.weight ξ ζ)
    (hquad : ∀ w, w.length < q → ∀ x ∈ U, ∃ C : ℝ≥0,
      ∀ᶠ h in 𝓝 (0 : Fin d → ℝ), ∀ ξ ζ,
        ‖(k w (x + h) - k w x - linearKernel (fun i => k (i :: w) x) h) ξ ζ‖ₑ ≤
          (C : ℝ≥0∞) * (‖h‖₊ : ℝ≥0∞) ^ 2 * M.weight ξ ζ)
    (A : (Fin d → ℝ) → Operator μ V W)
    (hA : ∀ t ∈ U, ∀ f : Lp V 2 μ, A t f =ᵐ[μ] schurIntegral μ (k [] t) f) :
    ContDiffOn ℝ q A U := by
  apply contDiffOn_of_dominated_kernel_jets q U hU k hk M hbound _ _ A hA
  · intro w hw x hx
    obtain ⟨C, hC⟩ := hlip w hw x hx
    exact kernelContinuous_of_lipschitzBound M (k w) x C hC
  · intro w hw x hx
    obtain ⟨C, hC⟩ := hquad w hw x hx
    exact kernelDifferentiates_of_quadraticBound M (k w) _ x C hC

end Parameters

end ClassicalAnalysis.SzegoDiagonals.ExistingParametricSchur

/-! ## A Schur majorant for the spherical weak singularity

The majorant for the weak singularity `|η − θ|^{−α}` on the unit sphere, in particular for the
exponent `2 − m` of the Kerzman–Stein kernel after cancellation.
-/

open MeasureTheory Filter ClassicalAnalysis
open scoped ENNReal NNReal Topology ContDiff

open ClassicalAnalysis.SzegoDiagonals

namespace ClassicalAnalysis.SzegoDiagonals.ExistingParametricSchur


section SphereMajorant


/-- The actual spherical weak singularity.  With alpha=m-2 its exponent
is 2-m, the order of the Kerzman--Stein kernel after cancellation. -/
def sphereWeakWeight (m : ℕ) (α : ℝ) (θ η : unitSphere m) : ℝ≥0∞ :=
  ENNReal.ofReal (‖(η : EuclideanSpace ℝ (Fin m)) - θ‖ ^ (-α))

/-- The uniform Schur integrability of the spherical weak singularity is
proved from the reference library's surface-measure bounds and the exact
identification of the two sphere measures. -/
theorem exists_sphereWeakMajorant (m : ℕ) (hm : 0 < m) (α : ℝ)
    (hα0 : 0 ≤ α) (hα : α < (m : ℝ) - 1) :
    ∃ M : SchurMajorant (sphereMeasure m), M.weight = sphereWeakWeight m α := by
  obtain ⟨B, hB, hbound⟩ := (unitBallDomain m).exists_lintegral_rpow_neg_le hm hα0 hα
  have hrow (θ : unitSphere m) :
      ∫⁻ η, sphereWeakWeight m α θ η ∂sphereMeasure m ≤
        (Real.toNNReal B : ℝ≥0∞) := by
    have h := hbound (θ : EuclideanSpace ℝ (Fin m))
    have hf : Measurable (fun ζ : EuclideanSpace ℝ (Fin m) =>
        ENNReal.ofReal (‖ζ - θ‖ ^ (-α))) := by fun_prop
    rw [ExistingSphereTransport.unitBall_surfaceMeasure_eq_map m hm,
      lintegral_map hf measurable_subtype_coe] at h
    exact h
  refine ⟨⟨sphereWeakWeight m α, Real.toNNReal B, hrow, ?_⟩, rfl⟩
  intro η
  convert hrow η using 1
  apply lintegral_congr_ae
  filter_upwards [] with θ
  simp only [sphereWeakWeight, norm_sub_rev]

/-- The precise exponent required for the moving Kerzman--Stein operator,
in every relevant dimension, has a concrete Schur-integrable majorant. -/
theorem exists_kerzmanSteinSphereMajorant (m : ℕ) (hm : 2 ≤ m) :
    ∃ M : SchurMajorant (sphereMeasure m),
      M.weight = sphereWeakWeight m ((m : ℝ) - 2) :=
  exists_sphereWeakMajorant m (by omega) _
    (by have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
        linarith) (by linarith)

end SphereMajorant

end ClassicalAnalysis.SzegoDiagonals.ExistingParametricSchur

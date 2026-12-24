/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Smooth.Position
public import ClassicalAnalysis.Calculus.ParametricSmoothPi

/-!
# Clifford-valued parametric integrals: the operators pass under the integral

For a family `F a` of Clifford-valued functions on `ℝⁿ`, `a` in a compact space `α` with a finite
measure `μ`, given on an open set `U` by a kernel `Φ(x, j a)` that is `C^∞` on an open
`W ⊇ U × j(α)` (`IsSmoothKernelOn`), the integral `x ↦ ∫ F a x dμ(a)` (`cliffordParamIntegral`,
coordinatewise) is smooth on `U`, and the coordinate derivatives, the Laplacian and the Dirac
operator pass under the integral (`smoothPartial_cliffordParamIntegral`,
`smoothLaplacian_iterate_cliffordParamIntegral`, `smoothDirac_cliffordParamIntegral`). So if every
`Δᵏ F a` is monogenic on `U`, so is `Δᵏ` of the integral
(`smoothMonogenicOnNhd_smoothLaplacian_iterate_cliffordParamIntegral`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {α P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-- **The Clifford-valued integral** `∫ F(a) dμ(a)`, coordinatewise. -/
def cliffordParamIntegral [MeasurableSpace α] (μ : Measure α) (F : α → EuclideanCliffordAlgebra n) :
    EuclideanCliffordAlgebra n :=
  (𝔈 n).symm (∫ a, 𝔈 n (F a) ∂μ)

/-- **A smooth kernel family on `U`**: `F a x = Φ(x, j a)` in coordinates for `x ∈ U`, with `Φ`
smooth on an open `W ⊇ U × j(α)`. -/
def IsSmoothKernelOn (j : α → P) (U : Set (EuclideanPoint n))
    (F : α → EuclideanPoint n → EuclideanCliffordAlgebra n) : Prop :=
  ∃ Φ : EuclideanPoint n × P → EuclideanCliffordCoordinates n, ∃ W : Set (EuclideanPoint n × P),
    IsOpen W ∧ ContDiffOn ℝ ∞ Φ W ∧ (∀ x ∈ U, ∀ a, (x, j a) ∈ W) ∧
      ∀ x ∈ U, ∀ a, 𝔈 n (F a x) = Φ (x, j a)

variable {j : α → P} {U : Set (EuclideanPoint n)}
  {F G : α → EuclideanPoint n → EuclideanCliffordAlgebra n}

theorem IsSmoothKernelOn.congr (h : IsSmoothKernelOn j U F) (hFG : ∀ a, EqOn (F a) (G a) U) :
    IsSmoothKernelOn j U G := by
  obtain ⟨Φ, W, hW, hΦ, hUW, hF⟩ := h
  exact ⟨Φ, W, hW, hΦ, hUW, fun x hx a => by rw [← hFG a hx, hF x hx a]⟩

theorem IsSmoothKernelOn.cliffordSmoothOn (h : IsSmoothKernelOn j U F)
    (a : α) : CliffordSmoothOn (F a) U := by
  obtain ⟨Φ, W, hW, hΦ, hUW, hF⟩ := h
  refine (hΦ.comp ((contDiff_id.prodMk contDiff_const).contDiffOn (s := U))
    fun x hx => hUW x hx a).congr fun x hx => ?_
  exact hF x hx a

theorem IsSmoothKernelOn.add_mul (hF : IsSmoothKernelOn j U F) (hG : IsSmoothKernelOn j U G)
    (c : EuclideanCliffordAlgebra n) :
    IsSmoothKernelOn j U fun a x => c * F a x + G a x := by
  obtain ⟨Φ, W, hW, hΦ, hUW, hF⟩ := hF
  obtain ⟨Ψ, W', hW', hΨ, hUW', hG⟩ := hG
  set L : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
    LinearMap.toContinuousLinearMap ((𝔈 n).toLinearMap ∘ₗ LinearMap.mulLeft ℝ c ∘ₗ
      (𝔈 n).symm.toLinearMap)
  refine ⟨fun z => L (Φ z) + Ψ z, W ∩ W', hW.inter hW',
    ((L.contDiff.comp_contDiffOn (hΦ.mono inter_subset_left)).add (hΨ.mono inter_subset_right)),
    fun x hx a => ⟨hUW x hx a, hUW' x hx a⟩, fun x hx a => ?_⟩
  have hL : ∀ b, L (𝔈 n b) = 𝔈 n (c * b) := fun b => by simp [L]
  rw [map_add, ← hL, hF x hx a, hG x hx a]

theorem isSmoothKernelOn_zero : IsSmoothKernelOn j U fun (_ : α) (_ : EuclideanPoint n) =>
    (0 : EuclideanCliffordAlgebra n) :=
  ⟨fun _ => 0, univ, isOpen_univ, contDiffOn_const, fun _ _ _ => trivial, fun _ _ _ => by simp⟩

theorem IsSmoothKernelOn.sum_mul {ι : Type*} (s : Finset ι)
    {F : ι → α → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : ∀ i ∈ s, IsSmoothKernelOn j U (F i)) (c : ι → EuclideanCliffordAlgebra n) :
    IsSmoothKernelOn j U fun a x => ∑ i ∈ s, c i * F i a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isSmoothKernelOn_zero (j := j) (U := U) (n := n))
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hF i (Finset.mem_insert_self _ _)).add_mul
        (ih fun k hk => hF k (Finset.mem_insert_of_mem hk)) (c i)

section Integral

variable [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  [SecondCountableTopology α] {μ : Measure α} [IsFiniteMeasure μ]

omit [SecondCountableTopology α] in
private theorem integrable_coord (hj : Continuous j) (h : IsSmoothKernelOn j U F) {x}
    (hx : x ∈ U) : Integrable (fun a => 𝔈 n (F a x)) μ := by
  obtain ⟨Φ, W, hW, hΦ, hUW, hF⟩ := h
  have : Continuous fun a => Φ (x, j a) :=
    hΦ.continuousOn.comp_continuous (continuous_const.prodMk hj) fun a => hUW x hx a
  exact (this.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr
    (ae_of_all _ fun a => (hF x hx a).symm)

/-- The integral of a smooth kernel family is smooth on `U`. -/
theorem IsSmoothKernelOn.cliffordSmoothOn_integral (hj : Continuous j) (hU : IsOpen U)
    (h : IsSmoothKernelOn j U F) :
    CliffordSmoothOn (fun x => cliffordParamIntegral μ fun a => F a x) U := by
  obtain ⟨Φ, W, hW, hΦ, hUW, hF⟩ := h
  refine (contDiffOn_integral_pi_of_contDiffOn (μ := μ) hW hΦ hj hU hUW).congr fun x hx => ?_
  simp only [cliffordCoordinates, cliffordParamIntegral, LinearEquiv.apply_symm_apply]
  exact integral_congr_ae (ae_of_all _ fun a => hF x hx a)

end Integral

/-- **The coordinate derivatives of a smooth kernel family form a smooth kernel family.** -/
theorem IsSmoothKernelOn.smoothPartial (hU : IsOpen U) (h : IsSmoothKernelOn j U F)
    (i : Fin n) : IsSmoothKernelOn j U fun a => smoothPartial i (F a) := by
  obtain ⟨Φ, W, hW, hΦ, hUW, hF⟩ := h
  refine ⟨fun z => fderiv ℝ Φ z (Pi.single i 1, 0), W, hW,
    (hΦ.fderiv_of_isOpen hW (m := ∞) (by simp)).clm_apply contDiffOn_const, hUW, fun x hx a => ?_⟩
  have hd : DifferentiableAt ℝ Φ (x, j a) :=
    (hΦ.contDiffAt (hW.mem_nhds (hUW x hx a))).differentiableAt (by simp)
  have heq : cliffordCoordinates (F a) =ᶠ[𝓝 x] fun y => Φ (y, j a) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hF y hy a
  have hc : HasFDerivAt (fun y => Φ (y, j a)) ((fderiv ℝ Φ (x, j a)).comp
      (ContinuousLinearMap.inl ℝ (EuclideanPoint n) P)) x :=
    hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (j a))
  have hdF : DifferentiableAt ℝ (cliffordCoordinates (F a)) x :=
    hc.differentiableAt.congr_of_eventuallyEq heq
  rw [← cliffordCoordinates_apply, cliffordCoordinates_smoothPartial_apply i (F a) x hdF,
    heq.fderiv_eq, hc.fderiv]
  rfl

/-- The Laplacian of a smooth kernel family on `U` is a smooth kernel family. -/
theorem IsSmoothKernelOn.smoothLaplacian (hU : IsOpen U)
    (h : IsSmoothKernelOn j U F) : IsSmoothKernelOn j U fun a => smoothLaplacian (F a) := by
  have hs := IsSmoothKernelOn.sum_mul Finset.univ (fun i _ => (h.smoothPartial hU i).smoothPartial
    hU i) (fun _ => (1 : EuclideanCliffordAlgebra n))
  refine hs.congr fun a x hx => ?_
  rw [cliffordSmoothOn_smoothLaplacian_eqOn_sum (h.cliffordSmoothOn a) hU hx]
  simp

section Integral

variable [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  [SecondCountableTopology α] {μ : Measure α} [IsFiniteMeasure μ]

/-- **Coordinate derivatives pass under the integral.** -/
theorem smoothPartial_cliffordParamIntegral (hj : Continuous j) (hU : IsOpen U)
    (h : IsSmoothKernelOn j U F) (i : Fin n) {x : EuclideanPoint n} (hx : x ∈ U) :
    smoothPartial i (fun x => cliffordParamIntegral μ fun a => F a x) x =
      cliffordParamIntegral μ fun a => smoothPartial i (F a) x := by
  obtain ⟨Φ', W', hW', hΦ', hUW', hF'⟩ := h.smoothPartial hU i
  obtain ⟨Φ, W, hW, hΦ, hUW, hF⟩ := h
  have hcoord : cliffordCoordinates (fun x => cliffordParamIntegral μ fun a => F a x) =ᶠ[𝓝 x]
      fun x => ∫ a, Φ (x, j a) ∂μ := by
    filter_upwards [hU.mem_nhds hx] with y hy
    simp only [cliffordCoordinates, cliffordParamIntegral, LinearEquiv.apply_symm_apply]
    exact integral_congr_ae (ae_of_all _ fun a => hF y hy a)
  have hdiff : DifferentiableAt ℝ (cliffordCoordinates
      (fun x => cliffordParamIntegral μ fun a => F a x)) x :=
    (((contDiffOn_integral_pi_of_contDiffOn (μ := μ) hW hΦ hj hU hUW).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)).congr_of_eventuallyEq hcoord
  apply (𝔈 n).injective
  rw [← cliffordCoordinates_apply, cliffordCoordinates_smoothPartial_apply i _ x hdiff,
    hcoord.fderiv_eq, fderiv_integral_pi_apply_of_contDiffOn hW hΦ hj hU hUW hx,
    cliffordParamIntegral, LinearEquiv.apply_symm_apply]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  have hd : DifferentiableAt ℝ Φ (x, j a) :=
    (hΦ.contDiffAt (hW.mem_nhds (hUW x hx a))).differentiableAt (by simp)
  have heq : cliffordCoordinates (F a) =ᶠ[𝓝 x] fun y => Φ (y, j a) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hF y hy a
  have hc : HasFDerivAt (fun y => Φ (y, j a)) ((fderiv ℝ Φ (x, j a)).comp
      (ContinuousLinearMap.inl ℝ (EuclideanPoint n) P)) x :=
    hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (j a))
  dsimp only
  rw [← cliffordCoordinates_apply, cliffordCoordinates_smoothPartial_apply i (F a) x
    (hc.differentiableAt.congr_of_eventuallyEq heq), heq.fderiv_eq, hc.fderiv]
  rfl

omit [SecondCountableTopology α] in
/-- The integral is linear: `∫ (c F a + G a) = c ∫ F + ∫ G` for left multiplication by a
constant. -/
theorem cliffordParamIntegral_add_mul (hj : Continuous j) (hF : IsSmoothKernelOn j U F)
    (hG : IsSmoothKernelOn j U G) (c : EuclideanCliffordAlgebra n) {x : EuclideanPoint n}
    (hx : x ∈ U) :
    (cliffordParamIntegral μ fun a => c * F a x + G a x) =
      c * cliffordParamIntegral μ (fun a => F a x) + cliffordParamIntegral μ fun a => G a x := by
  set L : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
    LinearMap.toContinuousLinearMap ((𝔈 n).toLinearMap ∘ₗ LinearMap.mulLeft ℝ c ∘ₗ
      (𝔈 n).symm.toLinearMap)
  have hL : ∀ b, L (𝔈 n b) = 𝔈 n (c * b) := fun b => by simp [L]
  have hiF := integrable_coord (μ := μ) hj hF hx
  have hiG := integrable_coord (μ := μ) hj hG hx
  apply (𝔈 n).injective
  simp only [cliffordParamIntegral, map_add, LinearEquiv.apply_symm_apply]
  simp_rw [← hL]
  rw [integral_add (L.integrable_comp hiF) hiG, L.integral_comp_comm hiF,
      LinearEquiv.apply_symm_apply]

omit [SecondCountableTopology α] in
theorem cliffordParamIntegral_sum_mul (hj : Continuous j) {ι : Type*} (s : Finset ι)
    {F : ι → α → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : ∀ i ∈ s, IsSmoothKernelOn j U (F i)) (c : ι → EuclideanCliffordAlgebra n)
    {x : EuclideanPoint n} (hx : x ∈ U) :
    (cliffordParamIntegral μ fun a => ∑ i ∈ s, c i * F i a x) =
      ∑ i ∈ s, c i * cliffordParamIntegral μ fun a => F i a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cliffordParamIntegral]
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [cliffordParamIntegral_add_mul hj (hF i (Finset.mem_insert_self _ _))
        (IsSmoothKernelOn.sum_mul s (fun k hk => hF k (Finset.mem_insert_of_mem hk)) c) _ hx,
        ih fun k hk => hF k (Finset.mem_insert_of_mem hk)]

/-- **The Laplacian passes under the integral.** -/
theorem smoothLaplacian_cliffordParamIntegral (hj : Continuous j) (hU : IsOpen U)
    (h : IsSmoothKernelOn j U F) {x : EuclideanPoint n} (hx : x ∈ U) :
    smoothLaplacian (fun x => cliffordParamIntegral μ fun a => F a x) x =
      cliffordParamIntegral μ fun a => smoothLaplacian (F a) x := by
  rw [cliffordSmoothOn_smoothLaplacian_eqOn_sum (h.cliffordSmoothOn_integral hj hU) hU hx]
  dsimp only
  have h1 : ∀ i : Fin n, smoothPartial i (smoothPartial i
      (fun x => cliffordParamIntegral μ fun a => F a x)) x =
      cliffordParamIntegral μ fun a => smoothPartial i (smoothPartial i (F a)) x := fun i => by
    have heq : EqOn (smoothPartial i (fun x => cliffordParamIntegral μ fun a => F a x))
        (fun x => cliffordParamIntegral μ fun a => smoothPartial i (F a) x) U := fun y hy =>
      smoothPartial_cliffordParamIntegral hj hU h i hy
    rw [smoothPartial_congr_of_eventuallyEq i (heq.eventuallyEq_of_mem (hU.mem_nhds hx)),
      smoothPartial_cliffordParamIntegral hj hU (h.smoothPartial hU i) i hx]
  simp only [h1]
  have hsum := cliffordParamIntegral_sum_mul (μ := μ) hj Finset.univ
    (fun i _ => (h.smoothPartial hU i).smoothPartial hU i) (fun _ => 1) hx
  simp only [one_mul] at hsum
  rw [← hsum]
  congr 1
  funext a
  rw [cliffordSmoothOn_smoothLaplacian_eqOn_sum (h.cliffordSmoothOn a) hU hx]

/-- **Iterated Laplacians pass under the integral.** -/
theorem smoothLaplacian_iterate_cliffordParamIntegral (hj : Continuous j) (hU : IsOpen U)
    (h : IsSmoothKernelOn j U F) (k : ℕ) :
    IsSmoothKernelOn j U (fun a => smoothLaplacian^[k] (F a)) ∧
      EqOn (smoothLaplacian^[k] fun x => cliffordParamIntegral μ fun a => F a x)
        (fun x => cliffordParamIntegral μ fun a => smoothLaplacian^[k] (F a) x) U := by
  induction k with
  | zero => exact ⟨h, fun _ _ => rfl⟩
  | succ k ih =>
      refine ⟨?_, fun x hx => ?_⟩
      · simpa only [Function.iterate_succ_apply'] using ih.1.smoothLaplacian hU
      · rw [Function.iterate_succ_apply', smoothLaplacian_congr_of_eventuallyEq
          (ih.2.eventuallyEq_of_mem (hU.mem_nhds hx)),
          smoothLaplacian_cliffordParamIntegral hj hU ih.1 hx]
        simp only [Function.iterate_succ_apply']

/-- **The Dirac operator passes under the integral.** -/
theorem smoothDirac_cliffordParamIntegral (hj : Continuous j) (hU : IsOpen U)
    (h : IsSmoothKernelOn j U F) {x : EuclideanPoint n} (hx : x ∈ U) :
    smoothDirac (fun x => cliffordParamIntegral μ fun a => F a x) x =
      cliffordParamIntegral μ fun a => smoothDirac (F a) x := by
  simp only [smoothDirac, smul_eq_mul, smoothPartial_cliffordParamIntegral hj hU h _ hx]
  exact (cliffordParamIntegral_sum_mul hj Finset.univ (fun i _ => h.smoothPartial hU i)
    (fun i => CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) hx).symm

/-- **Monogenicity passes to the integral**: if `Δᵏ F a` is monogenic on `U` for every `a`, so is
`Δᵏ ∫ F a dμ(a)`. -/
theorem smoothMonogenicOnNhd_smoothLaplacian_iterate_cliffordParamIntegral (hj : Continuous j)
    (hU : IsOpen U) (h : IsSmoothKernelOn j U F) (k : ℕ)
    (hm : ∀ a, ∀ x ∈ U, smoothDirac (smoothLaplacian^[k] (F a)) x = 0) :
    SmoothMonogenicOnNhd (smoothLaplacian^[k] fun x => cliffordParamIntegral μ fun a =>
        F a x) U := by
  obtain ⟨hk, heq⟩ := smoothLaplacian_iterate_cliffordParamIntegral (μ := μ) hj hU h k
  rw [smoothMonogenicOnNhd_congr hU heq, smoothMonogenicOnNhd_iff_of_isOpen hU]
  refine ⟨hk.cliffordSmoothOn_integral hj hU, fun x hx => ?_⟩
  rw [smoothDirac_cliffordParamIntegral hj hU hk hx]
  simp [cliffordParamIntegral, hm _ x hx]

end Integral

end CliffordAnalysis

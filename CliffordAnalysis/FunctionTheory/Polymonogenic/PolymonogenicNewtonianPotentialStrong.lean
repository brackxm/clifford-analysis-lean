/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicNewtonianPotentialSmooth
public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicNewtonianPotentialBound

/-!
# The Newtonian potential of a `C^r` density is a strong solution

[BP82, 5.2]: for `f` of class `C^r`, `r ≥ 1`, on a bounded open `Ω ⊆ ℝ^{n+1}`, `n ≥ 1`, and integrable
there, `Φ = g_{k+1} ∗ f̃`, `f̃` the extension of `f` by `0`, is of class `C^{r+k}` in `Ω` with
`D^{k+1}Φ = f` there (`contDiffOn_and_ckPointDirac_iterate_ckNewtonianPotential_indicator`).

## The argument

For `ρ` of class `C^r` with compact support, `g_{k+1} ∗ ρ` is of class `C^{k+r}`: `k` derivatives
fall on the kernel and `r` on `ρ` (`contDiff_ckNewtonianPotential_of_contDiff`,
`ClassicalAnalysis/Lp/SingularKernelConvolution.lean`). Near `x₀ ∈ Ω`, `f̃ = χf + (f̃ − χf)` with a bump
`χ` equal to `1` near `x₀` and supported in `Ω`, and `g_{k+1} ∗ (f̃ − χf)` is smooth near `x₀`
(Property 1), so `Φ ∈ C^{r+k}(Ω)`. A weak solution of `D^{k+1}u = f` in `Ω` (5.1) of class
`C^{k+1}` is a strong one (`eqOn_ckPointDirac_iterate_of_isCKWeakSolution`): Green's identity on a
ball in `Ω` turns `∫ (ψD^{k+1})u` into `(−1)^{k+1} ∫ ψ D^{k+1}u` for `ψ` supported in the ball,
and the fundamental lemma of the calculus of variations, with `ψ = φ e₀`, `φ` real, does the rest.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-- **`Φ ∈ C^{k+r}`** for `ρ` of class `C^r` with compact support, `n ≥ 1`. -/
theorem contDiff_ckNewtonianPotential_of_contDiff (hn : 1 ≤ n) (k r : ℕ)
    {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : ContDiff ℝ r (fun y => 𝔈 n (ρ y))) (hρc : HasCompactSupport ρ) :
    ContDiff ℝ (k + r : ℕ) (fun x => 𝔈 n (ckNewtonianPotential k ρ x)) := by
  rw [coords_ckNewtonianPotential_eq_kernelConvolution]
  exact ClassicalAnalysis.contDiff_kernelConvolution_of_contDiff (by simp; omega) k r
    (contDiffOn_ckPolyFundamentalSolution k)
    (fun i hi => locallyIntegrable_norm_iteratedFDeriv_ckPolyFundamentalSolution hi) hρ
    (hρc.comp_left (map_zero _))

/-- The integrand of `Φ` is integrable for `ρ` continuous with compact support. -/
theorem integrable_ckNewtonianPotential_integrand_of_continuous (k : ℕ)
    {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : Continuous (fun y => 𝔈 n (ρ y))) (hρc : HasCompactSupport ρ) (x : EuclideanPoint (n + 1)) :
    Integrable (fun y => 𝔈 n (ckPolyFundamentalSolution n k (x - y) * ρ y)) := by
  obtain ⟨C, hC⟩ := hρ.bounded_above_of_compact_support (hρc.comp_left (map_zero _))
  simpa only [cliffordMulCoord_apply] using
    ClassicalAnalysis.integrable_kernelConvolution (μ := volume) (B := cliffordMulCoord n)
      (locallyIntegrable_ckPolyFundamentalSolution k) hρ.aestronglyMeasurable (C := C)
      (Eventually.of_forall hC) (hρc.comp_left (map_zero _)) x

/-- The Newtonian potential is additive in the density, where both integrands are integrable. -/
theorem coords_ckNewtonianPotential_add (k : ℕ)
    {ρ₁ ρ₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {x : EuclideanPoint (n + 1)}
    (h₁ : Integrable (fun y => 𝔈 n (ckPolyFundamentalSolution n k (x - y) * ρ₁ y)))
    (h₂ : Integrable (fun y => 𝔈 n (ckPolyFundamentalSolution n k (x - y) * ρ₂ y))) :
    𝔈 n (ckNewtonianPotential k (fun y => ρ₁ y + ρ₂ y) x) =
      𝔈 n (ckNewtonianPotential k ρ₁ x) + 𝔈 n (ckNewtonianPotential k ρ₂ x) := by
  simp only [coords_ckNewtonianPotential, mul_add, map_add]
  exact integral_add h₁ h₂

/-- The right Dirac operator does not enlarge the support. -/
theorem tsupport_ckPointRightDirac_subset (ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    tsupport (ckPointRightDirac ψ) ⊆ tsupport ψ := by
  refine closure_minimal (fun y hy => ?_) (isClosed_tsupport _)
  by_contra hyt
  apply hy
  have hs : tsupport (fun z => 𝔈 n (ψ z)) = tsupport ψ := by
    simp only [tsupport]
    congr 1
    exact Function.support_comp_eq (𝔈 n) (fun {_} => map_eq_zero_iff _ (𝔈 n).injective) ψ
  have h0 : fderiv ℝ (fun z => 𝔈 n (ψ z)) y = 0 :=
    Function.notMem_support.1 fun h => hyt (hs ▸ support_fderiv_subset ℝ h)
  simp [ckPointRightDirac, ckPartial, h0]

theorem tsupport_ckPointRightDirac_iterate_subset (j : ℕ)
    (ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    tsupport (ckPointRightDirac^[j] ψ) ⊆ tsupport ψ := by
  induction j with
  | zero => exact subset_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (tsupport_ckPointRightDirac_subset _).trans ih

/-- **A weak solution of class `C^{k+1}` is a strong solution**: `D^{k+1}u = f` in `Ω`, by Green's
identity on balls in `Ω` and the fundamental lemma of the calculus of variations. -/
theorem eqOn_ckPointDirac_iterate_of_isCKWeakSolution (k : ℕ) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (u y)) Ω)
    (hf : ContinuousOn (fun y => 𝔈 n (f y)) Ω) (hw : IsCKWeakSolution k Ω u f) :
    EqOn (ckPointDirac^[k + 1] u) f Ω := by
  intro x₀ hx₀
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
  set B := euclideanBall x₀ (R / 2)
  have hBΩ : euclideanClosedBall x₀ (R / 2) ⊆ Ω := fun y hy => hball (by
    have hy' : euclideanNorm (y - x₀) ≤ R / 2 := hy
    rw [mem_ball, dist_eq_norm]
    exact (norm_le_euclideanNorm _).trans_lt (by linarith))
  have hBo : IsOpen B := isOpen_euclideanBall x₀ (R / 2)
  have hBsub : B ⊆ Ω := (euclideanBall_subset_euclideanClosedBall _ _).trans hBΩ
  have hDu : ContinuousOn (fun y => 𝔈 n (ckPointDirac^[k + 1] u y)) Ω :=
    (contDiffOn_ckPointDirac_iterate (m := 0) (k + 1) hΩ (by simpa using hu)).continuousOn
  set h : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n :=
    fun y => 𝔈 n (ckPointDirac^[k + 1] u y) - 𝔈 n (f y) with hhdef
  have hhc : ContinuousOn h Ω := hDu.sub hf
  have hint : ∀ φ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ B → ∫ x, φ x • h x = 0 := by
    intro φ hφ hφc hφB
    set ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n := fun y => algebraMap ℝ _ (φ y)
      with hψdef
    have hψm : ∀ y w, 𝔈 n (ψ y * w) = φ y • 𝔈 n w := fun y w => by
      simp [ψ, Algebra.algebraMap_eq_smul_one]
    have hψs : ContDiff ℝ (k + 1 : ℕ) (fun y => 𝔈 n (ψ y)) := by
      have : (fun y => 𝔈 n (ψ y)) = fun y => φ y • 𝔈 n 1 := funext fun y => by
        simp [ψ, Algebra.algebraMap_eq_smul_one]
      rw [this]
      exact (hφ.of_le (by exact_mod_cast le_top)).smul contDiff_const
    have hψc : HasCompactSupport ψ := hφc.comp_left (map_zero _)
    have hψB : tsupport ψ ⊆ B := (tsupport_comp_subset (map_zero (algebraMap ℝ _)) φ).trans hφB
    have hweak := hw ψ hψs hψc (hψB.trans hBsub)
    have hgreen := sum_ckBallFlux_eq_integral k (c := x₀) (R := R / 2) (by positivity) hΩ hBΩ
      hψs.contDiffOn hu
    have hflux0 : ∀ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j • ckBallFlux x₀ (R / 2) (ckPointRightDirac^[k - j] ψ) (ckPointDirac^[j] u) = 0 :=
      fun j _ => by
        have hz : ∀ v : unitSphere (n + 1),
            (ckPointRightDirac^[k - j] ψ) (x₀ + (R / 2) • euclideanSpaceEquiv (n + 1) v) = 0 :=
          fun v => by
            refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
            have hB' := hψB (tsupport_ckPointRightDirac_iterate_subset (k - j) ψ hmem)
            have h1 := euclideanNorm_sphere_point (n := n) (c := x₀) (R := R / 2) (by positivity) v
            have hB'' : euclideanNorm (x₀ + (R / 2) • euclideanSpaceEquiv (n + 1) v - x₀) < R / 2 :=
              hB'
            rw [h1] at hB''
            exact lt_irrefl _ hB''
        simp [ckBallFlux, hz]
    rw [Finset.sum_eq_zero hflux0] at hgreen
    have e1 : ∫ y in B, 𝔈 n (ckPointRightDirac^[k + 1] ψ y * u y) =
        ∫ y, 𝔈 n (ckPointRightDirac^[k + 1] ψ y * u y) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport
          (fun hm => hy (hψB (tsupport_ckPointRightDirac_iterate_subset (k + 1) ψ hm))),
          zero_mul, map_zero]
    have e2 : ∫ y in B, 𝔈 n (ψ y * ckPointDirac^[k + 1] u y) =
        ∫ y, 𝔈 n (ψ y * ckPointDirac^[k + 1] u y) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport (fun hm => hy (hψB hm)), zero_mul, map_zero]
    rw [e1, e2, hweak, pow_succ, mul_neg_one, neg_smul] at hgreen
    have hX : (-1 : ℝ) ^ k • ∫ y, 𝔈 n (ψ y * ckPointDirac^[k + 1] u y) =
        (-1 : ℝ) ^ k • ∫ y, 𝔈 n (ψ y * f y) := by
      have := hgreen.symm
      rw [neg_add_eq_sub] at this
      exact sub_eq_zero.1 this
    have hX' := smul_right_injective _ (pow_ne_zero k (neg_ne_zero.2 one_ne_zero)) hX
    have hK : IsCompact (tsupport φ) := hφc
    have hint1 : Integrable (fun y => φ y • 𝔈 n (ckPointDirac^[k + 1] u y)) :=
      IntegrableOn.integrable_of_forall_notMem_eq_zero
        ((hφ.continuous.continuousOn.smul (hDu.mono (hφB.trans hBsub))).integrableOn_compact hK)
        fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    have hint2 : Integrable (fun y => φ y • 𝔈 n (f y)) :=
      IntegrableOn.integrable_of_forall_notMem_eq_zero
        ((hφ.continuous.continuousOn.smul (hf.mono (hφB.trans hBsub))).integrableOn_compact hK)
        fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    simp only [hhdef, smul_sub]
    rw [integral_sub hint1 hint2]
    simp only [← hψm]
    rw [hX', sub_self]
  have hae := hBo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hhc.mono hBsub).locallyIntegrableOn hBo.measurableSet) hint
  have hEq : EqOn h 0 B := Measure.eqOn_open_of_ae_eq (μ := volume)
    ((ae_restrict_iff' hBo.measurableSet).2 hae) hBo (hhc.mono hBsub) continuousOn_const
  have hx₀B : x₀ ∈ B := by
    show euclideanNorm (x₀ - x₀) < R / 2
    simp [euclideanNorm, euclideanNormSq]
    positivity
  exact (𝔈 n).injective (sub_eq_zero.1 (hEq hx₀B))

/-- **[BP82, 5.2]**: for `f` of class `C^r`, `r ≥ 1`, on a bounded open `Ω`, integrable there,
`n ≥ 1`, the Newtonian potential `Φ = g_{k+1} ∗ f̃` of the extension of `f` by `0` is of class
`C^{r+k}` in `Ω`, and `D^{k+1}Φ = f` there. -/
theorem contDiffOn_and_ckPointDirac_iterate_ckNewtonianPotential_indicator (hn : 1 ≤ n) (k r : ℕ)
    (hr : 1 ≤ r) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ r (fun x => 𝔈 n (f x)) Ω) (hfi : IntegrableOn (fun x => 𝔈 n (f x)) Ω) :
    ContDiffOn ℝ (r + k : ℕ) (fun x => 𝔈 n (ckNewtonianPotential k (Ω.indicator f) x)) Ω ∧
      EqOn (ckPointDirac^[k + 1] (ckNewtonianPotential k (Ω.indicator f))) f Ω := by
  have hsmooth : ContDiffOn ℝ (r + k : ℕ)
      (fun x => 𝔈 n (ckNewtonianPotential k (Ω.indicator f) x)) Ω := by
    refine contDiffOn_of_locally_contDiffOn fun x₀ hx₀ => ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
    let χ : ContDiffBump x₀ := ⟨ε / 3, ε / 2, by positivity, by linarith⟩
    have hχΩ : tsupport χ ⊆ Ω := by
      rw [χ.tsupport_eq]
      exact (closedBall_subset_ball (by show ε / 2 < ε; linarith)).trans hball
    set g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n := fun y => (χ y : ℝ) • f y
      with hgdef
    set h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n := fun y => Ω.indicator f y - g y
      with hhdef
    have hg : ContDiff ℝ r (fun y => 𝔈 n (g y)) := by
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hy : y ∈ Ω
      · simp only [g, map_smul]
        exact χ.contDiff.contDiffAt.smul (hf.contDiffAt (hΩ.mem_nhds hy))
      · have hy' : y ∉ tsupport χ := fun h => hy (hχΩ h)
        have : (fun y => 𝔈 n (g y)) =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hy'] with z hz
          simp [g, image_eq_zero_of_notMem_tsupport hz]
        exact contDiffAt_const.congr_of_eventuallyEq this
    have hgc : HasCompactSupport g := χ.hasCompactSupport.smul_right
    have hgi : Integrable (fun y => 𝔈 n (g y)) :=
      hg.continuous.integrable_of_hasCompactSupport (hgc.comp_left (map_zero _))
    have hfi' : Integrable (fun y => 𝔈 n (Ω.indicator f y)) := by
      refine ((integrable_indicator_iff hΩ.measurableSet).2 hfi).congr (.of_forall fun y => ?_)
      by_cases hy : y ∈ Ω <;> simp [hy]
    have hhi : Integrable (fun y => 𝔈 n (h y)) :=
      (hfi'.sub hgi).congr (.of_forall fun y => by simp [h])
    have hhc : HasCompactSupport h :=
      HasCompactSupport.intro' hb.isCompact_closure isClosed_closure fun y hy => by
        have hyΩ : y ∉ Ω := fun h => hy (subset_closure h)
        have hyχ : y ∉ tsupport χ := fun h => hyΩ (hχΩ h)
        simp [h, g, hyΩ, image_eq_zero_of_notMem_tsupport hyχ]
    have hzero : ∀ z ∈ ball x₀ (ε / 3), h z = 0 := fun z hz => by
      have hzΩ : z ∈ Ω := hball (ball_subset_ball (by linarith) hz)
      simp [h, g, χ.one_of_mem_closedBall (ball_subset_closedBall hz), indicator_of_mem hzΩ]
    have hhU : ball x₀ (ε / 3) ⊆ (tsupport h)ᶜ := fun y hy hyt => by
      obtain ⟨z, hzb, hzs⟩ := mem_closure_iff.1 hyt (ball x₀ (ε / 3)) isOpen_ball hy
      exact hzs (hzero z hzb)
    refine ⟨ball x₀ (ε / 3), isOpen_ball, mem_ball_self (by positivity), ?_⟩
    have hdecomp : ∀ y ∈ Ω ∩ ball x₀ (ε / 3),
        𝔈 n (ckNewtonianPotential k (Ω.indicator f) y) =
          𝔈 n (ckNewtonianPotential k g y) + 𝔈 n (ckNewtonianPotential k h y) := fun y hy => by
      have e : Ω.indicator f = fun z => g z + h z := funext fun z => by simp [h]
      rw [e]
      exact coords_ckNewtonianPotential_add k
        (integrable_ckNewtonianPotential_integrand_of_continuous k hg.continuous hgc y)
        (integrable_ckKernelPotential_integrand (contDiffOn_ckPolyFundamentalSolution k).continuousOn
          hhi hhc (hhU hy.2))
    have hΦg : ContDiffOn ℝ (r + k : ℕ) (fun x => 𝔈 n (ckNewtonianPotential k g x))
        (Ω ∩ ball x₀ (ε / 3)) := by
      rw [Nat.add_comm r k]
      exact (contDiff_ckNewtonianPotential_of_contDiff hn k r hg hgc).contDiffOn
    have hΦh : ContDiffOn ℝ (r + k : ℕ) (fun x => 𝔈 n (ckNewtonianPotential k h x))
        (Ω ∩ ball x₀ (ε / 3)) :=
      ((contDiffOn_ckNewtonianPotential k hhi hhc).mono
        fun y hy => hhU (Set.mem_of_mem_inter_right hy)).of_le
        (by exact_mod_cast le_top)
    exact (hΦg.add hΦh).congr hdecomp
  refine ⟨hsmooth, eqOn_ckPointDirac_iterate_of_isCKWeakSolution k hΩ
    (hsmooth.of_le (by norm_cast; omega)) hf.continuousOn
    (isCKWeakSolution_ckNewtonianPotential_indicator k hb hΩ.measurableSet hfi)⟩

end CliffordAnalysis

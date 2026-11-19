/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicNewtonianPotential
public import ClassicalAnalysis.Calculus.ParametricSmoothWeighted

/-!
# The Newtonian potential off the support of its density

[BP82, Property 1]: for `ρ` integrable and vanishing off a compact set, the Newtonian potential
`Φ(x) = ∫ g_{k+1}(x − y) ρ(y) dy` is `C^∞` off `supp ρ` and `D^{k+1}Φ = 0` there
(`contDiffOn_ckNewtonianPotential`, `ckPointDirac_iterate_ckNewtonianPotential_eq_zero`).

## The argument

For a kernel `G` with coordinates smooth off `0`, the potential `Φ_G(x) = ∫ G(x − y) ρ(y) dy`
(`ckKernelPotential`) is smooth off `supp ρ` and differentiated under the integral
(`ClassicalAnalysis/Calculus/ParametricSmoothWeighted.lean`), so `∂ⱼΦ_G = Φ_{∂ⱼG}` and, the integrand being
left-linear in `G`, `D Φ_G = Φ_{DG}` (`ckPointDirac_ckKernelPotential`); by induction
`D^{k+1}Φ = Φ_{D^{k+1}g_{k+1}}`, and `D^{k+1}g_{k+1} = 0` off `0` [DB79, §3 (ii)].
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology ClassicalAnalysis
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- **The potential of a density for a kernel** `G`: `Φ_G(x) = ∫ G(x − y) ρ(y) dy`. -/
def ckKernelPotential (G ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  (𝔈 n).symm (∫ y, 𝔈 n (G (x - y) * ρ y))

/-- The Newtonian potential is the potential for `g_{k+1}`. -/
theorem ckNewtonianPotential_eq_ckKernelPotential (k : ℕ)
    (ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    ckNewtonianPotential k ρ = ckKernelPotential (ckPolyFundamentalSolution n k) ρ :=
  rfl

section Kernel

variable {G ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}

/-- The integrand as a bilinear map applied to the kernel and the density. -/
theorem coords_ckKernelPotential_integrand (G ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (x y : EuclideanPoint (n + 1)) :
    𝔈 n (G (x - y) * ρ y) =
      cliffordMulCoord n ((fun q : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
        𝔈 n (G (q.1 - q.2))) (x, y)) (𝔈 n (ρ y)) :=
  (cliffordMulCoord_apply _ _).symm

/-- The kernel `(x, y) ↦ G(x − y)` is smooth off the diagonal. -/
theorem contDiffOn_kernel_sub (hG : ContDiffOn ℝ ∞ (fun z => 𝔈 n (G z)) {z | z ≠ 0}) :
    ContDiffOn ℝ ∞ (fun q : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) => 𝔈 n (G (q.1 - q.2)))
      {q | q.1 - q.2 ≠ 0} :=
  hG.comp (by fun_prop) fun _ hq => hq

theorem coords_eq_zero_of_notMem_tsupport (y : EuclideanPoint (n + 1)) (hy : y ∉ tsupport ρ) :
    𝔈 n (ρ y) = 0 := by
  rw [image_eq_zero_of_notMem_tsupport hy, map_zero]

theorem sub_ne_zero_of_notMem_tsupport {x y : EuclideanPoint (n + 1)} (hx : x ∈ (tsupport ρ)ᶜ)
    (hy : y ∈ tsupport ρ) : (x, y) ∈ {q : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
      q.1 - q.2 ≠ 0} := by
  show x - y ≠ 0
  rw [sub_ne_zero]
  rintro rfl
  exact hx hy

/-- The coordinates of `Φ_G` as an integral of a bilinear map. -/
theorem coords_ckKernelPotential_eq (G ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    (fun x => 𝔈 n (ckKernelPotential G ρ x)) = fun x => ∫ y, cliffordMulCoord n
      ((fun q : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) => 𝔈 n (G (q.1 - q.2))) (x, y))
      (𝔈 n (ρ y)) := by
  funext x
  simp only [ckKernelPotential, LinearEquiv.apply_symm_apply, coords_ckKernelPotential_integrand]

/-- **`Φ_G` is smooth off `supp ρ`.** -/
theorem contDiffOn_ckKernelPotential (hG : ContDiffOn ℝ ∞ (fun z => 𝔈 n (G z)) {z | z ≠ 0})
    (hρ : Integrable (fun y => 𝔈 n (ρ y))) (hρc : HasCompactSupport ρ) :
    ContDiffOn ℝ ∞ (fun x => 𝔈 n (ckKernelPotential G ρ x)) (tsupport ρ)ᶜ := by
  rw [coords_ckKernelPotential_eq]
  exact contDiffOn_integral_clm_apply (isOpen_ne_fun (by fun_prop) continuous_const)
    (contDiffOn_kernel_sub hG) hρc hρ (fun y hy => coords_eq_zero_of_notMem_tsupport y hy) (cliffordMulCoord n)
    (isClosed_tsupport ρ).isOpen_compl fun x hx y hy => sub_ne_zero_of_notMem_tsupport hx hy

/-- The integrand of `Φ_G` is integrable at `x` off `supp ρ`, `G` continuous off `0`. -/
theorem integrable_ckKernelPotential_integrand
    (hG : ContinuousOn (fun z => 𝔈 n (G z)) {z | z ≠ 0})
    (hρ : Integrable (fun y => 𝔈 n (ρ y))) (hρc : HasCompactSupport ρ) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ (tsupport ρ)ᶜ) : Integrable (fun y => 𝔈 n (G (x - y) * ρ y)) := by
  simp only [coords_ckKernelPotential_integrand]
  have hK : ContinuousOn (fun q : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
      𝔈 n (G (q.1 - q.2))) {q | q.1 - q.2 ≠ 0} := hG.comp (by fun_prop) fun _ hq => hq
  obtain ⟨C, hC⟩ := exists_bound_closedBall_prod hK hρc (x₀ := x) (ε := 0) fun x' hx' y hy => by
    rw [Metric.closedBall_zero, mem_singleton_iff] at hx'
    exact hx' ▸ sub_ne_zero_of_notMem_tsupport hx hy
  refine Integrable.mono' ((hρ.norm.const_mul C).const_mul ‖cliffordMulCoord n‖)
    (aestronglyMeasurable_comp_weight hK hρc hρ.1 (fun y hy => coords_eq_zero_of_notMem_tsupport y hy)
      (g := fun a v => cliffordMulCoord n a v) (cliffordMulCoord n).continuous₂
      (fun a => map_zero _) fun y hy => sub_ne_zero_of_notMem_tsupport hx hy) (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ tsupport ρ
  · calc ‖cliffordMulCoord n (𝔈 n (G (x - y))) (𝔈 n (ρ y))‖
        ≤ ‖cliffordMulCoord n (𝔈 n (G (x - y)))‖ * ‖𝔈 n (ρ y)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖cliffordMulCoord n‖ * ‖𝔈 n (G (x - y))‖) * ‖𝔈 n (ρ y)‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖cliffordMulCoord n‖ * C) * ‖𝔈 n (ρ y)‖ := by
          gcongr; exact hC x (Metric.mem_closedBall_self le_rfl) y hy
      _ = ‖cliffordMulCoord n‖ * (C * ‖𝔈 n (ρ y)‖) := by ring
  · simp only [coords_eq_zero_of_notMem_tsupport y hy, map_zero, norm_zero, mul_zero]
    exact le_rfl

/-- **`∂ⱼΦ_G = Φ_{∂ⱼG}`** off `supp ρ`. -/
theorem ckPartial_ckKernelPotential (hG : ContDiffOn ℝ ∞ (fun z => 𝔈 n (G z)) {z | z ≠ 0})
    (hρ : Integrable (fun y => 𝔈 n (ρ y))) (hρc : HasCompactSupport ρ) (j : Fin (n + 1))
    {x : EuclideanPoint (n + 1)} (hx : x ∈ (tsupport ρ)ᶜ) :
    ckPartial j (ckKernelPotential G ρ) x = ckKernelPotential (ckPartial j G) ρ x := by
  rw [ckPartial, coords_ckKernelPotential_eq, fderiv_integral_clm_apply_apply
    (isOpen_ne_fun (by fun_prop) continuous_const) (contDiffOn_kernel_sub hG) hρc hρ
    (fun y hy => coords_eq_zero_of_notMem_tsupport y hy) (cliffordMulCoord n) (isClosed_tsupport ρ).isOpen_compl
    (fun x hx y hy => sub_ne_zero_of_notMem_tsupport hx hy) hx, ckKernelPotential]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  beta_reduce
  by_cases hy : y ∈ tsupport ρ
  · have hxy : x - y ≠ 0 := sub_ne_zero_of_notMem_tsupport hx hy
    have hd : DifferentiableAt ℝ (fun z => 𝔈 n (G z)) (x - y) :=
      (hG.contDiffAt (isOpen_ne.mem_nhds hxy)).differentiableAt (by simp)
    have hsub : HasFDerivAt (fun q : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) => q.1 - q.2)
        (ContinuousLinearMap.fst ℝ _ _ - ContinuousLinearMap.snd ℝ _ _) (x, y) :=
      (hasFDerivAt_fst).sub hasFDerivAt_snd
    have h := (hd.hasFDerivAt.comp (x, y) hsub).fderiv
    simp only [Function.comp_def] at h
    rw [h, ← cliffordMulCoord_apply, coords_ckPartial]
    simp
  · rw [coords_eq_zero_of_notMem_tsupport y hy, map_zero, image_eq_zero_of_notMem_tsupport hy, mul_zero,
      map_zero]

/-- `Φ_G` is additive in the kernel, at `x` off `supp ρ`. -/
theorem ckKernelPotential_add {G₁ G₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hG₁ : ContinuousOn (fun z => 𝔈 n (G₁ z)) {z | z ≠ 0})
    (hG₂ : ContinuousOn (fun z => 𝔈 n (G₂ z)) {z | z ≠ 0})
    (hρ : Integrable (fun y => 𝔈 n (ρ y))) (hρc : HasCompactSupport ρ) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ (tsupport ρ)ᶜ) :
    ckKernelPotential (fun z => G₁ z + G₂ z) ρ x =
      ckKernelPotential G₁ ρ x + ckKernelPotential G₂ ρ x := by
  simp only [ckKernelPotential, add_mul, map_add]
  rw [integral_add (integrable_ckKernelPotential_integrand hG₁ hρ hρc hx)
    (integrable_ckKernelPotential_integrand hG₂ hρ hρc hx), map_add]

/-- `Φ_G` is left-linear in the kernel, at `x` off `supp ρ`. -/
theorem ckKernelPotential_const_mul (a : EuclideanCliffordAlgebra n)
    (hG : ContinuousOn (fun z => 𝔈 n (G z)) {z | z ≠ 0})
    (hρ : Integrable (fun y => 𝔈 n (ρ y))) (hρc : HasCompactSupport ρ) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ (tsupport ρ)ᶜ) :
    ckKernelPotential (fun z => a * G z) ρ x = a * ckKernelPotential G ρ x := by
  apply (𝔈 n).injective
  simp only [ckKernelPotential, LinearEquiv.apply_symm_apply, mul_assoc]
  rw [← cliffordMulCoord_apply, LinearEquiv.apply_symm_apply,
    ← (cliffordMulCoord n (𝔈 n a)).integral_comp_comm
      (integrable_ckKernelPotential_integrand hG hρ hρc hx)]
  simp only [cliffordMulCoord_apply]

/-- **`D Φ_G = Φ_{DG}`** off `supp ρ`. -/
theorem ckPointDirac_ckKernelPotential (hG : ContDiffOn ℝ ∞ (fun z => 𝔈 n (G z)) {z | z ≠ 0})
    (hρ : Integrable (fun y => 𝔈 n (ρ y))) (hρc : HasCompactSupport ρ) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ (tsupport ρ)ᶜ) :
    ckPointDirac (ckKernelPotential G ρ) x = ckKernelPotential (ckPointDirac G) ρ x := by
  have hc : ∀ j : Fin (n + 1), ContinuousOn (fun z => 𝔈 n (ckPartial j G z)) {z | z ≠ 0} :=
    fun j => by
      simp only [coords_ckPartial]
      exact (hG.continuousOn_fderiv_of_isOpen isOpen_ne (by simp)).clm_apply continuousOn_const
  have hcm : ∀ (a : EuclideanCliffordAlgebra n) (j : Fin (n + 1)),
      ContinuousOn (fun z => 𝔈 n (a * ckPartial j G z)) {z | z ≠ 0} := fun a j => by
    simp only [← cliffordMulCoord_apply]
    exact ((cliffordMulCoord n) (𝔈 n a)).continuous.comp_continuousOn (hc j)
  have hsum : ∀ s : Finset (Fin n), ckKernelPotential
      (fun z => ∑ i ∈ s, ιₙ (standardBasisVector i) * ckPartial i.succ G z) ρ x =
      ∑ i ∈ s, ιₙ (standardBasisVector i) * ckKernelPotential (ckPartial i.succ G) ρ x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        apply (𝔈 n).injective
        simp [ckKernelPotential]
    | insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        have hcs : ContinuousOn (fun z => 𝔈 n (∑ i ∈ s, ιₙ (standardBasisVector i) *
            ckPartial i.succ G z)) {z | z ≠ 0} := by
          simp only [map_sum]
          exact continuousOn_finsetSum _ fun i _ => hcm _ i.succ
        rw [ckKernelPotential_add (hcm _ i.succ) hcs hρ hρc hx, ih,
          ckKernelPotential_const_mul _ (hc i.succ) hρ hρc hx]
  have hcs : ContinuousOn (fun z => 𝔈 n (∑ i : Fin n, ιₙ (standardBasisVector i) *
      ckPartial i.succ G z)) {z | z ≠ 0} := by
    simp only [map_sum]
    exact continuousOn_finsetSum _ fun i _ => hcm _ i.succ
  have hD : ckPointDirac G = fun z => ckPartial 0 G z + (fun z => ∑ i : Fin n,
      ιₙ (standardBasisVector i) * ckPartial i.succ G z) z := rfl
  rw [hD, ckKernelPotential_add (hc 0) hcs hρ hρc hx, hsum]
  simp only [ckPointDirac]
  rw [ckPartial_ckKernelPotential hG hρ hρc 0 hx]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [ckPartial_ckKernelPotential hG hρ hρc i.succ hx]

/-- `Dʲ G` is smooth off `0` when `G` is. -/
theorem contDiffOn_ckPointDirac_iterate_infty (hG : ContDiffOn ℝ ∞ (fun z => 𝔈 n (G z)) {z | z ≠ 0})
    (j : ℕ) : ContDiffOn ℝ ∞ (fun z => 𝔈 n (ckPointDirac^[j] G z)) {z | z ≠ 0} := by
  rw [contDiffOn_infty]
  intro N
  exact contDiffOn_ckPointDirac_iterate j isOpen_ne (hG.of_le (by exact_mod_cast le_top))

/-- **`Dʲ Φ_G = Φ_{DʲG}`** off `supp ρ`. -/
theorem ckPointDirac_iterate_ckKernelPotential
    (hG : ContDiffOn ℝ ∞ (fun z => 𝔈 n (G z)) {z | z ≠ 0})
    (hρ : Integrable (fun y => 𝔈 n (ρ y))) (hρc : HasCompactSupport ρ) (j : ℕ) :
    ∀ x ∈ (tsupport ρ)ᶜ,
      (ckPointDirac^[j] (ckKernelPotential G ρ)) x = ckKernelPotential (ckPointDirac^[j] G) ρ x := by
  induction j with
  | zero => intro x _; rfl
  | succ j ih =>
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ckPointDirac_eq_of_eventuallyEq (g := ckKernelPotential (ckPointDirac^[j] G) ρ)
        (eventually_of_mem ((isClosed_tsupport ρ).isOpen_compl.mem_nhds hx) ih),
      ckPointDirac_ckKernelPotential (contDiffOn_ckPointDirac_iterate_infty hG j) hρ hρc hx]

end Kernel

/-- **The Newtonian potential is smooth off the support of its density** [BP82, Property 1]. -/
theorem contDiffOn_ckNewtonianPotential (k : ℕ)
    {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : Integrable (fun y => 𝔈 n (ρ y))) (hρc : HasCompactSupport ρ) :
    ContDiffOn ℝ ∞ (fun x => 𝔈 n (ckNewtonianPotential k ρ x)) (tsupport ρ)ᶜ :=
  contDiffOn_ckKernelPotential (contDiffOn_ckPolyFundamentalSolution k) hρ hρc

/-- **The Newtonian potential is left `(k+1)`-monogenic off the support of its density**
[BP82, Property 1]: `D^{k+1}Φ = 0` there. -/
theorem ckPointDirac_iterate_ckNewtonianPotential_eq_zero (k : ℕ)
    {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : Integrable (fun y => 𝔈 n (ρ y))) (hρc : HasCompactSupport ρ) :
    EqOn (ckPointDirac^[k + 1] (ckNewtonianPotential k ρ)) 0 (tsupport ρ)ᶜ := by
  intro x hx
  rw [ckNewtonianPotential_eq_ckKernelPotential, ckPointDirac_iterate_ckKernelPotential
    (contDiffOn_ckPolyFundamentalSolution k) hρ hρc (k + 1) x hx, Pi.zero_apply, ckKernelPotential]
  have h0 : (fun y => 𝔈 n ((ckPointDirac^[k + 1] (ckPolyFundamentalSolution n k)) (x - y) * ρ y)) =
      fun _ => 0 := by
    funext y
    by_cases hy : y ∈ tsupport ρ
    · rw [ckPointDirac_iterate_ckPolyFundamentalSolution_self k (sub_ne_zero_of_notMem_tsupport hx hy), zero_mul,
        map_zero]
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, map_zero]
  rw [h0, integral_zero, map_zero]

end CliffordAnalysis

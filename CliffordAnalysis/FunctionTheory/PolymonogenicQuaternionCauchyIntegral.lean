/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.PolymonogenicQuaternionSingularity

/-!
# Cauchy-type integrals of (k)-monogenic functions of a quaternion variable

[Bra76b, Theorems 2.1 (i) and 2.2 (i), pp. 140–141]: for data `G₀, …, G_{k−1}` continuous on the
sphere `|u − c| = R`, the Cauchy-type integral

`F(x) = ∑_{j<k} (−1)ʲ ∫_{|u−c|=R} g_{j+1}(u − x) dσ_u G_j(u)`

is smooth and left-`(k)`-monogenic off the sphere, inside it and outside it
(`quaternionDirac_iterate_sum_quaternionBallFlux_eq_zero`); with `G_j = Dʲg` this is the paper's
statement.

## The argument

`F(x) = ∫ Ψ(x, j(ω)) dσ(ω)` for a kernel `Ψ(x, (y, q)) = ∑_{j<k} (−1)ʲ g_{j+1}(y − x) q_j`, smooth
where `y ≠ x`, and `j(ω) = (c + Rω, (R³ ω G_j(c + Rω))_j)` continuous. Integrals of such kernels
are smooth (`contDiffOn_integral_quaternion`, from `ClassicalAnalysis/ParametricSmooth.lean` coordinatewise),
and `D` passes under them (`quaternionDirac_integral`), so `DᵏF(x) = ∫ Dᵏ_xΨ(x, j(ω)) dσ(ω)`
(`quaternionDirac_iterate_integral`). In `x`, `Dᵏ[g_{j+1}(y − x) q] = (−1)ᵏ (Dᵏg_{j+1})(y − x) q`
(`quaternionDirac_iterate_comp_sub_mul`), and `Dᵏ g_{j+1} = 0` off `0` for `j < k` [Bra76a, §3 (ii)].

The paper's own statements: `Literature/Brackx1976NonKMonogenicPoints.lean`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

local notation "ℍ" => Quaternion ℝ
local notation "𝔢" => euclideanSpaceEquiv 4

/-! ## `D` of sums and of reflected translates -/

/-- `D` of a finite sum, at a point where every summand is differentiable. -/
theorem quaternionDirac_finset_sum_apply {ι : Type*} {s : Finset ι}
    {F : ι → EuclideanPoint 4 → ℍ} {x : EuclideanPoint 4}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    quaternionDirac (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, quaternionDirac (F i) x := by
  have h : ∀ j, quaternionPartial j (fun y => ∑ i ∈ s, F i y) x =
      ∑ i ∈ s, quaternionPartial j (F i) x := fun j => by
    simp only [quaternionPartial]
    rw [fderiv_fun_sum hF, sum_apply]
  simp only [quaternionDirac, h, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- `Dʳ` of a finite sum of functions smooth on an open set, there. -/
theorem quaternionDirac_iterate_finset_sum {ι : Type*} {s : Finset ι}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) {F : ι → EuclideanPoint 4 → ℍ}
    (hF : ∀ i ∈ s, ContDiffOn ℝ ∞ (F i) U) (r : ℕ) :
    EqOn (quaternionDirac^[r] fun y => ∑ i ∈ s, F i y)
      (fun y => ∑ i ∈ s, (quaternionDirac^[r] (F i)) y) U := by
  induction r generalizing F with
  | zero => intro y _; rfl
  | succ r ih =>
    intro y hy
    have h1 : EqOn (quaternionDirac fun y => ∑ i ∈ s, F i y)
        (fun y => ∑ i ∈ s, quaternionDirac (F i) y) U := fun z hz =>
      quaternionDirac_finset_sum_apply fun i hi =>
        ((hF i hi).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hDF : ∀ i ∈ s, ContDiffOn ℝ ∞ (quaternionDirac (F i)) U := fun i hi =>
      contDiffOn_infty.2 fun m => contDiffOn_quaternionDirac_iterate (m := m) 1 hU
        ((hF i hi).of_le (by exact_mod_cast le_top))
    simp only [Function.iterate_succ_apply]
    rw [quaternionDirac_iterate_eqOn_of_eqOn hU h1 r hy]
    exact ih hDF hy

/-- **`D[h(y − x) q] = −(Dh)(y − x) q`** in `x`, where `h` is differentiable at `y − x`. -/
theorem quaternionDirac_comp_sub_mul {h : EuclideanPoint 4 → ℍ} {y x : EuclideanPoint 4}
    (hh : DifferentiableAt ℝ h (y - x)) (q : ℍ) :
    quaternionDirac (fun z => h (y - z) * q) x = -(quaternionDirac h (y - x) * q) := by
  have hd : HasFDerivAt (fun z => h (y - z) * q)
      ((ContinuousLinearMap.mul ℝ ℍ).flip q ∘L (fderiv ℝ h (y - x) ∘L
        (-ContinuousLinearMap.id ℝ (EuclideanPoint 4)))) x := by
    have h1 : HasFDerivAt (fun z : EuclideanPoint 4 => y - z)
        (-ContinuousLinearMap.id ℝ (EuclideanPoint 4)) x := (hasFDerivAt_id x).const_sub y
    exact ((ContinuousLinearMap.mul ℝ ℍ).flip q).hasFDerivAt.comp x (hh.hasFDerivAt.comp x h1)
  have hp : ∀ j, quaternionPartial j (fun z => h (y - z) * q) x =
      -(quaternionPartial j h (y - x) * q) := fun j => by
    simp only [quaternionPartial, hd.fderiv]
    simp
  simp only [quaternionDirac, hp]
  noncomm_ring

/-- **`Dʳ[h(y − x) q] = (−1)ʳ (Dʳh)(y − x) q`** in `x`, for `h` smooth on an open `S` and `x` with
`y − x ∈ S`. -/
theorem quaternionDirac_iterate_comp_sub_mul {S : Set (EuclideanPoint 4)} (hS : IsOpen S)
    {h : EuclideanPoint 4 → ℍ} (hh : ContDiffOn ℝ ∞ h S) (y : EuclideanPoint 4) (q : ℍ) (r : ℕ) :
    EqOn (quaternionDirac^[r] fun z => h (y - z) * q)
      (fun z => (-1 : ℝ) ^ r • ((quaternionDirac^[r] h) (y - z) * q)) {z | y - z ∈ S} := by
  have hV : IsOpen {z : EuclideanPoint 4 | y - z ∈ S} := hS.preimage (by fun_prop)
  induction r generalizing h q with
  | zero => intro z _; simp
  | succ r ih =>
    intro z hz
    have h1 : EqOn (quaternionDirac fun z => h (y - z) * q)
        (fun z => quaternionDirac h (y - z) * -q) {z | y - z ∈ S} := fun w hw => by
      rw [quaternionDirac_comp_sub_mul ((hh.contDiffAt (hS.mem_nhds hw)).differentiableAt (by simp)) q]
      simp only [mul_neg]
    have hDh : ContDiffOn ℝ ∞ (quaternionDirac h) S := contDiffOn_infty.2 fun m =>
      contDiffOn_quaternionDirac_iterate (m := m) 1 hS (hh.of_le (by exact_mod_cast le_top))
    simp only [Function.iterate_succ_apply]
    rw [quaternionDirac_iterate_eqOn_of_eqOn hV h1 r hz, ih hDh (-q) hz]
    simp only [mul_neg, pow_succ, smul_neg, mul_one, neg_smul]

/-! ## `D` in the first variable -/

section Fst

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- `∂ⱼ` of `y ↦ Ψ(y, p)` is `DΨ(y, p)(eⱼ, 0)`. -/
theorem quaternionPartial_fst {Ψ : EuclideanPoint 4 × P → ℍ} {q : EuclideanPoint 4 × P}
    (hΨ : DifferentiableAt ℝ Ψ q) (i : Fin 4) :
    quaternionPartial i (fun y => Ψ (y, q.2)) q.1 =
      fderiv ℝ Ψ q ((ContinuousLinearMap.inl ℝ (EuclideanPoint 4) P) (standardBasisVector i)) := by
  have h : HasFDerivAt (fun y => Ψ (y, q.2))
      ((fderiv ℝ Ψ q).comp (ContinuousLinearMap.inl ℝ (EuclideanPoint 4) P)) q.1 :=
    hΨ.hasFDerivAt.comp q.1 (hasFDerivAt_prodMk_left q.1 q.2)
  simp only [quaternionPartial, h.fderiv]
  rfl

/-- **`D` in the first variable**, `D₁Ψ(y, p) = D[Ψ(·, p)](y)`. -/
def quaternionDiracFst (Ψ : EuclideanPoint 4 × P → ℍ) (q : EuclideanPoint 4 × P) : ℍ :=
  quaternionDirac (fun y => Ψ (y, q.2)) q.1

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem quaternionDiracFst_iterate (Ψ : EuclideanPoint 4 × P → ℍ) (r : ℕ)
    (q : EuclideanPoint 4 × P) :
    (quaternionDiracFst^[r] Ψ) q = (quaternionDirac^[r] fun y => Ψ (y, q.2)) q.1 := by
  induction r generalizing Ψ with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]
    rfl

/-- `D₁` preserves smoothness on an open set. -/
theorem contDiffOn_quaternionDiracFst {Ψ : EuclideanPoint 4 × P → ℍ}
    {W : Set (EuclideanPoint 4 × P)} (hW : IsOpen W) (hΨ : ContDiffOn ℝ ∞ Ψ W) :
    ContDiffOn ℝ ∞ (quaternionDiracFst Ψ) W := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ Ψ) W := hΨ.fderiv_of_isOpen hW (by simp)
  have he : ∀ i : Fin 4, ContDiffOn ℝ ∞ (fun q => fderiv ℝ Ψ q
      ((ContinuousLinearMap.inl ℝ (EuclideanPoint 4) P) (standardBasisVector i))) W :=
    fun i => hd.clm_apply contDiffOn_const
  set E : Fin 4 → EuclideanPoint 4 × P → ℍ := fun i q => fderiv ℝ Ψ q
    ((ContinuousLinearMap.inl ℝ (EuclideanPoint 4) P) (standardBasisVector i))
  have h : ContDiffOn ℝ ∞ (fun q => E 0 q + (⟨0, 1, 0, 0⟩ : ℍ) * E 1 q +
      (⟨0, 0, 1, 0⟩ : ℍ) * E 2 q + (⟨0, 0, 0, 1⟩ : ℍ) * E 3 q) W :=
    (((he 0).add (contDiffOn_const.mul (he 1))).add (contDiffOn_const.mul (he 2))).add
      (contDiffOn_const.mul (he 3))
  refine h.congr fun q hq => ?_
  have hdq : DifferentiableAt ℝ Ψ q := (hΨ.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)
  simp only [quaternionDiracFst, quaternionDirac, quaternionPartial_fst hdq]
  rfl

end Fst

/-! ## Integrals of kernels -/

section Integral

variable {α P : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
  [OpensMeasurableSpace α] [SecondCountableTopology α] {μ : Measure α} [IsFiniteMeasure μ]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The four real coordinates of `ℍ`. -/
def quaternionTuple : ℍ ≃L[ℝ] (Fin 4 → ℝ) :=
  (QuaternionAlgebra.linearEquivTuple (R := ℝ) (-1) 0 (-1)).toContinuousLinearEquiv

/-- **Smoothness under the integral**, `ℍ`-valued: for `Ψ` smooth on an open `W ⊆ ℝ⁴ × P`
containing `(x, j a)` for `x ∈ U` open and every `a`, `x ↦ ∫ Ψ(x, j a) dμ(a)` is smooth on `U`. -/
theorem contDiffOn_integral_quaternion {Ψ : EuclideanPoint 4 × P → ℍ}
    {W : Set (EuclideanPoint 4 × P)} (hW : IsOpen W) (hΨ : ContDiffOn ℝ ∞ Ψ W) {j : α → P}
    (hj : Continuous j) {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    (hUW : ∀ x ∈ U, ∀ a, (x, j a) ∈ W) :
    ContDiffOn ℝ ∞ (fun x => ∫ a, Ψ (x, j a) ∂μ) U := by
  have hint : ∀ x ∈ U, Integrable (fun a => Ψ (x, j a)) μ := fun x hx =>
    (hΨ.continuousOn.comp_continuous (continuous_const.prodMk hj) fun a => hUW x hx a
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcomp : ∀ i : Fin 4, ContDiffOn ℝ ∞ (fun x => ∫ a, 1 *
      ((ContinuousLinearMap.proj i).comp (quaternionTuple : ℍ →L[ℝ] Fin 4 → ℝ)) (Ψ (x, j a)) ∂μ) U :=
    fun i => contDiffOn_integral_of_contDiffOn hW
      ((((ContinuousLinearMap.proj i).comp (quaternionTuple : ℍ →L[ℝ] Fin 4 → ℝ))).contDiff.comp_contDiffOn
        hΨ) hj continuous_const hU hUW
  have hpi : ContDiffOn ℝ ∞ (fun x => quaternionTuple (∫ a, Ψ (x, j a) ∂μ)) U := by
    refine contDiffOn_pi.2 fun i => (hcomp i).congr fun x hx => ?_
    simp only [one_mul]
    exact (((ContinuousLinearMap.proj i).comp
      (quaternionTuple : ℍ →L[ℝ] Fin 4 → ℝ)).integral_comp_comm (hint x hx)).symm
  refine ((quaternionTuple.symm : (Fin 4 → ℝ) →L[ℝ] ℍ).contDiff.comp_contDiffOn hpi).congr
    fun x _ => ?_
  simp

/-- **`D` passes under the integral**: `D ∫ Ψ(·, j a) dμ = ∫ D₁Ψ(·, j a) dμ` on `U`. -/
theorem quaternionDirac_integral {Ψ : EuclideanPoint 4 × P → ℍ}
    {W : Set (EuclideanPoint 4 × P)} (hW : IsOpen W) (hΨ : ContDiffOn ℝ ∞ Ψ W) {j : α → P}
    (hj : Continuous j) {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    (hUW : ∀ x ∈ U, ∀ a, (x, j a) ∈ W) {x : EuclideanPoint 4} (hx : x ∈ U) :
    quaternionDirac (fun y => ∫ a, Ψ (y, j a) ∂μ) x = ∫ a, quaternionDiracFst Ψ (x, j a) ∂μ := by
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ Ψ) W := hΨ.fderiv_of_isOpen hW (by simp)
  have hdq : ∀ y ∈ U, ∀ a, DifferentiableAt ℝ Ψ (y, j a) := fun y hy a =>
    (hΨ.contDiffAt (hW.mem_nhds (hUW y hy a))).differentiableAt (by simp)
  have hc1 : ContinuousOn (fun p : EuclideanPoint 4 × α => fderiv ℝ Ψ (p.1, j p.2)) (U ×ˢ univ) :=
    hdf.continuousOn.comp (continuous_fst.prodMk (hj.comp continuous_snd)).continuousOn
      fun p hp => hUW p.1 hp.1 p.2
  have hc2 : ∀ v, Continuous fun a => fderiv ℝ Ψ (x, j a) v := fun v =>
    continuousOn_univ.1 ((hdf.continuousOn.comp (continuous_const.prodMk hj).continuousOn
      fun a _ => hUW x hx a).clm_apply continuousOn_const)
  have hc3 : Continuous fun a => (fderiv ℝ Ψ (x, j a)).comp
      (ContinuousLinearMap.inl ℝ (EuclideanPoint 4) P) :=
    continuousOn_univ.1 ((hdf.continuousOn.comp (continuous_const.prodMk hj).continuousOn
      fun a _ => hUW x hx a).clm_comp continuousOn_const)
  have hFD := hasFDerivAt_integral_of_continuousOn (μ := μ) (F := fun y a => Ψ (y, j a))
    (F' := fun y a => (fderiv ℝ Ψ (y, j a)).comp (ContinuousLinearMap.inl ℝ (EuclideanPoint 4) P))
    hU (fun y hy => hΨ.continuousOn.comp_continuous (continuous_const.prodMk hj) fun a => hUW y hy a)
    (hc1.clm_comp continuousOn_const)
    (fun y hy a => (hdq y hy a).hasFDerivAt.comp y (hasFDerivAt_prodMk_left y (j a))) hx
  have hcont : ∀ i : Fin 4, Integrable (fun a => fderiv ℝ Ψ (x, j a)
      ((ContinuousLinearMap.inl ℝ (EuclideanPoint 4) P) (standardBasisVector i))) μ := fun i =>
    (hc2 _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp : ∀ i : Fin 4, quaternionPartial i (fun y => ∫ a, Ψ (y, j a) ∂μ) x =
      ∫ a, fderiv ℝ Ψ (x, j a) ((ContinuousLinearMap.inl ℝ (EuclideanPoint 4) P)
        (standardBasisVector i)) ∂μ := fun i => by
    simp only [quaternionPartial, hFD.fderiv]
    rw [ContinuousLinearMap.integral_apply ?_]
    · rfl
    · exact hc3.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmul : ∀ (c : ℍ) (i : Fin 4), c * ∫ a, fderiv ℝ Ψ (x, j a)
      ((ContinuousLinearMap.inl ℝ (EuclideanPoint 4) P) (standardBasisVector i)) ∂μ =
      ∫ a, c * fderiv ℝ Ψ (x, j a)
        ((ContinuousLinearMap.inl ℝ (EuclideanPoint 4) P) (standardBasisVector i)) ∂μ :=
    fun c i => ((ContinuousLinearMap.mul ℝ ℍ c).integral_comp_comm (hcont i)).symm
  set A : Fin 4 → α → ℍ := fun i a => fderiv ℝ Ψ (x, j a)
    ((ContinuousLinearMap.inl ℝ (EuclideanPoint 4) P) (standardBasisVector i))
  have i1 : Integrable (fun a => (⟨0, 1, 0, 0⟩ : ℍ) * A 1 a) μ := (hcont 1).const_mul _
  have i2 : Integrable (fun a => (⟨0, 0, 1, 0⟩ : ℍ) * A 2 a) μ := (hcont 2).const_mul _
  have i3 : Integrable (fun a => (⟨0, 0, 0, 1⟩ : ℍ) * A 3 a) μ := (hcont 3).const_mul _
  have i01 : Integrable (fun a => A 0 a + (⟨0, 1, 0, 0⟩ : ℍ) * A 1 a) μ := (hcont 0).add i1
  have i012 : Integrable (fun a => A 0 a + (⟨0, 1, 0, 0⟩ : ℍ) * A 1 a +
      (⟨0, 0, 1, 0⟩ : ℍ) * A 2 a) μ := i01.add i2
  have hR : ∫ a, quaternionDiracFst Ψ (x, j a) ∂μ = ∫ a, (A 0 a + (⟨0, 1, 0, 0⟩ : ℍ) * A 1 a +
      (⟨0, 0, 1, 0⟩ : ℍ) * A 2 a + (⟨0, 0, 0, 1⟩ : ℍ) * A 3 a) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun a => by
      simp only [quaternionDiracFst, quaternionDirac, quaternionPartial_fst (hdq x hx a)]; rfl)
  rw [hR, integral_add i012 i3, integral_add i01 i2, integral_add (hcont 0) i1]
  simp only [quaternionDirac, hp, hmul]
  rfl

/-- **`Dʳ` passes under the integral**, on `U`. -/
theorem quaternionDirac_iterate_integral {Ψ : EuclideanPoint 4 × P → ℍ}
    {W : Set (EuclideanPoint 4 × P)} (hW : IsOpen W) (hΨ : ContDiffOn ℝ ∞ Ψ W) {j : α → P}
    (hj : Continuous j) {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    (hUW : ∀ x ∈ U, ∀ a, (x, j a) ∈ W) (r : ℕ) :
    EqOn (quaternionDirac^[r] fun y => ∫ a, Ψ (y, j a) ∂μ)
      (fun y => ∫ a, (quaternionDiracFst^[r] Ψ) (y, j a) ∂μ) U := by
  induction r generalizing Ψ with
  | zero => intro y _; rfl
  | succ r ih =>
    intro y hy
    simp only [Function.iterate_succ_apply]
    rw [quaternionDirac_iterate_eqOn_of_eqOn hU
      (fun z hz => quaternionDirac_integral hW hΨ hj hU hUW hz) r hy]
    exact ih (contDiffOn_quaternionDiracFst hW hΨ) hy

end Integral

/-! ## The Cauchy-type integral -/

/-- **The Cauchy-type integral** `F(x) = ∑_{j<k} (−1)ʲ ∫_{|u−c|=R} g_{j+1}(u − x) dσ_u G_j(u)`
[Bra76b, (2.1)]. -/
def quaternionCauchyTypeIntegral (k : ℕ) (c : EuclideanPoint 4) (R : ℝ)
    (G : ℕ → EuclideanPoint 4 → ℍ) (x : EuclideanPoint 4) : ℍ :=
  ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
    quaternionBallFlux c R (fun y => quaternionKernel (j + 1) (y - x)) (G j)

/-- The kernel `Ψ(x, (y, q)) = ∑_{j<k} (−1)ʲ g_{j+1}(y − x) q_j`. -/
def quaternionCauchyTypeKernel (k : ℕ) (p : EuclideanPoint 4 × (EuclideanPoint 4 × (Fin k → ℍ))) : ℍ :=
  ∑ j : Fin k, quaternionKernel (j + 1) (p.2.1 - p.1) * ((-1 : ℝ) ^ (j : ℕ) • p.2.2 j)

theorem contDiffOn_quaternionKernel (k : ℕ) :
    ContDiffOn ℝ ∞ (quaternionKernel k) {x | x ≠ 0} :=
  (analyticOnNhd_quaternionKernel k).contDiffOn isOpen_ne.uniqueDiffOn

theorem contDiffOn_quaternionCauchyTypeKernel (k : ℕ) :
    ContDiffOn ℝ ∞ (quaternionCauchyTypeKernel k) {p | p.2.1 - p.1 ≠ 0} := by
  refine ContDiffOn.sum fun j _ => ContDiffOn.mul ?_ ?_
  · exact (contDiffOn_quaternionKernel (j + 1)).comp (by fun_prop) fun p hp => hp
  · exact (by fun_prop : ContDiff ℝ ∞ fun p : EuclideanPoint 4 × (EuclideanPoint 4 × (Fin k → ℍ)) =>
      p.2.2 j).contDiffOn.const_smul _

/-- **`Dᵏ_x Ψ(x, (y, q)) = 0`** for `y ≠ x`: `Dᵏ[g_{j+1}(y − x) q] = ±(Dᵏg_{j+1})(y − x) q` and
`Dᵏ g_{j+1} = 0` off `0` for `j < k`. -/
theorem quaternionDirac_iterate_quaternionCauchyTypeKernel {k : ℕ} {x y : EuclideanPoint 4}
    (hxy : y - x ≠ 0) (q : Fin k → ℍ) :
    (quaternionDirac^[k] fun z => quaternionCauchyTypeKernel k (z, (y, q))) x = 0 := by
  have hS : IsOpen {z : EuclideanPoint 4 | z ≠ 0} := isOpen_ne
  have hV : IsOpen {z : EuclideanPoint 4 | y - z ∈ {z : EuclideanPoint 4 | z ≠ 0}} :=
    hS.preimage (by fun_prop)
  have hxV : x ∈ {z : EuclideanPoint 4 | y - z ∈ {z : EuclideanPoint 4 | z ≠ 0}} := hxy
  set V := {z : EuclideanPoint 4 | y - z ∈ {z : EuclideanPoint 4 | z ≠ 0}}
  have hterm : ∀ j : Fin k, ContDiffOn ℝ ∞
      (fun z => quaternionKernel (j + 1) (y - z) * ((-1 : ℝ) ^ (j : ℕ) • q j)) V := fun j =>
    ((contDiffOn_quaternionKernel _).comp (contDiff_const.sub contDiff_id).contDiffOn
      fun z hz => hz).mul contDiffOn_const
  have hsum := quaternionDirac_iterate_finset_sum (s := Finset.univ) hV (fun j _ => hterm j) k hxV
  have hK : (fun z => quaternionCauchyTypeKernel k (z, (y, q))) =
      fun z => ∑ j : Fin k, quaternionKernel (j + 1) (y - z) * ((-1 : ℝ) ^ (j : ℕ) • q j) := rfl
  rw [hK, hsum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [quaternionDirac_iterate_comp_sub_mul hS (contDiffOn_quaternionKernel (j + 1)) y _ k hxV]
  have h0 : (quaternionDirac^[k] (quaternionKernel (j + 1))) (y - x) = 0 := by
    obtain ⟨m, hm⟩ : ∃ m, k = m + ((j : ℕ) + 1) := ⟨k - ((j : ℕ) + 1), by omega⟩
    have he : (quaternionDirac^[k] (quaternionKernel ((j : ℕ) + 1))) =
        quaternionDirac^[m] (quaternionDirac^[(j : ℕ) + 1] (quaternionKernel ((j : ℕ) + 1))) := by
      rw [← Function.iterate_add_apply, ← hm]
    rw [he]
    exact quaternionDirac_iterate_eqOn_zero_of_eqOn_zero hS
      (fun z hz => quaternionDirac_iterate_quaternionKernel_eq_zero (by omega) hz) _ hxV
  simp only [h0, zero_mul, smul_zero]

/-- **[Bra76b, Theorems 2.1 (i) and 2.2 (i)]**: for `G₀, …, G_{k−1}` continuous on the sphere
`|u − c| = R`, `R > 0`, the Cauchy-type integral is smooth with `DᵏF = 0` off the sphere. -/
theorem quaternionCauchyTypeIntegral_spec {k : ℕ} {c : EuclideanPoint 4} {R : ℝ} (hR : 0 < R)
    {G : ℕ → EuclideanPoint 4 → ℍ}
    (hG : ∀ i < k, Continuous fun u : unitSphere 4 => G i (c + R • 𝔢 u)) :
    ContDiffOn ℝ ∞ (quaternionCauchyTypeIntegral k c R G) {x | euclideanNorm (x - c) ≠ R} ∧
      EqOn (quaternionDirac^[k] (quaternionCauchyTypeIntegral k c R G)) 0
        {x | euclideanNorm (x - c) ≠ R} := by
  have : CompactSpace (unitSphere 4) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  set U := {x : EuclideanPoint 4 | euclideanNorm (x - c) ≠ R}
  have hU : IsOpen U := isOpen_ne_fun (continuous_euclideanNorm.comp (by fun_prop)) continuous_const
  set W := {p : EuclideanPoint 4 × (EuclideanPoint 4 × (Fin k → ℍ)) | p.2.1 - p.1 ≠ 0}
  have hW : IsOpen W := isOpen_ne_fun (by fun_prop) continuous_const
  set ju : unitSphere 4 → EuclideanPoint 4 × (Fin k → ℍ) := fun u =>
    (c + R • 𝔢 u, fun i => R ^ 3 • (quaternionPoint (𝔢 u) * G i (c + R • 𝔢 u)))
  have hsph : Continuous fun u : unitSphere 4 => c + R • 𝔢 u :=
    continuous_const.add (((𝔢).continuous.comp continuous_subtype_val).const_smul R)
  have hj : Continuous ju := by
    refine hsph.prodMk
      (continuous_pi fun i : Fin k => (Continuous.mul ?_ (hG i.1 i.2)).const_smul (R ^ 3))
    exact continuous_quaternionPoint.comp
      ((𝔢).continuous.comp continuous_subtype_val)
  have hUW : ∀ x ∈ U, ∀ u, (x, ju u) ∈ W := fun x hx u => by
    show c + R • 𝔢 u - x ≠ 0
    intro h
    apply hx
    rw [show x - c = R • 𝔢 u by rw [sub_eq_zero] at h; rw [← h]; abel,
      euclideanNorm_smul_euclideanSpaceEquiv hR.le]
  have hΨ := contDiffOn_quaternionCauchyTypeKernel k
  -- `F` is the integral of the kernel
  have hF : EqOn (quaternionCauchyTypeIntegral k c R G)
      (fun x => ∫ u, quaternionCauchyTypeKernel k (x, ju u) ∂sphereMeasure 4) U := fun x hx => by
    have hint : ∀ j ∈ Finset.range k, Integrable (fun u : unitSphere 4 => (-1 : ℝ) ^ j •
        (R ^ 3 • (quaternionKernel (j + 1) (c + R • 𝔢 u - x) * quaternionPoint (𝔢 u) *
          G j (c + R • 𝔢 u)))) (sphereMeasure 4) := fun j hj => by
      refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      refine (((Continuous.mul ?_ ?_).mul (hG j (Finset.mem_range.1 hj))).const_smul
        (R ^ 3)).const_smul ((-1 : ℝ) ^ j)
      · exact (contDiffOn_quaternionKernel (j + 1)).continuousOn.comp_continuous
          (hsph.sub continuous_const) fun u => hUW x hx u
      · exact continuous_quaternionPoint.comp
          ((𝔢).continuous.comp continuous_subtype_val)
    simp only [quaternionCauchyTypeIntegral, quaternionBallFlux]
    simp_rw [← integral_smul]
    rw [← integral_finsetSum _ hint]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [quaternionCauchyTypeKernel, ju, Fin.sum_univ_eq_sum_range
      (fun j => quaternionKernel (j + 1) (c + R • 𝔢 u - x) * ((-1 : ℝ) ^ j •
        R ^ 3 • (quaternionPoint (𝔢 u) * G j (c + R • 𝔢 u))))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_smul_comm, smul_smul, mul_assoc]
  refine ⟨(contDiffOn_integral_quaternion hW hΨ hj hU hUW).congr hF, fun x hx => ?_⟩
  rw [quaternionDirac_iterate_eqOn_of_eqOn hU hF k hx,
    quaternionDirac_iterate_integral hW hΨ hj hU hUW k hx, Pi.zero_apply]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun u => ?_)
  show (quaternionDiracFst^[k] (quaternionCauchyTypeKernel k)) (x, ju u) = 0
  rw [quaternionDiracFst_iterate]
  exact quaternionDirac_iterate_quaternionCauchyTypeKernel (hUW x hx u) _

/-- **[Bra76b, Theorems 2.1 (i) and 2.2 (i)]** with `G_j = Dʲg`, `g` of class `C^{k−1}` on an open
set containing the sphere `|u − c| = R`. -/
theorem quaternionCauchyTypeIntegral_dirac_spec {k : ℕ} {c : EuclideanPoint 4} {R : ℝ}
    (hR : 0 < R) {g : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    (hsub : ∀ u, euclideanNorm (u - c) = R → u ∈ U) (hg : ContDiffOn ℝ (k - 1 : ℕ) g U) :
    ContDiffOn ℝ ∞ (quaternionCauchyTypeIntegral k c R fun j => quaternionDirac^[j] g)
        {x | euclideanNorm (x - c) ≠ R} ∧
      EqOn (quaternionDirac^[k] (quaternionCauchyTypeIntegral k c R fun j => quaternionDirac^[j] g))
        0 {x | euclideanNorm (x - c) ≠ R} := by
  refine quaternionCauchyTypeIntegral_spec hR fun i hi => ?_
  have h := contDiffOn_quaternionDirac_iterate (m := 0) i hU
    (hg.of_le (by exact_mod_cast (show 0 + i ≤ k - 1 by omega)))
  refine h.continuousOn.comp_continuous (continuous_const.add
    (((𝔢).continuous.comp continuous_subtype_val).const_smul R)) fun u => hsub _ ?_
  rw [add_sub_cancel_left, euclideanNorm_smul_euclideanSpaceEquiv hR.le]

end CliffordAnalysis

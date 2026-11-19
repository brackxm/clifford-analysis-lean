/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicCauchy

/-!
# The mean value theorem for (k)-monogenic functions

[Bra76a, §5, Theorem 5.1] for the CK operator `D = ∂₀ + ∑ eᵢ∂ᵢ` on `Cl_{0,n}`-valued functions on
`ℝ^{n+1}`: for `D^{k+1}f = 0` near the closed ball `|u − a| ≤ t`,

`f(a) = |B(a, t)|⁻¹ ∑_{j ≤ k} (−1)ʲ ∫_{B(a, t)} ((u₀ − a₀)ʲ/j!) Dʲf(u) du`

(`ckCoords_eq_volume_inv_smul_sum`), `|B(a, t)| = σ(Sⁿ) t^{n+1}/(n + 1)`; the source's `n = 3`, where
`|B(a, t)| = t⁴ω₄/4`.

## The proof

The source's: Cauchy's formula (`FunctionTheory/Polymonogenic/PolymonogenicCauchy.lean`) and Stokes' theorem.
On the sphere `|u − a| = t` the kernel `g_{j+1}(u − a)` is `(σ(Sⁿ) t^{n+1})⁻¹ G_j(u)`, with the
smooth `G_j(u) = ((u₀ − a₀)ʲ/j!) (u − a)‾` (`ckMeanKernel`, `ckPolyFundamentalSolution_sphere`).
Since `(u − a)‾ D = n + 1`, `G₀ D = n + 1` and `G_{j+1} D = G_j + (n + 1)(u₀ − a₀)^{j+1}/(j+1)!`
(`ckPointRightDirac_ckMeanKernel_succ`), so Stokes' theorem gives
`∫_{|u−a|=t} G_j dσ Dʲf = A_j + A_{j+1} + (n + 1) ∫ ((u₀ − a₀)ʲ/j!) Dʲf`, with `A₀ = 0` and
`A_{j+1} = ∫ G_j D^{j+1}f` (`ckBallFlux_ckMeanKernel_eq`). The alternating sum telescopes to
`(−1)ᵏ A_{k+1} = 0`.

The paper's own statements: `Literature/Brackx1976KMonogenic.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## The conjugate paravector and the kernels on the sphere -/

/-- `v ↦ v̄ = v₀ − ∑ vᵢ₊₁ eᵢ`, a real-linear map `ℝ^{n+1} → Cl_{0,n}`. -/
def ckParavectorConjLinear (n : ℕ) : EuclideanPoint (n + 1) →ₗ[ℝ] EuclideanCliffordAlgebra n :=
  (Algebra.linearMap ℝ (EuclideanCliffordAlgebra n)).comp (LinearMap.proj 0) -
    (CliffordAlgebra.ι (euclideanQuadraticForm n)).comp (LinearMap.funLeft ℝ ℝ Fin.succ)

theorem ckParavectorConjLinear_apply (v : EuclideanPoint (n + 1)) :
    ckParavectorConjLinear n v = algebraMap ℝ _ (v 0) - ιₙ (Fin.tail v) :=
  rfl

theorem ckParavectorPoint_mul_ckParavectorConjLinear (x : EuclideanPoint (n + 1)) :
    ckParavectorPoint x * ckParavectorConjLinear n x = algebraMap ℝ _ (euclideanNormSq x) := by
  have h := ckParavector_mul_conj ((x 0, Fin.tail x) : ℝ × EuclideanPoint n)
  rw [ckNormSq_eq_euclideanNormSq, ckPointEquiv_symm_apply, Fin.cons_self_tail] at h
  rw [ckParavectorConjLinear_apply]
  exact h

theorem ckParavectorConjLinear_mul_ckParavectorPoint (x : EuclideanPoint (n + 1)) :
    ckParavectorConjLinear n x * ckParavectorPoint x = algebraMap ℝ _ (euclideanNormSq x) := by
  have h := ckParavectorConj_mul ((x 0, Fin.tail x) : ℝ × EuclideanPoint n)
  rw [ckNormSq_eq_euclideanNormSq, ckPointEquiv_symm_apply, Fin.cons_self_tail] at h
  rw [ckParavectorConjLinear_apply]
  exact h

@[deprecated (since := "2026-11-18")] alias ckVectorPoint_symm_apply := ckPointEquiv_apply

/-- `(t²)^{−(n+1)/2} = t^{−(n+1)}`. -/
theorem sq_rpow_neg_succ_div_two {t : ℝ} (ht : 0 < t) :
    (t ^ 2) ^ (-((n : ℝ) + 1) / 2) = (t ^ (n + 1))⁻¹ := by
  rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le,
    show ((2 : ℕ) : ℝ) * (-((n : ℝ) + 1) / 2) = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg ht.le, Real.rpow_natCast]

/-- The smooth kernel `G_j(u) = ((u₀ − a₀)ʲ/j!) (u − a)‾`. -/
def ckMeanKernel (j : ℕ) (a u : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  ckAxisMonomial j (u - a) • ckParavectorConjLinear n (u - a)

/-- On the sphere `|u − a| = t`, `g_{j+1}(u − a) = (σ(Sⁿ) t^{n+1})⁻¹ G_j(u)`. -/
theorem ckPolyFundamentalSolution_sphere (j : ℕ) (a : EuclideanPoint (n + 1)) {t : ℝ} (ht : 0 < t)
    (u : unitSphere (n + 1)) :
    ckPolyFundamentalSolution n j (a + t • 𝔢 u - a) =
      ((sphereMeasure (n + 1)).real univ * t ^ (n + 1))⁻¹ • ckMeanKernel j a (a + t • 𝔢 u) := by
  have hnorm : euclideanNormSq (t • 𝔢 u) = t ^ 2 := by
    have h := euclideanNorm_smul_euclideanSpaceEquiv ht.le u
    rw [euclideanNorm] at h
    have h0 : 0 ≤ euclideanNormSq (t • 𝔢 u) := Finset.sum_nonneg fun i _ => sq_nonneg _
    conv_rhs => rw [← h]
    rw [Real.sq_sqrt h0]
  rw [add_sub_cancel_left, ckMeanKernel, add_sub_cancel_left, ckPolyFundamentalSolution,
    ckFundamentalSolution, ckCauchyKernelPoint, ckCauchyKernel_eq_smul_conj,
    ckNormSq_eq_euclideanNormSq, ContinuousLinearEquiv.symm_apply_apply, hnorm,
    sq_rpow_neg_succ_div_two ht, ckPointEquiv_apply, ckParavectorConjLinear_apply,
    ckParavectorConj, smul_smul, smul_smul, smul_comm _ (ckAxisMonomial j _), mul_inv, smul_smul,
    ← mul_assoc]

/-- `∫_{|y−a|=t} g_{j+1}(y − a) dσ h = (σ(Sⁿ) t^{n+1})⁻¹ ∫_{|y−a|=t} G_j dσ h`. -/
theorem ckBallFlux_ckPolyFundamentalSolution_eq (j : ℕ) (a : EuclideanPoint (n + 1)) {t : ℝ}
    (ht : 0 < t) (h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    ckBallFlux a t (fun y => ckPolyFundamentalSolution n j (y - a)) h =
      ((sphereMeasure (n + 1)).real univ * t ^ (n + 1))⁻¹ • ckBallFlux a t (ckMeanKernel j a) h := by
  rw [ckBallFlux, ckBallFlux, ← integral_smul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  dsimp only
  rw [ckPolyFundamentalSolution_sphere j a ht u, smul_mul_assoc, smul_mul_assoc, map_smul,
    smul_comm]

/-! ## `G_j D` -/

/-- The coordinates of `v̄`, a continuous linear map. -/
def ckParavectorConjCLM (n : ℕ) : EuclideanPoint (n + 1) →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap ((𝔈 n).toLinearMap.comp (ckParavectorConjLinear n))

theorem ckParavectorConjCLM_apply (v : EuclideanPoint (n + 1)) :
    ckParavectorConjCLM n v = 𝔈 n (ckParavectorConjLinear n v) :=
  rfl

theorem contDiff_ckMeanKernel (j : ℕ) (a : EuclideanPoint (n + 1)) :
    ContDiff ℝ ∞ (fun y => 𝔈 n (ckMeanKernel j a y)) := by
  have hfun : (fun y => 𝔈 n (ckMeanKernel j a y)) =
      fun y => ckAxisMonomial j (y - a) • ckParavectorConjCLM n (y - a) := by
    funext y; rw [ckMeanKernel, map_smul, ckParavectorConjCLM_apply]
  rw [hfun]
  exact ((contDiff_ckAxisMonomial j).comp (contDiff_id.sub contDiff_const)).smul
    ((ckParavectorConjCLM n).contDiff.comp (contDiff_id.sub contDiff_const))

theorem ckPartial_ckParavectorConjLinear (a : EuclideanPoint (n + 1)) (j : Fin (n + 1))
    (y : EuclideanPoint (n + 1)) :
    ckPartial j (fun z => ckParavectorConjLinear n (z - a)) y =
      ckParavectorConjLinear n (standardBasisVector j) := by
  have hd : HasFDerivAt (fun z => 𝔈 n (ckParavectorConjLinear n (z - a)))
      ((ckParavectorConjCLM n).comp (ContinuousLinearMap.id ℝ _)) y :=
    (ckParavectorConjCLM n).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const a)
  apply (𝔈 n).injective
  rw [coords_ckPartial, hd.fderiv, ContinuousLinearMap.comp_id, ckParavectorConjCLM_apply]

theorem ckParavectorConjLinear_standardBasisVector_zero :
    ckParavectorConjLinear n (standardBasisVector (0 : Fin (n + 1))) = 1 := by
  have ht : Fin.tail (standardBasisVector (0 : Fin (n + 1))) = 0 := by
    funext i
    simp [Fin.tail, standardBasisVector, Fin.succ_ne_zero]
  rw [ckParavectorConjLinear_apply, ht]
  simp [standardBasisVector]

theorem ckParavectorConjLinear_standardBasisVector_succ (i : Fin n) :
    ckParavectorConjLinear n (standardBasisVector i.succ) = -ιₙ (standardBasisVector i) := by
  rw [ckParavectorConjLinear_apply, standardBasisVector_succ_eq_cons]
  simp

/-- `(u − a)‾ D = n + 1`. -/
theorem ckPointRightDirac_ckParavectorConjLinear (a y : EuclideanPoint (n + 1)) :
    ckPointRightDirac (fun z => ckParavectorConjLinear n (z - a)) y =
      algebraMap ℝ _ ((n : ℝ) + 1) := by
  simp only [ckPointRightDirac, ckPartial_ckParavectorConjLinear,
    ckParavectorConjLinear_standardBasisVector_zero, ckParavectorConjLinear_standardBasisVector_succ,
    neg_mul, gen_mul_gen_self, neg_neg, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [map_add, map_one, add_comm, Algebra.algebraMap_eq_smul_one, nsmul_eq_mul, Nat.cast_smul_eq_nsmul]
  rw [nsmul_eq_mul]

theorem ckMeanKernel_zero (a : EuclideanPoint (n + 1)) :
    ckMeanKernel 0 a = fun z => ckParavectorConjLinear n (z - a) := by
  funext z
  simp [ckMeanKernel]

/-- `G₀ D = n + 1` and `G_{j+1} D = G_j + (n + 1)(u₀ − a₀)^{j+1}/(j+1)!`. -/
theorem ckPointRightDirac_ckMeanKernel_zero (a y : EuclideanPoint (n + 1)) :
    ckPointRightDirac (ckMeanKernel 0 a) y = algebraMap ℝ _ ((n : ℝ) + 1) := by
  rw [ckMeanKernel_zero, ckPointRightDirac_ckParavectorConjLinear]

theorem ckPointRightDirac_ckMeanKernel_succ (j : ℕ) (a y : EuclideanPoint (n + 1)) :
    ckPointRightDirac (ckMeanKernel (j + 1) a) y =
      ckMeanKernel j a y + ckAxisMonomial (j + 1) (y - a) • algebraMap ℝ _ ((n : ℝ) + 1) := by
  have hd : DifferentiableAt ℝ (fun z => 𝔈 n (ckParavectorConjLinear n (z - a))) y :=
    ((ckParavectorConjCLM n).differentiable.comp (differentiable_id.sub_const a)) y
  have h := ckPointRightDirac_ckAxisMonomial_smul j a hd
  rw [ckPointRightDirac_ckParavectorConjLinear] at h
  exact h

/-! ## The mean value theorem -/

/-- The term `j` of the telescoping sum: by Stokes' theorem with `G_j`,
`∫_{|y−a|=t} G_j dσ h = A_j + ∫ G_j D h + (n + 1) ∫ ((y₀ − a₀)ʲ/j!) h`, with `A₀ = 0` and
`A_{j+1} = ∫ G_j h`; `h = Dʲf`, and `D h = D^{j+1}f`. -/
theorem ckBallFlux_ckMeanKernel_eq {a : EuclideanPoint (n + 1)} {t : ℝ} (ht : 0 < t)
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall a t ⊆ U)
    (F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (hF : ∀ j, F (j + 1) = ckPointDirac (F j)) (j : ℕ)
    (hj : ContDiffOn ℝ 1 (fun y => 𝔈 n (F j y)) U)
    (hj' : ∀ i ≤ j, ContinuousOn (fun y => 𝔈 n (F i y)) U) :
    ckBallFlux a t (ckMeanKernel j a) (F j) =
      (Nat.casesOn j 0 fun i =>
          ∫ y in euclideanBall a t, 𝔈 n (ckMeanKernel i a y * F (i + 1) y) :
        EuclideanCliffordCoordinates n) +
        (∫ y in euclideanBall a t, 𝔈 n (ckMeanKernel j a y * F (j + 1) y)) +
        ((n : ℝ) + 1) • ∫ y in euclideanBall a t, 𝔈 n (ckAxisMonomial j (y - a) • F j y) := by
  have hG : ∀ i, ContinuousOn (fun y => 𝔈 n (ckMeanKernel i a y)) (euclideanClosedBall a t) :=
    fun i => (contDiff_ckMeanKernel i a).continuous.continuousOn
  have hFc : ∀ i, ContinuousOn (fun y => 𝔈 n (F i y)) U → ContinuousOn (fun y => 𝔈 n (F i y))
      (euclideanClosedBall a t) := fun i h => h.mono hsub
  have hF1 : ContinuousOn (fun y => 𝔈 n (F (j + 1) y)) (euclideanClosedBall a t) := by
    rw [hF]
    exact (contDiffOn_ckPointDirac (m := 0) hU (by simpa using hj)).continuousOn.mono hsub
  have hM : IntegrableOn (fun y => 𝔈 n (ckAxisMonomial j (y - a) • F j y)) (euclideanBall a t) := by
    simp only [map_smul]
    exact ((((contDiff_ckAxisMonomial j).comp (contDiff_id.sub contDiff_const)).continuous
      |>.continuousOn.smul (hFc j (hj' j le_rfl))).integrableOn_compact
      (isCompact_euclideanClosedBall a t)).mono_set (euclideanBall_subset_euclideanClosedBall a t)
  have hB : IntegrableOn (fun y => 𝔈 n (ckMeanKernel j a y * F (j + 1) y)) (euclideanBall a t) :=
    integrableOn_euclideanBall_mul (hG j) hF1
  have hM' : IntegrableOn (fun y => ((n : ℝ) + 1) • 𝔈 n (ckAxisMonomial j (y - a) • F j y))
      (euclideanBall a t) := hM.smul ((n : ℝ) + 1)
  rw [ckBallFlux_eq_integral ht hU hsub ((contDiff_ckMeanKernel j a).contDiffOn.of_le (by simp)) hj]
  cases j with
  | zero =>
    rw [setIntegral_congr_fun (measurableSet_euclideanBall a t)
      (g := fun y => 𝔈 n (ckMeanKernel 0 a y * F (0 + 1) y) +
        ((n : ℝ) + 1) • 𝔈 n (ckAxisMonomial 0 (y - a) • F 0 y)) fun y _ => by
        dsimp only
        rw [ckPointRightDirac_ckMeanKernel_zero, ← hF, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          one_mul, ckAxisMonomial_zero, one_smul, map_add, map_smul, add_comm],
      integral_add hB hM', integral_smul]
    simp
  | succ i =>
    have hA : IntegrableOn (fun y => 𝔈 n (ckMeanKernel i a y * F (i + 1) y)) (euclideanBall a t) :=
      integrableOn_euclideanBall_mul (hG i) (hFc _ (hj' (i + 1) le_rfl))
    have hAB : IntegrableOn (fun y => 𝔈 n (ckMeanKernel i a y * F (i + 1) y) +
        𝔈 n (ckMeanKernel (i + 1) a y * F (i + 1 + 1) y)) (euclideanBall a t) := hA.add hB
    rw [setIntegral_congr_fun (measurableSet_euclideanBall a t)
      (g := fun y => 𝔈 n (ckMeanKernel i a y * F (i + 1) y) +
        𝔈 n (ckMeanKernel (i + 1) a y * F (i + 1 + 1) y) +
        ((n : ℝ) + 1) • 𝔈 n (ckAxisMonomial (i + 1) (y - a) • F (i + 1) y)) fun y _ => by
        dsimp only
        rw [ckPointRightDirac_ckMeanKernel_succ, ← hF, add_mul, smul_mul_assoc,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_comm, map_add, map_add,
          map_smul]
        abel,
      integral_add hAB hM', integral_add hA hB, integral_smul]

/-- **The mean value theorem for (k)-monogenic functions** [Bra76a, Theorem 5.1]: for `f` of class
`C^{k+1}` with `D^{k+1}f = 0` near the closed ball `|u − a| ≤ t`,
`f(a) = |B(a, t)|⁻¹ ∑_{j ≤ k} (−1)ʲ ∫_{B(a, t)} ((u₀ − a₀)ʲ/j!) Dʲf(u) du`. -/
theorem ckCoords_eq_volume_inv_smul_sum (k : ℕ) {a : EuclideanPoint (n + 1)} {t : ℝ} (ht : 0 < t)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedBall a t ⊆ U)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) U)
    (hD : EqOn (ckPointDirac^[k + 1] f) 0 U) :
    𝔈 n (f a) = (volume.real (euclideanBall a t))⁻¹ • ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j •
      ∫ u in euclideanBall a t, 𝔈 n (ckAxisMonomial j (u - a) • ckPointDirac^[j] f u) := by
  have ha : a ∈ euclideanBall a t := by
    change euclideanNorm (a - a) < t
    simpa [euclideanNorm, euclideanNormSq] using ht
  set F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n := fun j => ckPointDirac^[j] f
    with hFdef
  have hF : ∀ j, F (j + 1) = ckPointDirac (F j) := fun j => Function.iterate_succ_apply' _ _ _
  have hreg : ∀ {m j : ℕ}, m + j ≤ k + 1 → ContDiffOn ℝ m (fun y => 𝔈 n (F j y)) U :=
    fun {m j} h => contDiffOn_ckPointDirac_iterate j hU (hf.of_le (by exact_mod_cast h))
  set A : ℕ → EuclideanCliffordCoordinates n := fun j => Nat.casesOn j 0 fun i =>
    ∫ y in euclideanBall a t, 𝔈 n (ckMeanKernel i a y * F (i + 1) y) with hAdef
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j • ckBallFlux a t (fun y => ckPolyFundamentalSolution n j (y - a)) (F j) =
        ((sphereMeasure (n + 1)).real univ * t ^ (n + 1))⁻¹ •
          ((-1 : ℝ) ^ j • (A j + A (j + 1)) + ((n : ℝ) + 1) • (-1 : ℝ) ^ j •
            ∫ y in euclideanBall a t, 𝔈 n (ckAxisMonomial j (y - a) • F j y)) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [ckBallFlux_ckPolyFundamentalSolution_eq j a ht,
      ckBallFlux_ckMeanKernel_eq ht hU hsub F hF j (hreg (by omega))
        fun i hi => (hreg (m := 0) (by omega)).continuousOn]
    rw [smul_comm, smul_add, smul_add, smul_comm ((n : ℝ) + 1)]
    simp only [smul_add]
    rfl
  rw [ckCoords_eq_sum_ckBallFlux k ha hU hsub hf hD, Finset.sum_congr rfl hterm, ← Finset.smul_sum,
    Finset.sum_add_distrib, sum_range_neg_one_pow_smul_add, ← Finset.smul_sum]
  have hAk : A (k + 1) = 0 := by
    change ∫ y in euclideanBall a t, 𝔈 n (ckMeanKernel k a y * F (k + 1) y) = 0
    rw [setIntegral_congr_fun (measurableSet_euclideanBall a t) (g := fun _ => 0) fun y hy => by
      rw [hFdef]
      beta_reduce
      rw [hD (hsub (euclideanBall_subset_euclideanClosedBall a t hy))]; simp]
    simp
  have hvol := volume_real_euclideanBall (Nat.succ_pos n) a ht.le
  have hσ := (sphereMeasure_real_univ_pos (Nat.succ_pos n)).ne'
  rw [hAk, smul_zero, add_zero, show A 0 = 0 from rfl, zero_add, smul_smul, hvol]
  congr 1
  push_cast
  field_simp

end CliffordAnalysis

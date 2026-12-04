/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicQuaternionCauchyIntegral

/-!
# Cauchy's formula for `Dᵏ` on an annulus

The decomposition behind [Bra76b, Theorem 3.1, p. 142]: a left-`(k)`-monogenic `f` near the closed
annulus `r ≤ |y − c| ≤ R` is, in the open annulus, the difference of its Cauchy-type integrals over
the two spheres,

`f(x) = ∑_{j<k} (−1)ʲ ∫_{|y−c|=R} g_{j+1}(y − x) dσ_y Dʲf(y) − ∑_{j<k} (−1)ʲ ∫_{|y−c|=r} g_{j+1}(y − x) dσ_y Dʲf(y)`,

for the CK operator on `ℝ^{n+1}` (`ckCoords_eq_sum_ckBallFlux_sub_annulus`) and for `f : ℝ⁴ → ℍ`
(`eq_sum_quaternionBallFlux_sub_annulus`). With [Bra76b, Theorems 2.1 (i) and 2.2 (i)]
(`FunctionTheory/Polymonogenic/PolymonogenicQuaternionCauchyIntegral.lean`), `f = F₂ − F₁` on the annulus with `F₂`
left-`(k)`-monogenic in `|x − c| < R₂` and `F₁` in `|x − c| > R₁`
(`exists_quaternion_laurent_decomposition`), the first step of the proof of Theorem 3.1.

## The argument

As on balls (`FunctionTheory/Polymonogenic/PolymonogenicCauchy.lean`): the Cauchy–Pompeiu formula for `D` on the
annulus (`cliffordCoordinates_eq_annulus_fundamentalSolution_sub`, from Stokes' theorem there and
`cauchyPompeiu_of_stokes`), read in the CK model through `Φ`, then the step
`∫ g_{k+1}(y − x) h = flux − ∫ g_{k+2}(y − x) D h` from the formula for `((y₀ − x₀)^{k+1}/(k+1)!) h`,
by induction.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-- **The Cauchy–Pompeiu formula on an annulus**: for `x` in `R₁ < |x − c| < R₂` and `f` of class
`C¹` near the closed annulus, `f(x) = ∫_{|y−c|=R₂} E(y − x) dσ_y f(y) − ∫_{|y−c|=R₁} E(y − x) dσ_y f(y)
− ∫_{R₁<|y−c|<R₂} E(y − x) D f(y) dy`. -/
theorem cliffordCoordinates_eq_annulus_fundamentalSolution_sub {c x : EuclideanPoint (n + 1)}
    {R₁ R₂ : ℝ} (h1 : 0 < R₁) (hx : x ∈ euclideanAnnulus c R₁ R₂)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedAnnulus c R₁ R₂ ⊆ U) (hf : CliffordContDiffOn 1 f U) :
    cliffordCoordinates f x =
      ballFluxMul c R₂ (fun y => fundamentalSolution (n + 1) (y - x)) f -
        ballFluxMul c R₁ (fun y => fundamentalSolution (n + 1) (y - x)) f -
          ∫ y in euclideanAnnulus c R₁ R₂,
            cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - x) * smoothDirac f y) y := by
  have h12 : R₁ < R₂ := hx.1.trans hx.2
  set σ := (sphereMeasure (n + 1)).real univ
  have hσ : 0 < σ := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  have hfc : ContinuousOn (cliffordCoordinates f) U :=
    (show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).continuousOn
  have hsph : ∀ R, R = R₁ ∨ R = R₂ → {y | euclideanNorm (y - c) = R} ⊆ U := fun R hR y hy => by
    refine hsub ?_
    show R₁ ≤ _ ∧ _ ≤ R₂
    rw [show euclideanNorm (y - c) = R from hy]
    rcases hR with rfl | rfl
    · exact ⟨le_rfl, h12.le⟩
    · exact ⟨h12.le, le_rfl⟩
  have hP := cauchyPompeiu_of_stokes (isOpen_euclideanAnnulus c R₁ R₂)
    (isCompact_euclideanClosedAnnulus c R₁ R₂) (euclideanAnnulus_subset c R₁ R₂) hU hsub hx hf
    (fun g => ballFluxMul c R₂ g f - ballFluxMul c R₁ g f)
    (fun g hg => ballFluxMul_sub_ballFluxMul_eq_integral h1 h12 hU hsub hg hf)
    ((continuous_ballFluxMul_regularizedCauchyKernel (h1.trans h12).le (ne_of_lt hx.2)
      (hfc.mono (hsph R₂ (Or.inr rfl)))).sub
      (continuous_ballFluxMul_regularizedCauchyKernel h1.le (ne_of_gt hx.1)
        (hfc.mono (hsph R₁ (Or.inl rfl)))))
  have h : (fun y => fundamentalSolution (n + 1) (y - x)) =
      fun y => (-σ⁻¹) • cauchyKernel (n + 1) (y - x) := by
    funext y; rfl
  have hvol : ∫ y in euclideanAnnulus c R₁ R₂,
      cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - x) * smoothDirac f y) y =
      (-σ⁻¹) • ∫ y in euclideanAnnulus c R₁ R₂,
        cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x) * smoothDirac f y) y := by
    rw [← integral_smul]
    refine setIntegral_congr_fun (isOpen_euclideanAnnulus c R₁ R₂).measurableSet fun y _ => ?_
    rw [cliffordCoordinates_apply, cliffordCoordinates_apply, show fundamentalSolution (n + 1) (y - x) =
      (-σ⁻¹) • cauchyKernel (n + 1) (y - x) from congrFun h y, smul_mul_assoc, map_smul]
  rw [hvol, h, ballFluxMul_smul_left, ballFluxMul_smul_left, ← smul_sub, hP]
  have hσ' : σ⁻¹ * (sphereMeasure (n + 1)).real univ = 1 := inv_mul_cancel₀ hσ.ne'
  set I := ∫ y in euclideanAnnulus c R₁ R₂,
    cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x) * smoothDirac f y) y
  rw [smul_add, smul_neg, smul_smul, neg_mul, hσ', neg_smul, one_smul, neg_neg]
  abel

/-! ## The CK model -/

/-- `e₀·` carries the flux of `E(· − x)`, `Φ f` to `θ` of the CK flux of `g₁(· − x)`, `f`. -/
theorem cliffordCoordinateMap_mulLeft_ballFluxMul_ckToVector (c x : EuclideanPoint (n + 1)) (R : ℝ)
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    cliffordCoordinateMap (LinearMap.mulLeft ℝ (ckAxisGen n))
        (ballFluxMul c R (fun y => fundamentalSolution (n + 1) (y - x)) fun y => ckToVector n (f y)) =
      ckCoordinateMap (ckVectorAlgHom n).toLinearMap
        (ckBallFlux c R (fun y => ckFundamentalSolution n (y - x)) f) := by
  rw [ballFluxMul, ← integral_comp_comm_of_injective _ ckAxisGen_mul_injective,
    cliffordCoordinateMap_mulLeft_ballFluxMul]
  simp only [ckAxisGen_mul_fundamentalSolution]
  rw [ckCoordinateMap_ckBallFlux]

/-- **The Cauchy–Pompeiu formula on an annulus** for the CK operator: for `x` in
`R₁ < |x − c| < R₂` and `f` of class `C¹` near the closed annulus,
`f(x) = ∫_{|y−c|=R₂} g₁(y − x) dσ_y f(y) − ∫_{|y−c|=R₁} g₁(y − x) dσ_y f(y) − ∫ g₁(y − x) D f(y) dy`. -/
theorem ckCoords_eq_ckBallFlux_sub_annulus {c x : EuclideanPoint (n + 1)} {R₁ R₂ : ℝ}
    (h1 : 0 < R₁) (hx : x ∈ euclideanAnnulus c R₁ R₂)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedAnnulus c R₁ R₂ ⊆ U)
    (hf : ContDiffOn ℝ 1 (fun y => 𝔈 n (f y)) U) :
    𝔈 n (f x) = ckBallFlux c R₂ (fun y => ckFundamentalSolution n (y - x)) f -
      ckBallFlux c R₁ (fun y => ckFundamentalSolution n (y - x)) f -
        ∫ y in euclideanAnnulus c R₁ R₂, 𝔈 n (ckFundamentalSolution n (y - x) * ckPointDirac f y) := by
  apply ckVectorAlgHom_coordinateMap_injective
  have h := congrArg (cliffordCoordinateMap (LinearMap.mulLeft ℝ (ckAxisGen n)))
    (cliffordCoordinates_eq_annulus_fundamentalSolution_sub h1 hx hU hsub
      (cliffordContDiffOn_ckLinearMap (ckToVector n) hf))
  rw [map_sub, map_sub, cliffordCoordinateMap_mulLeft_ballFluxMul_ckToVector,
    cliffordCoordinateMap_mulLeft_ballFluxMul_ckToVector,
    ← integral_comp_comm_of_injective _ ckAxisGen_mul_injective] at h
  rw [map_sub, map_sub, ← integral_comp_comm_of_injective _ ckVectorAlgHom_coordinateMap_injective]
  have hl : ckCoordinateMap (ckVectorAlgHom n).toLinearMap (𝔈 n (f x)) =
      cliffordCoordinateMap (LinearMap.mulLeft ℝ (ckAxisGen n))
        (cliffordCoordinates (fun y => ckToVector n (f y)) x) := by
    rw [cliffordCoordinates_apply, cliffordCoordinateMap_apply, LinearMap.mulLeft_apply,
      ckAxisGen_mul_ckToVector, ckCoordinateMap_apply, AlgHom.toLinearMap_apply]
  rw [hl, h]
  congr 1
  refine setIntegral_congr_fun (isOpen_euclideanAnnulus c R₁ R₂).measurableSet fun a ha => ?_
  have haU := hsub (euclideanAnnulus_subset c R₁ R₂ ha)
  have hfd := (hf.differentiableOn one_ne_zero a haU).differentiableAt (hU.mem_nhds haU)
  rw [cliffordCoordinates_apply, cliffordCoordinateMap_apply, LinearMap.mulLeft_apply, ← mul_assoc,
    ckAxisGen_mul_fundamentalSolution, smoothDirac_ckToVector hfd, ← map_mul, ckCoordinateMap_apply,
    AlgHom.toLinearMap_apply]

/-- `y ↦ g_{k+1}(y − x) h(y)` is integrable on an annulus, `h` continuous on its closure. -/
theorem integrableOn_annulus_ckPolyFundamentalSolution_sub_mul (k : ℕ) {c x : EuclideanPoint (n + 1)}
    {R₁ R₂ : ℝ} {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : ContinuousOn (fun y => 𝔈 n (h y)) (euclideanClosedAnnulus c R₁ R₂)) :
    IntegrableOn (fun y => 𝔈 n (ckPolyFundamentalSolution n k (y - x) * h y))
      (euclideanAnnulus c R₁ R₂) := by
  have hg := ((locallyIntegrable_comp_sub_right (locallyIntegrable_ckPolyFundamentalSolution k)
    x).integrableOn_isCompact (isCompact_euclideanClosedAnnulus c R₁ R₂)).mono_set
    (euclideanAnnulus_subset c R₁ R₂)
  have h := integrableOn_bilin_continuousOn (cliffordMulCoord n) hg hh
    (isCompact_euclideanClosedAnnulus c R₁ R₂) (isOpen_euclideanAnnulus c R₁ R₂).measurableSet
    (euclideanAnnulus_subset c R₁ R₂)
  simpa only [cliffordMulCoord_apply] using h

/-- **The step on an annulus**: `∫ g_{k+1}(y − x) h(y) dy = (flux₂ − flux₁)(g_{k+2}(· − x), h) −
∫ g_{k+2}(y − x) D h(y) dy`, from the Cauchy–Pompeiu formula for `((y₀ − x₀)^{k+1}/(k+1)!) h`. -/
theorem integral_annulus_ckPolyFundamentalSolution_sub_mul {c x : EuclideanPoint (n + 1)}
    {R₁ R₂ : ℝ} (h1 : 0 < R₁) (hx : x ∈ euclideanAnnulus c R₁ R₂)
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedAnnulus c R₁ R₂ ⊆ U)
    (hh : ContDiffOn ℝ 1 (fun y => 𝔈 n (h y)) U) (k : ℕ) :
    ∫ y in euclideanAnnulus c R₁ R₂, 𝔈 n (ckPolyFundamentalSolution n k (y - x) * h y) =
      ckBallFlux c R₂ (fun y => ckPolyFundamentalSolution n (k + 1) (y - x)) h -
        ckBallFlux c R₁ (fun y => ckPolyFundamentalSolution n (k + 1) (y - x)) h -
          ∫ y in euclideanAnnulus c R₁ R₂,
            𝔈 n (ckPolyFundamentalSolution n (k + 1) (y - x) * ckPointDirac h y) := by
  have hp : ContDiff ℝ 1 (fun y => ckAxisMonomial (n := n) (k + 1) (y - x)) :=
    ((contDiff_ckAxisMonomial (k + 1)).of_le (by simp)).comp (contDiff_id.sub contDiff_const)
  have hH : ContDiffOn ℝ 1 (fun y => 𝔈 n (ckAxisMonomial (k + 1) (y - x) • h y)) U := by
    simp only [map_smul]
    exact hp.contDiffOn.smul hh
  have hCP := ckCoords_eq_ckBallFlux_sub_annulus h1 hx hU hsub hH
  rw [sub_self, ckAxisMonomial_succ_apply_zero, zero_smul, map_zero] at hCP
  have hflux : ∀ R, ckBallFlux c R (fun y => ckFundamentalSolution n (y - x))
      (fun y => ckAxisMonomial (k + 1) (y - x) • h y) =
      ckBallFlux c R (fun y => ckPolyFundamentalSolution n (k + 1) (y - x)) h := fun R => by
    rw [ckBallFlux, ckBallFlux]
    refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only
    rw [ckPolyFundamentalSolution_succ_apply, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
  have hcont : ∀ {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n},
      ContDiffOn ℝ 0 (fun y => 𝔈 n (F y)) U →
      ContinuousOn (fun y => 𝔈 n (F y)) (euclideanClosedAnnulus c R₁ R₂) := fun hF =>
    hF.continuousOn.mono hsub
  have hDh : ContDiffOn ℝ 0 (fun y => 𝔈 n (ckPointDirac h y)) U :=
    contDiffOn_ckPointDirac (m := 0) hU (by simpa using hh)
  have hvol : ∫ y in euclideanAnnulus c R₁ R₂,
      𝔈 n (ckFundamentalSolution n (y - x) *
        ckPointDirac (fun z => ckAxisMonomial (k + 1) (z - x) • h z) y) =
      (∫ y in euclideanAnnulus c R₁ R₂, 𝔈 n (ckPolyFundamentalSolution n k (y - x) * h y)) +
        ∫ y in euclideanAnnulus c R₁ R₂,
          𝔈 n (ckPolyFundamentalSolution n (k + 1) (y - x) * ckPointDirac h y) := by
    rw [← integral_add (integrableOn_annulus_ckPolyFundamentalSolution_sub_mul k
        (hcont (hh.of_le (by norm_num))))
      (integrableOn_annulus_ckPolyFundamentalSolution_sub_mul (k + 1) (hcont hDh))]
    refine setIntegral_congr_fun (isOpen_euclideanAnnulus c R₁ R₂).measurableSet fun y hy => ?_
    have hyU := hsub (euclideanAnnulus_subset c R₁ R₂ hy)
    have hhd := (hh.differentiableOn one_ne_zero y hyU).differentiableAt (hU.mem_nhds hyU)
    rw [ckPointDirac_ckAxisMonomial_smul k x hhd, mul_add, mul_smul_comm, mul_smul_comm, ← map_add,
      ckPolyFundamentalSolution, ckPolyFundamentalSolution_succ_apply, smul_mul_assoc,
      smul_mul_assoc]
  rw [hflux, hflux, hvol] at hCP
  rw [eq_comm, sub_eq_zero] at hCP
  rw [hCP]
  abel

/-- **The Cauchy–Pompeiu formula for `D^{k+1}` on an annulus**:
`f(x) = ∑_{j ≤ k} (−1)ʲ (flux₂ − flux₁)(g_{j+1}(· − x), Dʲf) + (−1)^{k+1} ∫ g_{k+1}(y − x) D^{k+1}f(y) dy`. -/
theorem ckCoords_eq_sum_ckBallFlux_sub_add_annulus (k : ℕ) {c x : EuclideanPoint (n + 1)}
    {R₁ R₂ : ℝ} (h1 : 0 < R₁) (hx : x ∈ euclideanAnnulus c R₁ R₂)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedAnnulus c R₁ R₂ ⊆ U)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) U) :
    𝔈 n (f x) = ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j •
        (ckBallFlux c R₂ (fun y => ckPolyFundamentalSolution n j (y - x)) (ckPointDirac^[j] f) -
          ckBallFlux c R₁ (fun y => ckPolyFundamentalSolution n j (y - x)) (ckPointDirac^[j] f)) +
      (-1 : ℝ) ^ (k + 1) • ∫ y in euclideanAnnulus c R₁ R₂,
        𝔈 n (ckPolyFundamentalSolution n k (y - x) * ckPointDirac^[k + 1] f y) := by
  induction k with
  | zero =>
    rw [ckCoords_eq_ckBallFlux_sub_annulus h1 hx hU hsub (by simpa using hf)]
    simp [ckPolyFundamentalSolution_zero, sub_eq_add_neg]
  | succ k ih =>
    have hh : ContDiffOn ℝ 1 (fun y => 𝔈 n (ckPointDirac^[k + 1] f y)) U :=
      contDiffOn_ckPointDirac_iterate (m := 1) (k + 1) hU
        (by rw [show 1 + (k + 1) = k + 1 + 1 by omega]; exact hf)
    rw [ih (hf.of_le (by exact_mod_cast Nat.le_succ _)),
      integral_annulus_ckPolyFundamentalSolution_sub_mul h1 hx hU hsub hh k,
      Finset.sum_range_succ _ (k + 1), Function.iterate_succ' ckPointDirac (k + 1)]
    rw [smul_sub, pow_succ (-1 : ℝ) (k + 1), mul_neg_one, neg_smul, sub_eq_add_neg, add_assoc]
    rfl

/-- **Cauchy's formula for (k)-monogenic functions on an annulus**: for `D^{k+1}f = 0` near the
closed annulus, `f(x) = ∑_{j ≤ k} (−1)ʲ (∫_{|y−c|=R₂} − ∫_{|y−c|=R₁}) g_{j+1}(y − x) dσ_y Dʲf(y)`. -/
theorem ckCoords_eq_sum_ckBallFlux_sub_annulus (k : ℕ) {c x : EuclideanPoint (n + 1)}
    {R₁ R₂ : ℝ} (h1 : 0 < R₁) (hx : x ∈ euclideanAnnulus c R₁ R₂)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedAnnulus c R₁ R₂ ⊆ U)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) U)
    (hD : EqOn (ckPointDirac^[k + 1] f) 0 U) :
    𝔈 n (f x) = ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j •
        (ckBallFlux c R₂ (fun y => ckPolyFundamentalSolution n j (y - x)) (ckPointDirac^[j] f) -
          ckBallFlux c R₁ (fun y => ckPolyFundamentalSolution n j (y - x)) (ckPointDirac^[j] f)) := by
  rw [ckCoords_eq_sum_ckBallFlux_sub_add_annulus k h1 hx hU hsub hf,
    setIntegral_congr_fun (isOpen_euclideanAnnulus c R₁ R₂).measurableSet (g := fun _ => 0)
      fun y hy => by simp [hD (hsub (euclideanAnnulus_subset c R₁ R₂ hy))]]
  simp

/-! ## A quaternion variable -/

local notation "ℍ" => Quaternion ℝ

/-- **Cauchy's formula on an annulus** for `f : ℝ⁴ → ℍ` left-`(k)`-monogenic, `k ≥ 1`, near the
closed annulus `R₁ ≤ |y − c| ≤ R₂`: for `R₁ < |x − c| < R₂`,
`f(x) = ∑_{j<k} (−1)ʲ (∫_{|y−c|=R₂} − ∫_{|y−c|=R₁}) g_{j+1}(y − x) dσ_y Dʲf(y)`. -/
theorem eq_sum_quaternionBallFlux_sub_annulus {k : ℕ} (hk : 0 < k) {c x : EuclideanPoint 4}
    {R₁ R₂ : ℝ} (h1 : 0 < R₁) (hx : x ∈ euclideanAnnulus c R₁ R₂) {f : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hsub : euclideanClosedAnnulus c R₁ R₂ ⊆ U)
    (hf : ContDiffOn ℝ k f U) (hD : EqOn (quaternionDirac^[k] f) 0 U) :
    f x = ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j •
      (quaternionBallFlux c R₂ (fun y => quaternionKernel (j + 1) (y - x)) (quaternionDirac^[j] f) -
        quaternionBallFlux c R₁ (fun y => quaternionKernel (j + 1) (y - x))
          (quaternionDirac^[j] f)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  apply quaternionCornerCoord_injective
  have h := ckCoords_eq_sum_ckBallFlux_sub_annulus m h1 hx hU hsub
    (contDiffOn_quaternionCornerCoord hf) (eqOn_ckPointDirac_iterate_quaternionCorner hD)
  simp only [ckPointDirac_iterate_quaternionCorner, ckBallFlux_quaternionCorner,
    quaternionCornerHom_ckPolyFundamentalSolution] at h
  rw [quaternionCornerCoord_apply, h, map_sum]
  simp only [map_smul, map_sub]

/-- **The decomposition behind Laurent's expansion** [Bra76b, proof of Theorem 3.1, p. 142]: for
`f` left-`(k)`-monogenic near the closed annulus `R₁ ≤ |y − c| ≤ R₂`, `0 < R₁`, there are `F₂`
left-`(k)`-monogenic in `|x − c| < R₂` and `F₁` left-`(k)`-monogenic in `|x − c| > R₁`, both smooth,
with `f = F₂ − F₁` in the open annulus: the Cauchy-type integrals of `f` over the two spheres. -/
theorem exists_quaternion_laurent_decomposition {k : ℕ} (hk : 0 < k) {c : EuclideanPoint 4}
    {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h12 : R₁ < R₂) {f : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hsub : euclideanClosedAnnulus c R₁ R₂ ⊆ U)
    (hf : ContDiffOn ℝ k f U) (hD : EqOn (quaternionDirac^[k] f) 0 U) :
    ∃ F₁ F₂ : EuclideanPoint 4 → ℍ,
      (ContDiffOn ℝ ∞ F₂ (euclideanBall c R₂) ∧ EqOn (quaternionDirac^[k] F₂) 0 (euclideanBall c R₂)) ∧
      (ContDiffOn ℝ ∞ F₁ {x | R₁ < euclideanNorm (x - c)} ∧
        EqOn (quaternionDirac^[k] F₁) 0 {x | R₁ < euclideanNorm (x - c)}) ∧
      EqOn f (fun x => F₂ x - F₁ x) (euclideanAnnulus c R₁ R₂) := by
  have hg : ContDiffOn ℝ (k - 1 : ℕ) f U := hf.of_le (by exact_mod_cast Nat.sub_le k 1)
  have hsph : ∀ R, R₁ ≤ R → R ≤ R₂ → ∀ u, euclideanNorm (u - c) = R → u ∈ U :=
    fun R hR1 hR2 u hu => hsub ⟨hu ▸ hR1, hu ▸ hR2⟩
  obtain ⟨h2s, h2D⟩ := quaternionCauchyTypeIntegral_dirac_spec (h1.trans h12) hU
    (hsph R₂ h12.le le_rfl) hg
  obtain ⟨h1s, h1D⟩ := quaternionCauchyTypeIntegral_dirac_spec h1 hU (hsph R₁ le_rfl h12.le) hg
  refine ⟨quaternionCauchyTypeIntegral k c R₁ fun j => quaternionDirac^[j] f,
    quaternionCauchyTypeIntegral k c R₂ fun j => quaternionDirac^[j] f,
    ⟨h2s.mono fun x hx => ne_of_lt hx, fun x hx => h2D (ne_of_lt hx)⟩,
    ⟨h1s.mono fun x hx => ne_of_gt hx, fun x hx => h1D (ne_of_gt hx)⟩, fun x hx => ?_⟩
  rw [eq_sum_quaternionBallFlux_sub_annulus hk h1 hx hU hsub hf hD]
  simp only [quaternionCauchyTypeIntegral, smul_sub, Finset.sum_sub_distrib]

end CliffordAnalysis

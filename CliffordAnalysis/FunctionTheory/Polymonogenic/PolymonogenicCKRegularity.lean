/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicCauchy
public import CliffordAnalysis.Harmonic.PolymonogenicRegularity

/-!
# Regularity, polyharmonicity and analyticity of (k)-monogenic functions

[Bra76a] for the CK operator `D = ∂₀ + ∑ eᵢ∂ᵢ` on `ℝ^{n+1}` and `Cl_{0,n}`-valued functions
(`ckPointDirac`, `FunctionTheory/Polymonogenic/PolymonogenicCauchy.lean`), `g_{k+1}` the fundamental solution of
`D^{k+1}` (`ckPolyFundamentalSolution n k`). The source works on `ℍ`, `n = 3`
(`FunctionTheory/Polymonogenic/PolymonogenicQuaternion.lean` reads these back there).

## Main results

* `ckPointDirac_ckFundamentalSolution`, `ckPointRightDirac_ckFundamentalSolution`,
  `ckPointDirac_ckPolyFundamentalSolution_succ`, `ckPointRightDirac_ckPolyFundamentalSolution_succ`
  — [Bra76a, §3 (ii)] off the origin, pointwise: `D g₁ = g₁ D = 0` and
  `D g_{k+2} = g_{k+2} D = g_{k+1}`.
* `ckPointDirac_iterate_ckAxisMonomial_smul_eq_zero` — [Bra76a, Lemma 7.1]:
  `D^{m+1}((x₀ᵐ/m!) h) = 0` for `h` smooth with `D h = 0`.
* `contDiffOn_of_ckPointDirac_iterate_eqOn_zero` — **[Bra76a, Corollary 4.1]**: a `Cᵏ` function
  with `Dᵏ f = 0` on an open set is smooth, `n ≥ 1`.
* `smoothLaplacian_iterate_ckToVector_eqOn_zero` — **[Bra76a, Theorem 1.1]**: for such `f`, smooth,
  `Δᵏ(Φ f) = 0`, `Δ` the Laplacian of `ℝ^{n+1}`.
* `analyticOnNhd_of_ckPointDirac_iterate_eqOn_zero` — **[Bra76a, Theorem 9.1 (i)]**: such `f` is
  real-analytic, `n ≥ 1`.

## The proofs

All go through `Φ = −e₀θ : Cl_{0,n} → Cl_{0,n+1}` (`ckToVector`), for which `D(Φ h) = θ(D h)`
(`smoothDirac_ckToVector`), `Φ(g₁)` is a multiple of the Cauchy kernel of `ℝ^{n+1}`, and on the
right `(Ψ h) D = θ̂(h D)` (`smoothRightDirac_ckRightToVector`).  Regularity: a `C¹` solution of
`D h = g` with `g` smooth is smooth, since `Φ h` is one for the Dirac operator of `ℝ^{n+1}`
(`cliffordSmoothOn_of_smoothDirac_eqOn`, `Harmonic/PolymonogenicRegularity.lean`); downwards from
`Dᵏ f = 0`, each `D^{k−j−1} f` is then smooth.  Polyharmonicity, by induction on `k`:
`Δ(Φ g) = −D(D(Φ g)) = −D(e₀ Φ(D g))` with `θ = e₀Φ`, and `Δᵏ` commutes with `D` and with left
multiplication by `e₀`.  Analyticity: `Δᵏ(Φ f) = 0` is `D^{2k}(Φ f) = 0`, and `(2k)`-monogenic
functions on `ℝ^{n+1}` are analytic (`analyticOnNhd_cliffordCoordinates_of_smoothDirac_iterate`).

The paper's own statements: `Literature/Brackx1976KMonogenic.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-! ## `Φ` in coordinates -/

/-- A left inverse of `Φ` in coordinates. -/
def ckToVectorCoordInv (n : ℕ) :
    EuclideanCliffordCoordinates (n + 1) →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap
    (((𝔈 n).toLinearMap.comp
      (LinearMap.exists_leftInverse_of_injective (ckToVector n)
        (LinearMap.ker_eq_bot.mpr ckToVector_injective)).choose).comp
      (𝔈 (n + 1)).symm.toLinearMap)

/-- `ckToVectorCoordInv` undoes `Φ`. -/
theorem ckToVectorCoordInv_apply (a : EuclideanCliffordAlgebra n) :
    ckToVectorCoordInv n (𝔈 (n + 1) (ckToVector n a)) = 𝔈 n a := by
  have h := LinearMap.congr_fun (LinearMap.exists_leftInverse_of_injective (ckToVector n)
    (LinearMap.ker_eq_bot.mpr ckToVector_injective)).choose_spec a
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
  simp [ckToVectorCoordInv, h]

/-- Smoothness comes back through `Φ`. -/
theorem contDiffOn_of_ckToVector {m : WithTop ℕ∞} {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint (n + 1))}
    (hf : ContDiffOn ℝ m (cliffordCoordinates fun y => ckToVector n (f y)) U) :
    ContDiffOn ℝ m (fun y => 𝔈 n (f y)) U :=
  ((ckToVectorCoordInv n).contDiff.comp_contDiffOn hf).congr fun y _ => by
    simp [cliffordCoordinates_apply, ckToVectorCoordInv_apply]

/-! ## The kernels off the origin -/

/-- The coordinates of `g₁` are differentiable off the origin: `Φ(g₁)` is a multiple of the
Cauchy kernel of `ℝ^{n+1}`. -/
theorem differentiableAt_ckFundamentalSolution {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun y => 𝔈 n (ckFundamentalSolution n y)) x := by
  have heq : (fun y => 𝔈 n (ckFundamentalSolution n y)) = fun y =>
      ckToVectorCoordInv n ((-((sphereMeasure (n + 1)).real univ)⁻¹) •
        cliffordCoordinates (cauchyKernel (n + 1)) y) := by
    funext y
    rw [← ckToVectorCoordInv_apply, ckToVector_ckFundamentalSolution, map_smul]
    rfl
  rw [heq]
  have hK : DifferentiableAt ℝ (cliffordCoordinates (cauchyKernel (n + 1))) x :=
    ((cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel hx))).differentiableAt (by simp)
  exact (ckToVectorCoordInv n).differentiableAt.comp x
    (hK.const_smul (-((sphereMeasure (n + 1)).real univ)⁻¹))

/-- **`D g₁ = 0` off the origin**: `θ(D g₁) = D(Φ g₁)`, a multiple of `D E = 0`. -/
theorem ckPointDirac_ckFundamentalSolution {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) :
    ckPointDirac (ckFundamentalSolution n) x = 0 := by
  have hK : DifferentiableAt ℝ (cliffordCoordinates (cauchyKernel (n + 1))) x :=
    ((cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel hx))).differentiableAt (by simp)
  apply ckVectorAlgHom_injective
  rw [← smoothDirac_ckToVector (differentiableAt_ckFundamentalSolution hx), map_zero]
  simp only [ckToVector_ckFundamentalSolution]
  rw [smoothDirac_const_smul_apply hK, smoothDirac_cauchyKernel hx, smul_zero]

/-- `(Ψ f) D = θ̂(f D)`, pointwise. -/
theorem smoothRightDirac_ckRightToVector {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint (n + 1)} (hf : DifferentiableAt ℝ (fun y => 𝔈 n (f y)) x) :
    smoothRightDirac (fun y => ckRightToVector n (f y)) x =
      ckVectorInvolute n (ckPointRightDirac f x) := by
  simp only [smoothRightDirac, Fin.sum_univ_succ, smoothPartial_ckLinearMap _ _ hf,
    ckPointRightDirac, map_add, map_sum, ckRightToVector_mul_gen, ← ckAxisGen_eq,
    ckRightToVector_mul_ckAxisGen]

/-- **`g₁ D = 0` off the origin**. -/
theorem ckPointRightDirac_ckFundamentalSolution {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) :
    ckPointRightDirac (ckFundamentalSolution n) x = 0 := by
  have hK : DifferentiableAt ℝ (cliffordCoordinates (cauchyKernel (n + 1))) x :=
    ((cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel hx))).differentiableAt (by simp)
  have hinj : Function.Injective (ckVectorInvolute n) := fun a b h =>
    CliffordAlgebra.involute_involutive.injective (ckVectorAlgHom_injective h)
  apply hinj
  rw [← smoothRightDirac_ckRightToVector (differentiableAt_ckFundamentalSolution hx), map_zero]
  simp only [ckRightToVector_ckFundamentalSolution]
  have hc : ∀ c : ℝ, smoothRightDirac (fun y => c • cauchyKernel (n + 1) y) x =
      c • smoothRightDirac (cauchyKernel (n + 1)) x := fun c => by
    simp only [smoothRightDirac, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (fun y => c • cauchyKernel (n + 1) y) = fun y =>
        (c • LinearMap.id : EuclideanCliffordAlgebra (n + 1) →ₗ[ℝ] _) (cauchyKernel (n + 1) y)
      from rfl, smoothPartial_comp_linearMap_apply i _ hK]
    simp
  rw [hc, (smoothRightMonogenicOnNhd_cauchyKernel x hx).2, smul_zero]

/-- The coordinates of `g_{k+1}` are differentiable off the origin. -/
theorem differentiableAt_ckPolyFundamentalSolution (k : ℕ) {x : EuclideanPoint (n + 1)}
    (hx : x ≠ 0) : DifferentiableAt ℝ (fun y => 𝔈 n (ckPolyFundamentalSolution n k y)) x := by
  simp only [ckPolyFundamentalSolution, map_smul]
  exact ((contDiff_ckAxisMonomial k).differentiable (by simp) x).smul
    (differentiableAt_ckFundamentalSolution hx)

/-- **`D g_{k+2} = g_{k+1}` off the origin** [Bra76a, §3 (ii)], pointwise. -/
theorem ckPointDirac_ckPolyFundamentalSolution_succ (k : ℕ) {x : EuclideanPoint (n + 1)}
    (hx : x ≠ 0) :
    ckPointDirac (ckPolyFundamentalSolution n (k + 1)) x = ckPolyFundamentalSolution n k x := by
  have h := ckPointDirac_ckAxisMonomial_smul k 0 (differentiableAt_ckFundamentalSolution hx)
  simp only [sub_zero] at h
  rw [show ckPolyFundamentalSolution n (k + 1) =
      fun z => ckAxisMonomial (k + 1) z • ckFundamentalSolution n z from rfl, h,
    ckPointDirac_ckFundamentalSolution hx, smul_zero, add_zero]
  rfl

/-- **`g_{k+2} D = g_{k+1}` off the origin**. -/
theorem ckPointRightDirac_ckPolyFundamentalSolution_succ (k : ℕ) {x : EuclideanPoint (n + 1)}
    (hx : x ≠ 0) :
    ckPointRightDirac (ckPolyFundamentalSolution n (k + 1)) x = ckPolyFundamentalSolution n k x := by
  have h := ckPointRightDirac_ckAxisMonomial_smul k 0 (differentiableAt_ckFundamentalSolution hx)
  simp only [sub_zero] at h
  rw [show ckPolyFundamentalSolution n (k + 1) =
      fun z => ckAxisMonomial (k + 1) z • ckFundamentalSolution n z from rfl, h,
    ckPointRightDirac_ckFundamentalSolution hx, smul_zero, add_zero]
  rfl

/-- **`D g₁ = 0` off the origin**, `g₁` as `ckPolyFundamentalSolution n 0`. -/
theorem ckPointDirac_ckPolyFundamentalSolution_zero {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) :
    ckPointDirac (ckPolyFundamentalSolution n 0) x = 0 := by
  rw [ckPolyFundamentalSolution_zero, ckPointDirac_ckFundamentalSolution hx]

/-- **[Bra76a, Lemma 7.1]** in `Cl_{0,n}`: for `h` smooth with `D h = 0`,
`D^{m+1}((x₀ᵐ/m!) h) = 0`. -/
theorem ckPointDirac_iterate_ckAxisMonomial_smul_eq_zero (m : ℕ)
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : ContDiff ℝ ∞ (fun y => 𝔈 n (h y))) (hD : ∀ y, ckPointDirac h y = 0) :
    ckPointDirac^[m + 1] (fun y => ckAxisMonomial m y • h y) = 0 := by
  have hd : ∀ y, DifferentiableAt ℝ (fun y => 𝔈 n (h y)) y := fun y =>
    hh.differentiable (by simp) y
  have hD0 : ckPointDirac h = 0 := funext hD
  induction m with
  | zero =>
    simp only [zero_add, Function.iterate_one, ckAxisMonomial_zero, one_smul]
    exact hD0
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have h1 : ckPointDirac (fun y => ckAxisMonomial (m + 1) y • h y) =
        fun y => ckAxisMonomial m y • h y := by
      funext y
      have := ckPointDirac_ckAxisMonomial_smul m 0 (hd y)
      simp only [sub_zero] at this
      rw [this, hD y, smul_zero, add_zero]
    rw [h1, ih]

/-! ## Regularity -/

/-- **A `C¹` solution of `D h = g` with `g` smooth is smooth**, for the CK operator on
`ℝ^{n+1}`, `n ≥ 1`: `D(Φ h) = θ(D h) = θ g`, and `C¹` solutions of `D` on `ℝ^{n+1}` with smooth
right-hand side are smooth (`cliffordSmoothOn_of_smoothDirac_eqOn`). -/
theorem contDiffOn_of_ckPointDirac_eqOn (hn : 1 ≤ n) {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) {h g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : ContDiffOn ℝ 1 (fun y => 𝔈 n (h y)) U) (hg : ContDiffOn ℝ ∞ (fun y => 𝔈 n (g y)) U)
    (hD : EqOn (ckPointDirac h) g U) : ContDiffOn ℝ ∞ (fun y => 𝔈 n (h y)) U := by
  have hH : CliffordContDiffOn 1 (fun y => ckToVector n (h y)) U :=
    cliffordContDiffOn_ckLinearMap _ hh
  have hθg : CliffordSmoothOn (fun y => ckVectorAlgHom n (g y)) U := by
    have hc : cliffordCoordinates (fun y => ckVectorAlgHom n (g y)) =
        fun y => ckCoordinateMap (ckVectorAlgHom n).toLinearMap (𝔈 n (g y)) := by
      funext y; simp [cliffordCoordinates_apply]
    rw [cliffordSmoothOn_iff, hc]
    exact (ckCoordinateMap _).contDiff.comp_contDiffOn hg
  have hDH : EqOn (smoothDirac (fun y => ckToVector n (h y))) (fun y => ckVectorAlgHom n (g y)) U :=
    fun y hy => by
      rw [smoothDirac_ckToVector ((hh.differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds hy)), hD hy]
  exact contDiffOn_of_ckToVector
    (cliffordSmoothOn_of_smoothDirac_eqOn (by omega) hU hH hθg hDH)

/-- **Regularity of (k)-monogenic functions** for the CK operator, `n ≥ 1` [Bra76a, Corollary 4.1]:
a `Cᵏ` function with `Dᵏ f = 0` on `U` open is smooth there.  Downwards, `D^{k−j−1} f` is `C¹`
with `D` of it `D^{k−j} f`, smooth by induction. -/
theorem contDiffOn_of_ckPointDirac_iterate_eqOn_zero (hn : 1 ≤ n) {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) {k : ℕ} {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ k (fun y => 𝔈 n (f y)) U) (hD : EqOn (ckPointDirac^[k] f) 0 U) :
    ContDiffOn ℝ ∞ (fun y => 𝔈 n (f y)) U := by
  have key : ∀ j ≤ k, ContDiffOn ℝ ∞ (fun y => 𝔈 n ((ckPointDirac^[k - j] f) y)) U := by
    intro j
    induction j with
    | zero =>
      intro _
      exact (contDiffOn_const (c := (0 : EuclideanCliffordCoordinates n))).congr fun y hy => by
        simp [hD hy]
    | succ j ih =>
      intro hj
      have hreg : ContDiffOn ℝ 1 (fun y => 𝔈 n ((ckPointDirac^[k - (j + 1)] f) y)) U :=
        contDiffOn_ckPointDirac_iterate (m := 1) _ hU
          (hf.of_le (by exact_mod_cast (show 1 + (k - (j + 1)) ≤ k by omega)))
      refine contDiffOn_of_ckPointDirac_eqOn hn hU hreg (ih (by omega)) fun y _ => ?_
      rw [← Function.iterate_succ_apply' ckPointDirac, show (k - (j + 1)).succ = k - j by omega]
  simpa using key k le_rfl

/-- `D` preserves smoothness on an open set. -/
theorem contDiffOn_ckPointDirac_of_smooth {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ ∞ (fun y => 𝔈 n (f y)) U) :
    ContDiffOn ℝ ∞ (fun y => 𝔈 n (ckPointDirac f y)) U :=
  contDiffOn_infty.2 fun m => contDiffOn_ckPointDirac hU (hf.of_le (by exact_mod_cast le_top))

/-! ## Polyharmonicity -/

/-- `θ(a) = e₀ Φ(a)`. -/
theorem ckVectorAlgHom_eq_ckAxisGen_mul_ckToVector (a : EuclideanCliffordAlgebra n) :
    ckVectorAlgHom n a = ckAxisGen n * ckToVector n a := by
  rw [ckToVector_apply, mul_neg, ← mul_assoc, ckAxisGen_mul_self, neg_one_mul, neg_neg]

/-- **(k)-monogenic functions are polyharmonic** [Bra76a, Theorem 1.1], read through `Φ`: for
`g` smooth on `U` open with `Dᵏ g = 0` there, `Δᵏ(Φ g) = 0` on `U`, `Δ` the Laplacian of
`ℝ^{n+1}`.  By induction: `Δ(Φ g) = −D(D(Φ g)) = −D(θ(D g)) = −D(e₀ Φ(D g))`, and `Δᵏ` commutes with
`D` and with left multiplication by `e₀`. -/
theorem smoothLaplacian_iterate_ckToVector_eqOn_zero {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) {k : ℕ} {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : ContDiffOn ℝ ∞ (fun y => 𝔈 n (g y)) U) (hD : EqOn (ckPointDirac^[k] g) 0 U) :
    EqOn (smoothLaplacian^[k] fun y => ckToVector n (g y)) 0 U := by
  induction k generalizing g with
  | zero => intro y hy; simp [show g y = 0 from hD hy]
  | succ k ih =>
    set h := ckPointDirac g
    have hhs : ContDiffOn ℝ ∞ (fun y => 𝔈 n (h y)) U := contDiffOn_ckPointDirac_of_smooth hU hg
    have hGs : CliffordSmoothOn (fun y => ckToVector n (g y)) U := by
      have hc : cliffordCoordinates (fun y => ckToVector n (g y)) =
          fun y => ckCoordinateMap (ckToVector n) (𝔈 n (g y)) := by
        funext y; simp [cliffordCoordinates_apply]
      rw [cliffordSmoothOn_iff, hc]
      exact (ckCoordinateMap _).contDiff.comp_contDiffOn hg
    have hHs : CliffordSmoothOn (fun y => ckToVector n (h y)) U := by
      have hc : cliffordCoordinates (fun y => ckToVector n (h y)) =
          fun y => ckCoordinateMap (ckToVector n) (𝔈 n (h y)) := by
        funext y; simp [cliffordCoordinates_apply]
      rw [cliffordSmoothOn_iff, hc]
      exact (ckCoordinateMap _).contDiff.comp_contDiffOn hhs
    set M : EuclideanCliffordAlgebra (n + 1) →ₗ[ℝ] EuclideanCliffordAlgebra (n + 1) :=
      LinearMap.mulLeft ℝ (ckAxisGen n)
    have hθ : (fun y => ckVectorAlgHom n (h y)) = fun y => M (ckToVector n (h y)) := by
      funext y; simp [M, ckVectorAlgHom_eq_ckAxisGen_mul_ckToVector]
    have hθs : CliffordSmoothOn (fun y => ckVectorAlgHom n (h y)) U := by
      rw [hθ]; exact hHs.comp_linearMap M
    -- `D(Φ g) = θ(D g)` and `Δ(Φ g) = −D(θ(D g))` on `U`
    have hDG : EqOn (smoothDirac fun y => ckToVector n (g y)) (fun y => ckVectorAlgHom n (h y)) U :=
      fun y hy => smoothDirac_ckToVector
        ((hg.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy))
    have hΔ : EqOn (smoothLaplacian fun y => ckToVector n (g y))
        (fun y => (-LinearMap.id : EuclideanCliffordAlgebra (n + 1) →ₗ[ℝ] _)
          (smoothDirac (fun y => ckVectorAlgHom n (h y)) y)) U := fun y hy => by
      have h2 := hGs.smoothDirac_smoothDirac_eqOn hU hy
      rw [smoothDirac_congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => hDG hz)] at h2
      simp [h2]
    intro y hy
    rw [Function.iterate_succ_apply, smoothLaplacian_iterate_eqOn_of_eqOn hU hΔ k hy,
      smoothLaplacian_iterate_comp_linearMap_eqOn _ hU (hθs.smoothDirac hU) k hy]
    show -(smoothLaplacian^[k] (smoothDirac fun y => ckVectorAlgHom n (h y)) y) = 0
    rw [smoothLaplacian_iterate_smoothDirac_eqOn hU hθs k hy]
    have hz : EqOn (smoothLaplacian^[k] fun y => ckVectorAlgHom n (h y)) 0 U := by
      intro z hz
      rw [hθ, smoothLaplacian_iterate_comp_linearMap_eqOn M hU hHs k hz]
      show M ((smoothLaplacian^[k] fun y => ckToVector n (h y)) z) = 0
      rw [ih hhs (fun w hw => by
          show (ckPointDirac^[k] (ckPointDirac g)) w = 0
          rw [← Function.iterate_succ_apply]; exact hD hw) hz]
      simp
    rw [smoothDirac_congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hy) hz),
      smoothDirac_zero]
    simp

/-! ## Analyticity -/

/-- **(k)-monogenic functions are real-analytic**, for the CK operator, `n ≥ 1`
[Bra76a, Theorem 9.1 (i)]: `Φ f` is polyharmonic in `ℝ^{n+1}`, so `D^{2k}(Φ f) = 0`, and
`(2k)`-monogenic functions of `ℝ^{n+1}` are analytic. -/
theorem analyticOnNhd_of_ckPointDirac_iterate_eqOn_zero (hn : 1 ≤ n)
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) {k : ℕ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ ∞ (fun y => 𝔈 n (f y)) U) (hD : EqOn (ckPointDirac^[k] f) 0 U) :
    AnalyticOnNhd ℝ (fun y => 𝔈 n (f y)) U := by
  have hFs : CliffordSmoothOn (fun y => ckToVector n (f y)) U := by
    have hc : cliffordCoordinates (fun y => ckToVector n (f y)) =
        fun y => ckCoordinateMap (ckToVector n) (𝔈 n (f y)) := by
      funext y; simp [cliffordCoordinates_apply]
    rw [cliffordSmoothOn_iff, hc]
    exact (ckCoordinateMap _).contDiff.comp_contDiffOn hf
  have hΔ := smoothLaplacian_iterate_ckToVector_eqOn_zero hU hf hD
  have hD2 := (smoothLaplacian_iterate_eqOn_zero_iff hU hFs k).1 fun y hy => hΔ hy
  have ha := analyticOnNhd_cliffordCoordinates_of_smoothDirac_iterate (by omega) hU hFs hD2
  intro y hy
  refine ((ckToVectorCoordInv n).analyticAt _).comp (ha y hy) |>.congr ?_
  exact Filter.Eventually.of_forall fun z => by
    simp [cliffordCoordinates_apply, ckToVectorCoordInv_apply]

end CliffordAnalysis

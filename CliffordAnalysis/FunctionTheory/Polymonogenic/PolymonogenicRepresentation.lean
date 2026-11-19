/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicCKRegularity

/-!
# Representation formulas for `D^{k+1}`

[DB79, §4] for the CK operator `D = ∂₀ + ∑ eᵢ∂ᵢ` on `ℝ^{n+1}` and `Cl_{0,n}`-valued functions:
a function `g` of class `C^{k+1}` with compact support is the convolution of the fundamental
solution `g_{k+1}` (`ckPolyFundamentalSolution n k`) with `D^{k+1}g`,
`g(x) = ∫ g_{k+1}(x − t) D^{k+1}g(t) dt` (`ckCoords_eq_integral_of_hasCompactSupport`), from the
Cauchy–Pompeiu formula for `D^{k+1}` on a ball containing the support, whose boundary terms vanish,
and the parity `g_{k+1}(−z) = (−1)^{k+1} g_{k+1}(z)` (`ckPolyFundamentalSolution_neg`). Applied to
`ψf`, `ψ` a cutoff equal to `1` near `x`, it represents any `f ∈ C_{k+1}(Ω)` at `x`
([DB79, Theorem 4.1], `ckCoords_eq_integral_smul_cutoff`).

Regularity at infinity [DB79, Definition 3.2] is read on the extensions `ψf` of `f`, `ψ` smooth,
vanishing near the compact complement of `Ω` and equal to `1` off a compact set
(`IsCKRegularAtInfinity`): `ψf = g_{k+1} ∗ D^{k+1}(ψf)`. On all of `ℝ^{n+1}` only `0` is regular at
infinity ([DB79, §3, Remark], `eq_zero_of_isCKRegularAtInfinity_univ`), and a regular `f` is the
convolution off a compact set ([DB79, Theorem 4.2], `IsCKRegularAtInfinity.ckCoords_eq_integral`).

The paper's own statements: `Literature/DelangheBrackx1979RegularAtInfinity.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-! ## The parity of `g_{k+1}` -/

theorem ckFundamentalSolution_neg (z : EuclideanPoint (n + 1)) :
    ckFundamentalSolution n (-z) = -ckFundamentalSolution n z := by
  apply ckToVector_injective
  rw [map_neg, ckToVector_ckFundamentalSolution, ckToVector_ckFundamentalSolution, cauchyKernel_neg,
    smul_neg]

/-- **`g_{k+1}(−z) = (−1)^{k+1} g_{k+1}(z)`**. -/
theorem ckPolyFundamentalSolution_neg (k : ℕ) (z : EuclideanPoint (n + 1)) :
    ckPolyFundamentalSolution n k (-z) = (-1 : ℝ) ^ (k + 1) • ckPolyFundamentalSolution n k z := by
  simp only [ckPolyFundamentalSolution, ckAxisMonomial, ckFundamentalSolution_neg, Pi.neg_apply,
    smul_neg, smul_smul]
  rw [← neg_smul]
  congr 1
  rw [neg_pow]
  ring

/-! ## The kernels off the origin -/

/-- `g₁` is smooth off the origin: `Φ(g₁)` is a multiple of the Cauchy kernel of `ℝ^{n+1}`. -/
theorem contDiffAt_ckFundamentalSolution {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => 𝔈 n (ckFundamentalSolution n y)) x := by
  have heq : (fun y => 𝔈 n (ckFundamentalSolution n y)) = fun y =>
      ckToVectorCoordInv n ((-((sphereMeasure (n + 1)).real univ)⁻¹) •
        cliffordCoordinates (cauchyKernel (n + 1)) y) := by
    funext y
    rw [← ckToVectorCoordInv_apply, ckToVector_ckFundamentalSolution, map_smul]
    rfl
  rw [heq]
  exact (ckToVectorCoordInv n).contDiff.contDiffAt.comp x
    ((cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel hx)).const_smul _)

/-- **`g_{k+1}` is smooth off the origin** [DB79, §3 (i)]. -/
theorem contDiffOn_ckPolyFundamentalSolution (k : ℕ) :
    ContDiffOn ℝ ∞ (fun y => 𝔈 n (ckPolyFundamentalSolution n k y)) {x | x ≠ 0} := fun x hx => by
  simp only [ckPolyFundamentalSolution, map_smul]
  exact ((contDiff_ckAxisMonomial k).contDiffAt.smul
    (contDiffAt_ckFundamentalSolution hx)).contDiffWithinAt

theorem ckPointDirac_eq_of_eventuallyEq {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint (n + 1)} (h : f =ᶠ[𝓝 x] g) : ckPointDirac f x = ckPointDirac g x := by
  have h' : (fun y => 𝔈 n (f y)) =ᶠ[𝓝 x] fun y => 𝔈 n (g y) := h.mono fun y hy => by simp only [hy]
  simp only [ckPointDirac, ckPartial, h'.fderiv_eq]

theorem ckPointRightDirac_eq_of_eventuallyEq
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {x : EuclideanPoint (n + 1)}
    (h : f =ᶠ[𝓝 x] g) : ckPointRightDirac f x = ckPointRightDirac g x := by
  have h' : (fun y => 𝔈 n (f y)) =ᶠ[𝓝 x] fun y => 𝔈 n (g y) := h.mono fun y hy => by simp only [hy]
  simp only [ckPointRightDirac, ckPartial, h'.fderiv_eq]

/-- **`Dʲ g_{k+j+1} = g_{k+1}` off the origin** [DB79, §3 (ii)]. -/
theorem ckPointDirac_iterate_ckPolyFundamentalSolution (j : ℕ) :
    ∀ (k : ℕ) {x : EuclideanPoint (n + 1)}, x ≠ 0 →
      (ckPointDirac^[j] (ckPolyFundamentalSolution n (k + j))) x =
        ckPolyFundamentalSolution n k x := by
  induction j with
  | zero => intro k x _; rfl
  | succ j ih =>
    intro k x hx
    rw [Function.iterate_succ_apply', show k + (j + 1) = k + 1 + j by omega,
      ckPointDirac_eq_of_eventuallyEq (g := ckPolyFundamentalSolution n (k + 1))
        (eventually_of_mem (isOpen_ne.mem_nhds hx) fun y hy => ih (k + 1) hy),
      ckPointDirac_ckPolyFundamentalSolution_succ k hx]

/-- **`g_{k+j+1} Dʲ = g_{k+1}` off the origin** [DB79, §3 (ii)]. -/
theorem ckPointRightDirac_iterate_ckPolyFundamentalSolution (j : ℕ) :
    ∀ (k : ℕ) {x : EuclideanPoint (n + 1)}, x ≠ 0 →
      (ckPointRightDirac^[j] (ckPolyFundamentalSolution n (k + j))) x =
        ckPolyFundamentalSolution n k x := by
  induction j with
  | zero => intro k x _; rfl
  | succ j ih =>
    intro k x hx
    rw [Function.iterate_succ_apply', show k + (j + 1) = k + 1 + j by omega,
      ckPointRightDirac_eq_of_eventuallyEq (g := ckPolyFundamentalSolution n (k + 1))
        (eventually_of_mem (isOpen_ne.mem_nhds hx) fun y hy => ih (k + 1) hy),
      ckPointRightDirac_ckPolyFundamentalSolution_succ k hx]

/-- **`D^{k+1} g_{k+1} = 0` off the origin** [DB79, §3 (ii)]. -/
theorem ckPointDirac_iterate_ckPolyFundamentalSolution_self (k : ℕ) {x : EuclideanPoint (n + 1)}
    (hx : x ≠ 0) : (ckPointDirac^[k + 1] (ckPolyFundamentalSolution n k)) x = 0 := by
  rw [Function.iterate_succ_apply', ckPointDirac_eq_of_eventuallyEq
    (g := ckPolyFundamentalSolution n 0) (eventually_of_mem (isOpen_ne.mem_nhds hx) fun y hy => by
      simpa using ckPointDirac_iterate_ckPolyFundamentalSolution k 0 hy),
    ckPointDirac_ckPolyFundamentalSolution_zero hx]

/-- **`g_{k+1} D^{k+1} = 0` off the origin** [DB79, §3 (ii)]. -/
theorem ckPointRightDirac_iterate_ckPolyFundamentalSolution_self (k : ℕ)
    {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) :
    (ckPointRightDirac^[k + 1] (ckPolyFundamentalSolution n k)) x = 0 := by
  rw [Function.iterate_succ_apply', ckPointRightDirac_eq_of_eventuallyEq
    (g := ckPolyFundamentalSolution n 0) (eventually_of_mem (isOpen_ne.mem_nhds hx) fun y hy => by
      simpa using ckPointRightDirac_iterate_ckPolyFundamentalSolution k 0 hy),
    ckPolyFundamentalSolution_zero, ckPointRightDirac_ckFundamentalSolution hx]

/-! ## Locality of `D` -/

/-- `Dʲ` of a function vanishing near `y` vanishes near `y`. -/
theorem ckPointDirac_iterate_eventuallyEq_zero (j : ℕ)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {y : EuclideanPoint (n + 1)}
    (hg : g =ᶠ[𝓝 y] 0) : ckPointDirac^[j] g =ᶠ[𝓝 y] 0 := by
  induction j with
  | zero => simpa using hg
  | succ j ih =>
    filter_upwards [ih.eventuallyEq_nhds] with z hz
    rw [Function.iterate_succ_apply']
    have h0 : (fun w => 𝔈 n ((ckPointDirac^[j] g) w)) =ᶠ[𝓝 z] fun _ => 0 :=
      hz.mono fun w hw => by simp [hw]
    simp only [ckPointDirac, ckPartial, h0.fderiv_eq]
    simp

theorem ckPointDirac_iterate_eq_zero_of_notMem_tsupport (j : ℕ)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {y : EuclideanPoint (n + 1)}
    (hy : y ∉ tsupport g) : (ckPointDirac^[j] g) y = 0 :=
  (ckPointDirac_iterate_eventuallyEq_zero j (notMem_tsupport_iff_eventuallyEq.1 hy)).eq_of_nhds

/-! ## The representation of a compactly supported function -/

/-- **`g = g_{k+1} ∗ D^{k+1}g`** for `g` of class `C^{k+1}` with compact support:
`g(x) = ∫ g_{k+1}(x − t) D^{k+1}g(t) dt`. -/
theorem ckCoords_eq_integral_of_hasCompactSupport (k : ℕ)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : ContDiff ℝ (k + 1 : ℕ) (fun y => 𝔈 n (g y))) (hgc : HasCompactSupport g)
    (x : EuclideanPoint (n + 1)) :
    𝔈 n (g x) = ∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) * ckPointDirac^[k + 1] g t) := by
  obtain ⟨B, hB⟩ := hgc.isCompact.exists_bound_of_continuousOn
    (f := fun y => euclideanNorm (y - x))
    ((continuous_euclideanNorm.comp (continuous_id.sub continuous_const)).continuousOn)
  set R : ℝ := max B 0 + 1
  have hR : 0 < R := by positivity
  have hsupp : ∀ y, R ≤ euclideanNorm (y - x) → y ∉ tsupport g := fun y hy hmem => by
    have := hB y hmem
    rw [Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg _)] at this
    linarith [le_max_left B 0]
  have hx : x ∈ euclideanBall x R := by
    show euclideanNorm (x - x) < R
    rw [sub_self, show (0 : EuclideanPoint (n + 1)) = 𝔢 0 from (map_zero _).symm,
      euclideanNorm_euclideanSpaceEquiv, norm_zero]
    exact hR
  rw [ckCoords_eq_sum_ckBallFlux_add k hx isOpen_univ (subset_univ _) hg.contDiffOn]
  have hflux : ∀ j, ckBallFlux x R (fun y => ckPolyFundamentalSolution n j (y - x))
      (ckPointDirac^[j] g) = 0 := fun j => by
    refine integral_eq_zero_of_ae (.of_forall fun u => ?_)
    have hu : euclideanNorm (x + R • 𝔢 u - x) = R := by
      rw [add_sub_cancel_left, ← map_smul, euclideanNorm_euclideanSpaceEquiv, norm_smul,
        Real.norm_eq_abs, abs_of_pos hR, norm_eq_of_mem_sphere u, mul_one]
    simp [ckPointDirac_iterate_eq_zero_of_notMem_tsupport j (hsupp _ hu.ge)]
  simp only [hflux, smul_zero, Finset.sum_const_zero, zero_add]
  rw [← integral_smul, setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_]
  · refine integral_congr_ae (.of_forall fun t => ?_)
    simp only
    rw [show x - t = -(t - x) by abel, ckPolyFundamentalSolution_neg, smul_mul_assoc, map_smul]
  · rw [ckPointDirac_iterate_eq_zero_of_notMem_tsupport (k + 1)
      (hsupp t (not_lt.1 fun h => ht h)), mul_zero, map_zero, smul_zero]

/-- `ψf` is of class `C^{k+1}` on `ℝ^{n+1}` for `f ∈ C_{k+1}(Ω)` and `ψ` smooth with
`tsupport ψ ⊆ Ω`: `ClassicalAnalysis.contDiff_smul_of_tsupport_subset` in the coordinates. -/
@[deprecated "use `ClassicalAnalysis.contDiff_smul_of_tsupport_subset`" (since := "2026-11-18")]
theorem contDiff_smul_of_tsupport_subset {m : ℕ} {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ m (fun y => 𝔈 n (f y)) Ω) {ψ : EuclideanPoint (n + 1) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψΩ : tsupport ψ ⊆ Ω) :
    ContDiff ℝ m (fun y => 𝔈 n (ψ y • f y)) := by
  simpa only [map_smul] using ClassicalAnalysis.contDiff_smul_of_tsupport_subset hΩ
    (hψ.of_le (by exact_mod_cast le_top)) hψΩ hf

/-- **[DB79, Theorem 4.1]**, the representation formula on a compact set: for `f ∈ C_{k+1}(Ω)` and
`ψ` smooth with compact support in `Ω`, `ψ(x) = 1`, `f(x) = ∫ g_{k+1}(x − t) D^{k+1}(ψf)(t) dt`. -/
theorem ckCoords_eq_integral_smul_cutoff (k : ℕ) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) Ω) {ψ : EuclideanPoint (n + 1) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    {x : EuclideanPoint (n + 1)} (hx : ψ x = 1) :
    𝔈 n (f x) = ∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) *
      ckPointDirac^[k + 1] (fun y => ψ y • f y) t) := by
  have hψf : ContDiff ℝ (k + 1 : ℕ) fun y => 𝔈 n (ψ y • f y) := by
    simpa only [map_smul] using ClassicalAnalysis.contDiff_smul_of_tsupport_subset hΩ
      (hψ.of_le (by exact_mod_cast le_top)) hψΩ hf
  rw [← ckCoords_eq_integral_of_hasCompactSupport k hψf hψc.smul_right x, hx, one_smul]

/-! ## Regularity at infinity -/

/-- **Regularity at infinity with respect to `g_{k+1}`** [DB79, Definition 3.2 (i)], read on the
smooth extensions: `f`, given on `Ω` with compact complement, is regular at infinity iff
`ψf = g_{k+1} ∗ D^{k+1}(ψf)` for every smooth `ψ` vanishing near `∁Ω` and equal to `1` off a
compact set. -/
def IsCKRegularAtInfinity (k : ℕ) (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (Ω : Set (EuclideanPoint (n + 1))) : Prop :=
  ∀ ψ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ω →
    HasCompactSupport (fun y => 1 - ψ y) → ∀ x, 𝔈 n (ψ x • f x) =
      ∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) * ckPointDirac^[k + 1] (fun y => ψ y • f y) t)

/-- **[DB79, Theorem 4.2]**, the representation formula outside a compact set: for `f` regular at
infinity and `ψ` smooth, vanishing near `∁Ω` and equal to `1` off a compact set,
`f(x) = ∫ g_{k+1}(x − t) D^{k+1}(ψf)(t) dt` wherever `ψ(x) = 1`. -/
theorem IsCKRegularAtInfinity.ckCoords_eq_integral {k : ℕ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint (n + 1))}
    (hf : IsCKRegularAtInfinity k f Ω) {ψ : EuclideanPoint (n + 1) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψΩ : tsupport ψ ⊆ Ω) (hψc : HasCompactSupport (fun y => 1 - ψ y))
    {x : EuclideanPoint (n + 1)} (hx : ψ x = 1) :
    𝔈 n (f x) = ∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) *
      ckPointDirac^[k + 1] (fun y => ψ y • f y) t) := by
  rw [← hf ψ hψ hψΩ hψc x, hx, one_smul]

/-- **[DB79, §3, Remark]**: the only left `(k+1)`-monogenic function in `ℝ^{n+1}` regular at
infinity is `0`. -/
theorem eq_zero_of_isCKRegularAtInfinity_univ {k : ℕ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hD : ∀ x, (ckPointDirac^[k + 1] f) x = 0) (hf : IsCKRegularAtInfinity k f univ) : f = 0 := by
  funext x
  have h := hf (fun _ => 1) contDiff_const (subset_univ _) (by simp [HasCompactSupport]) x
  simp only [one_smul] at h
  simp only [hD, mul_zero, map_zero, integral_zero] at h
  exact (𝔈 n).injective (by rw [h, Pi.zero_apply, map_zero])

end CliffordAnalysis

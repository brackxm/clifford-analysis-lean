/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.PolyharmonicTaylor
public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionFueterMonogenic

/-!
# The second Taylor expansion on the whole ball

A left-`(k)`-monogenic `f : ℝ⁴ → ℍ` on an open `U` is the sum of its Taylor series, and so of its
second Taylor expansion [Bra76a, Theorem 9.1 (ii)], on every Euclidean ball `B(a, R) ⊆ U`
(`hasSum_taylor_of_euclideanBall_subset`, `hasSum_fueterSeries_of_euclideanBall_subset`).

## The argument

Through the corner `ℍ ⊂ Cl_{0,3}` and `Φ : Cl_{0,3} → Cl_{0,4}`, `y ↦ Φ(σ(f(a + y)))` is smooth with
`Δᵏ = 0` on `B(0, R)` (`smoothLaplacian_iterate_ckToVector_eqOn_zero`), so its Taylor series
converges on `B(0, R)` (`hasSum_iteratedFDeriv_of_smoothLaplacian_iterate`); the left inverses of
`σ` and `Φ` in coordinates bring the series back to `f`, and Fueter's formula regroups it
(`hasSum_fueterSeries_of_hasSum_taylor`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ
local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-- `q ↦ Φ(σ(q))` in coordinates. -/
def quaternionToVectorCoord : ℍ →L[ℝ] EuclideanCliffordCoordinates 4 :=
  LinearMap.toContinuousLinearMap ((𝔈 4).toLinearMap ∘ₗ ckToVector 3 ∘ₗ quaternionCorner)

theorem quaternionToVectorCoord_apply (q : ℍ) :
    quaternionToVectorCoord q = 𝔈 4 (ckToVector 3 (quaternionCorner q)) := rfl

/-- A left inverse of `quaternionToVectorCoord`. -/
def quaternionToVectorCoordInv : EuclideanCliffordCoordinates 4 →L[ℝ] ℍ :=
  quaternionCornerCoordInv.comp (ckToVectorCoordInv 3)

theorem quaternionToVectorCoordInv_apply (q : ℍ) :
    quaternionToVectorCoordInv (quaternionToVectorCoord q) = q := by
  simp only [quaternionToVectorCoordInv, ContinuousLinearMap.comp_apply,
    quaternionToVectorCoord_apply]
  rw [ckToVectorCoordInv_apply, ← quaternionCornerCoord_apply, quaternionCornerCoordInv_apply]

set_option maxRecDepth 8000 in
/-- **The Taylor series of a left-`(k)`-monogenic function converges on every Euclidean ball in its
domain**: `f(x) = ∑ₙ Dⁿf(a)(x − a, …, x − a)/n!` for `|x − a| < R`, `B(a, R) ⊆ U`. -/
theorem hasSum_taylor_of_euclideanBall_subset {k : ℕ} {f : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hf : ContDiffOn ℝ k f U)
    (hD : EqOn (quaternionDirac^[k] f) 0 U) {a : EuclideanPoint 4} {R : ℝ}
    (hB : euclideanBall a R ⊆ U) {x : EuclideanPoint 4} (hx : x ∈ euclideanBall a R) :
    HasSum (fun n => (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f a fun _ => x - a) (f x) := by
  have hR : 0 < R := lt_of_le_of_lt (euclideanNorm_nonneg _) hx
  have hs : ContDiffOn ℝ ∞ f U := contDiffOn_of_quaternionDirac_iterate_eqOn_zero hU hf hD
  set B := euclideanBall (0 : EuclideanPoint 4) R
  have hBo : IsOpen B := isOpen_euclideanBall 0 R
  have hmem : ∀ y ∈ B, y + a ∈ U := fun y hy => hB (by
    change euclideanNorm (y + a - a) < R
    simpa [B, euclideanBall] using hy)
  set fa : EuclideanPoint 4 → ℍ := fun y => f (y + a)
  have hfa : ContDiffOn ℝ ∞ fa B :=
    hs.comp (contDiff_id.add contDiff_const).contDiffOn fun y hy => hmem y hy
  have hDa : EqOn (quaternionDirac^[k] fa) 0 B := fun y hy => by
    have h := quaternionDirac_iterate_comp_sub (-a) f k
    simp only [sub_neg_eq_add] at h
    change (quaternionDirac^[k] fun x => f (x + a)) y = 0
    rw [h]
    exact hD (hmem y hy)
  set G : EuclideanPoint 4 → EuclideanCliffordAlgebra 4 := fun y => ckToVector 3 (quaternionCorner (fa y))
  have hGc : cliffordCoordinates G = fun y => quaternionToVectorCoord (fa y) := rfl
  have hG : CliffordSmoothOn G B := by
    change ContDiffOn ℝ ∞ (cliffordCoordinates G) B
    rw [hGc]
    exact quaternionToVectorCoord.contDiff.comp_contDiffOn hfa
  have hΔ : ∀ y ∈ B, (smoothLaplacian^[k] G) y = 0 := fun y hy =>
    smoothLaplacian_iterate_ckToVector_eqOn_zero (n := 3) hBo
      (quaternionCornerCoord.contDiff.comp_contDiffOn hfa) (eqOn_ckPointDirac_iterate_quaternionCorner hDa) hy
  have hxa : euclideanNorm (x - a) < R := hx
  have h0B : (0 : EuclideanPoint 4) ∈ B := by
    change euclideanNorm (0 - 0) < R
    rw [sub_zero, show (0 : EuclideanPoint 4) = euclideanSpaceEquiv 4 0 from (map_zero _).symm,
      euclideanNorm_euclideanSpaceEquiv, norm_zero]
    exact hR
  have hT := hasSum_iteratedFDeriv_of_smoothLaplacian_iterate (by norm_num) hR hG hΔ hxa
  have h1 := hT.mapL quaternionToVectorCoordInv
  rw [hGc] at h1
  simp only [quaternionToVectorCoordInv_apply, fa, sub_add_cancel] at h1
  refine h1.congr_fun fun n => ?_
  rw [map_smul]
  congr 1
  have hc : ContDiffAt ℝ n (fun y => quaternionToVectorCoord (fa y)) 0 :=
    ((quaternionToVectorCoord.contDiff.comp_contDiffOn hfa).contDiffAt
      (hBo.mem_nhds h0B)).of_le (by exact_mod_cast le_top)
  have h2 := quaternionToVectorCoordInv.iteratedFDeriv_comp_left hc (le_refl (n : WithTop ℕ∞))
  have h3 : (quaternionToVectorCoordInv ∘ fun y => quaternionToVectorCoord (fa y)) = fa :=
    funext fun y => quaternionToVectorCoordInv_apply _
  rw [h3] at h2
  rw [show (iteratedFDeriv ℝ n f a fun _ => x - a) = iteratedFDeriv ℝ n fa 0 fun _ => x - a by
    simp only [fa]
    rw [iteratedFDeriv_comp_add_right, zero_add], h2]
  rfl

/-- **The second Taylor expansion on the whole ball** [Bra76a, Theorem 9.1 (ii)]: for `f`
left-`(k)`-monogenic on `U` open and `B(a, R) ⊆ U`, at every `x ∈ B(a, R)`,
`f(x) = ∑ₙ ∑_{m < min(k, n+1)} ∑_s ((x₀ − a₀)ᵐ/m!)(1/(n−m)!) z_s(x − a) ∂_s Dᵐf(a)`. -/
theorem hasSum_fueterSeries_of_euclideanBall_subset {k : ℕ} {f : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hf : ContDiffOn ℝ k f U)
    (hD : EqOn (quaternionDirac^[k] f) 0 U) {a : EuclideanPoint 4} {R : ℝ}
    (hB : euclideanBall a R ⊆ U) {x : EuclideanPoint 4} (hx : x ∈ euclideanBall a R) :
    HasSum (fun n => ∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
      ((x 0 - a 0) ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) •
        (fueterProduct s (x - a) * quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m] f) a))
      (f x) := by
  have ha : a ∈ U := hB (by
    change euclideanNorm (a - a) < R
    rw [sub_self, show (0 : EuclideanPoint 4) = euclideanSpaceEquiv 4 0 from (map_zero _).symm,
      euclideanNorm_euclideanSpaceEquiv, norm_zero]
    exact lt_of_le_of_lt (euclideanNorm_nonneg _) hx)
  exact hasSum_fueterSeries_of_hasSum_taylor hU
    (analyticOnNhd_of_quaternionDirac_iterate_eqOn_zero hU hf hD) hD ha
    (hasSum_taylor_of_euclideanBall_subset hU hf hD hB hx)

/-- **The second Taylor expansion of an entire function** [Bra76b, Theorem 5.1]: a
left-`(k)`-entire `f` is its second Taylor series at `0` in all of `ℝ⁴`. -/
theorem hasSum_fueterSeries_of_entire {k : ℕ} {f : EuclideanPoint 4 → ℍ} (hf : ContDiff ℝ k f)
    (hD : ∀ x, (quaternionDirac^[k] f) x = 0) (x : EuclideanPoint 4) :
    HasSum (fun n => ∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
      (x 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) •
        (fueterProduct s x * quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m] f) 0))
      (f x) := by
  have hx : x ∈ euclideanBall (0 : EuclideanPoint 4) (euclideanNorm x + 1) := by
    change euclideanNorm (x - 0) < _
    rw [sub_zero]; linarith
  simpa only [sub_zero, Pi.zero_apply] using hasSum_fueterSeries_of_euclideanBall_subset isOpen_univ
    hf.contDiffOn (fun y _ => hD y) (subset_univ _) hx

/-- `B(0, (√2 − 1)R) ⊆ B(0, R)`, the ball of [Bra76b, Theorem 2.1 (ii)]. -/
theorem euclideanBall_sqrt_two_sub_one_subset {R : ℝ} (hR : 0 < R) :
    euclideanBall (0 : EuclideanPoint 4) ((Real.sqrt 2 - 1) * R) ⊆ euclideanBall 0 R :=
  fun _ hx => lt_of_lt_of_le hx (mul_le_of_le_one_left hR.le (by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]))

end CliffordAnalysis

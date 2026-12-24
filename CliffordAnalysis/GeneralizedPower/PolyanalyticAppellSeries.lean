/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.PolyanalyticFueterSce
public import CliffordAnalysis.GeneralizedPower.AppellHilbertModule

/-!
# The polyanalytic Fueter–Sce maps on series

[DDG23b, Theorems 7.12 and 7.16, pp. 29–31], `n = 2m + 1`. For a slice polyanalytic function
`f(x) = ∑_{k ≤ M} x̄ᵏ ∑ⱼ xʲ α_{k,j}` on the ball `|x| < R`, each inner series converging there:

* `polyFueterSceC_sum_sliceSeries` — `C_{M+1}(f) = ∑_k x₀ᵏ ∑_s P_s(x) β_{k,s}`, the
  Clifford–Appell polyanalytic polynomials `A_{k,s} = x₀ᵏ P_s` with `β_{k,s}` of (4.6)
  (`fueterSceCoeff`), on the ball (Theorem 7.12);
* `polyFueterSceTau_sum_sliceSeries` — `τ_{M+1}(f) = 2ᴹ M! ∑_s P_s(x) β_{M,s}` on the ball off the
  axis, where the global operator `V` acts (Theorem 7.16).

Both follow from the components of `f` (`eqOn_slicePolyComponent`, the iterates of `V`) and the
Fueter–Sce map on slice power series (`smoothCKLaplacian_iterate_sliceSeries_eq_fueterSceCoeff`).

See the reference key in `references.md`.
-/

@[expose] public section

open Finset Filter Topology Complex ComplexConjugate

open scoped Nat

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m M : ℕ} {R : ℝ}

/-- **[DDG23b, Theorem 7.12, (7.8), p. 29]**: on `|x| < R`,
`C_{M+1}(∑_k x̄ᵏ ∑ⱼ xʲ α_{k,j}) = ∑_k x₀ᵏ ∑_s P_s(x) β_{k,s}`. -/
theorem polyFueterSceC_sum_sliceSeries {α : Fin (M + 1) → ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hα : ∀ k, ∀ r, 0 ≤ r → r < R →
      Summable fun j => ‖euclideanCliffordCoordinateEquiv (2 * m + 1) (α k j)‖ * r ^ j)
    {p : ℝ × EuclideanPoint (2 * m + 1)} (hp : ckNorm p < R) :
    polyFueterSceC (Metric.ball 0 R) M m
        (fun q => ∑ k : Fin (M + 1), ckParavectorConj q ^ (k : ℕ) *
          sliceSeries 0 (α k) (ckParavector q)) p =
      ∑ k : Fin (M + 1), p.1 ^ (k : ℕ) • generalizedCKSeries 0 (fueterSceCoeff m (α k)) p := by
  have hΩ : IsOpen (axialSliceDomain (n := 2 * m + 1) (Metric.ball (0 : ℂ) R)) :=
    isOpen_axialSliceDomain Metric.isOpen_ball ball_symm
  have hpΩ := mem_axialSliceDomain_ball.2 hp
  refine sum_congr rfl fun k _ => ?_
  congr 1
  rw [smoothCKLaplacian_iterate_eqOn hΩ (eqOn_slicePolyComponent (Nat.succ_ne_zero _)
    Metric.isOpen_ball ball_symm (fun k => isSliceMonogenicOn_sliceSeries (hα k))
    (fun _ _ => rfl) k) m hpΩ, smoothCKLaplacian_iterate_sliceSeries_eq_fueterSceCoeff m (hα k) hp]

/-- **[DDG23b, Theorem 7.16, p. 31]**: on `|x| < R` off the axis,
`τ_{M+1}(∑_k x̄ᵏ ∑ⱼ xʲ α_{k,j}) = 2ᴹ M! ∑_s P_s(x) β_{M,s}`. -/
theorem polyFueterSceTau_sum_sliceSeries {α : Fin (M + 1) → ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hα : ∀ k, ∀ r, 0 ≤ r → r < R →
      Summable fun j => ‖euclideanCliffordCoordinateEquiv (2 * m + 1) (α k j)‖ * r ^ j)
    {p : ℝ × EuclideanPoint (2 * m + 1)} (hp : ckNorm p < R) (hp2 : p.2 ≠ 0) :
    polyFueterSceTau M m
        (fun q => ∑ k : Fin (M + 1), ckParavectorConj q ^ (k : ℕ) *
          sliceSeries 0 (α k) (ckParavector q)) p =
      ((2 ^ M * M.factorial : ℕ) : ℝ) • generalizedCKSeries 0 (fueterSceCoeff m (α (Fin.last M))) p := by
  have hR : 0 < R := (ckNorm_nonneg p).trans_lt hp
  have hD : IsOpen (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball
  have hx₀ : ((0 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) R := by simpa using hR
  set W := axialSliceDomain (n := 2 * m + 1) (Metric.ball (0 : ℂ) R) ∩ {q | q.2 ≠ 0}
  have hW : IsOpen W :=
    (isOpen_axialSliceDomain hD ball_symm).inter (isOpen_ne_fun continuous_snd continuous_const)
  have hpW : p ∈ W := ⟨mem_axialSliceDomain_ball.2 hp, hp2⟩
  have hV := eqOn_globalOperator_iterate_sum_ckParavectorConj_pow_mul hD
    (convex_ball _ _).isPreconnected ball_symm hx₀
    (fun k => isSliceMonogenicOn_sliceSeries (hα k))
  have hsm := contDiffOn_ckCoordinates_of_isSliceMonogenicOn hD (convex_ball _ _).isPreconnected
    ball_symm hx₀ (isSliceMonogenicOn_sliceSeries (hα (Fin.last M))) (firstUnitVector m)
  rw [polyFueterSceTau, smoothCKLaplacian_iterate_eqOn hW hV m hpW,
    eqOn_smoothCKLaplacian_iterate_const_smul hW (hsm.mono Set.inter_subset_left) _ m hpW]
  dsimp only
  rw [smoothCKLaplacian_iterate_sliceSeries_eq_fueterSceCoeff m (hα _) hp]

/-! ## Remark 7.17 on balls: the polyanalytic Fueter–Sce maps are onto -/

/-- The preimage coefficients `(k − n + 1)!/(γₙ k!) c_{k−n+1}` keep the radius of convergence. -/
theorem summable_fueterSceInvCoeff_mul_pow {c : ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖euclideanCliffordCoordinateEquiv (2 * m + 1) (c k)‖ * r ^ k) :
    ∀ r, 0 ≤ r → r < R →
      Summable fun k => ‖euclideanCliffordCoordinateEquiv (2 * m + 1) (fueterSceInvCoeff m c k)‖ * r ^ k := by
  intro r hr hrR
  refine (summable_nat_add_iff (2 * m)).1 (((hc r hr hrR).mul_left
    (|fueterSceConst m|⁻¹ * r ^ (2 * m))).of_nonneg_of_le (fun _ => by positivity) fun k => ?_)
  rw [fueterSceInvCoeff, ite_eq_left (by omega), Nat.add_sub_cancel, map_smul, norm_smul,
    Real.norm_eq_abs, abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k ! : ℝ)),
    abs_of_pos (by positivity : (0 : ℝ) < ((k + 2 * m) ! : ℝ)), pow_add]
  have hfac : (k ! : ℝ) / ((k + 2 * m) ! : ℝ) ≤ 1 :=
    (div_le_one (by positivity)).2 (by exact_mod_cast Nat.factorial_le (by omega))
  have hγ : 0 < |fueterSceConst m| := abs_pos.2 (fueterSceConst_ne_zero m)
  have h1 : (k ! : ℝ) / ((k + 2 * m) ! : ℝ) / |fueterSceConst m| ≤ |fueterSceConst m|⁻¹ := by
    rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (by positivity) hfac
  have := norm_nonneg (euclideanCliffordCoordinateEquiv (2 * m + 1) (c k))
  have := pow_nonneg hr k
  have := pow_nonneg hr (2 * m)
  calc (k ! : ℝ) / ((k + 2 * m) ! : ℝ) / |fueterSceConst m| * ‖euclideanCliffordCoordinateEquiv (2 * m + 1) (c k)‖ * (r ^ k * r ^ (2 * m))
      ≤ |fueterSceConst m|⁻¹ * ‖euclideanCliffordCoordinateEquiv (2 * m + 1) (c k)‖ * (r ^ k * r ^ (2 * m)) := by gcongr
    _ = |fueterSceConst m|⁻¹ * r ^ (2 * m) * (‖euclideanCliffordCoordinateEquiv (2 * m + 1) (c k)‖ * r ^ k) := by ring

/-- **[DDG23b, Remark 7.17, p. 31], `τ_{M+1}` is onto**, on the ball `|x| < R`: every
Clifford–Appell series `∑ₖ P_k cₖ` converging there is `τ_{M+1}(f)` off the axis for a slice
polyanalytic `f = x̄ᴹ ∑ⱼ xʲ αⱼ` of order `M + 1` on the ball. -/
theorem exists_polyFueterSceTau_eq (hR : 0 < R) {c : ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖euclideanCliffordCoordinateEquiv (2 * m + 1) (c k)‖ * r ^ k) :
    ∃ f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
      IsSlicePolyanalyticOn M f (axialSliceDomain (Metric.ball 0 R)) ∧
      ∀ p, ckNorm p < R → p.2 ≠ 0 → polyFueterSceTau M m f p = generalizedCKSeries 0 c p := by
  set a : ℝ := ((2 ^ M * M.factorial : ℕ) : ℝ)
  have ha : a ≠ 0 := by positivity
  set α : Fin (M + 1) → ℕ → EuclideanCliffordAlgebra (2 * m + 1) := fun k =>
    if k = Fin.last M then fueterSceInvCoeff m (fun j => a⁻¹ • c j) else 0
  have hca : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖euclideanCliffordCoordinateEquiv (2 * m + 1) (a⁻¹ • c k)‖ * r ^ k := fun r hr hrR =>
    ((hc r hr hrR).mul_left |a⁻¹|).congr fun k => by rw [map_smul, norm_smul, Real.norm_eq_abs]; ring
  have hα : ∀ k, ∀ r, 0 ≤ r → r < R → Summable fun j => ‖euclideanCliffordCoordinateEquiv (2 * m + 1) (α k j)‖ * r ^ j := fun k => by
    by_cases hk : k = Fin.last M
    · simpa [α, hk] using summable_fueterSceInvCoeff_mul_pow hca
    · simp [α, hk]
  refine ⟨fun q => ∑ k : Fin (M + 1), ckParavectorConj q ^ (k : ℕ) *
    sliceSeries 0 (α k) (ckParavector q), (isSlicePolyanalyticOn_iff (Nat.succ_ne_zero _)
      Metric.isOpen_ball (convex_ball _ _).isPreconnected ball_symm (x₀ := 0) (by simpa using hR)).2
      ⟨_, fun k => isSliceMonogenicOn_sliceSeries (hα k), fun _ _ => rfl⟩, fun p hp hp2 => ?_⟩
  rw [polyFueterSceTau_sum_sliceSeries hα hp hp2]
  simp only [α, ite_true]
  rw [fueterSceCoeff_fueterSceInvCoeff, generalizedCKSeries_smul, smul_smul, mul_inv_cancel₀ ha,
    one_smul]

/-- **[DDG23b, Remark 7.17, p. 31], `C_{M+1}` is onto**, on the ball `|x| < R`: every
`∑_{k ≤ M} x₀ᵏ ∑ₛ P_s c_{k,s}` with series converging there is `C_{M+1}(f)` for a slice
polyanalytic `f` of order `M + 1` on the ball. -/
theorem exists_polyFueterSceC_eq (hR : 0 < R) {c : Fin (M + 1) → ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hc : ∀ k, ∀ r, 0 ≤ r → r < R → Summable fun j => ‖euclideanCliffordCoordinateEquiv (2 * m + 1) (c k j)‖ * r ^ j) :
    ∃ f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
      IsSlicePolyanalyticOn M f (axialSliceDomain (Metric.ball 0 R)) ∧
      ∀ p, ckNorm p < R → polyFueterSceC (Metric.ball 0 R) M m f p =
        ∑ k : Fin (M + 1), p.1 ^ (k : ℕ) • generalizedCKSeries 0 (c k) p := by
  have hα := fun k => summable_fueterSceInvCoeff_mul_pow (hc k)
  refine ⟨fun q => ∑ k : Fin (M + 1), ckParavectorConj q ^ (k : ℕ) *
    sliceSeries 0 (fueterSceInvCoeff m (c k)) (ckParavector q), (isSlicePolyanalyticOn_iff
      (Nat.succ_ne_zero _) Metric.isOpen_ball (convex_ball _ _).isPreconnected ball_symm
        (x₀ := 0) (by simpa using hR)).2 ⟨_, fun k => isSliceMonogenicOn_sliceSeries (hα k),
          fun _ _ => rfl⟩, fun p hp => ?_⟩
  rw [polyFueterSceC_sum_sliceSeries hα hp]
  simp only [fueterSceCoeff_fueterSceInvCoeff]

end CliffordAnalysis

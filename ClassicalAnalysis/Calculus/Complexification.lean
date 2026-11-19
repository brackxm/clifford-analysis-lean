/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Complexification of real multilinear maps on `ℝ^N`, in coordinates

Mathlib has no complexification of a real multilinear map, nor of a formal multilinear series.
On `ℝ^N` it can be written in coordinates: a real continuous `m`-linear form `p` on
`EuclideanSpace ℝ (Fin N)` is the coordinate monomial sum
`p(v₁, …, v_m) = ∑_{i : Fin m → Fin N} p(e_{i₁}, …, e_{i_m}) ∏ₖ (vₖ)_{iₖ}`, and the same sum with
complex `vₖ ∈ ℂ^N` is a complex continuous `m`-linear form on `Fin N → ℂ`
(`complexifyMultilinear`), the unique `ℂ`-multilinear extension.  It agrees with `p` at real
arguments (`complexifyMultilinear_apply_ofReal`) and, in the sup norm of `ℂ^N`, has norm at most
`N^m ‖p‖` (`norm_complexifyMultilinear_le`), since each `e_j` is a unit vector and there are `N^m`
monomials.  Termwise on a formal multilinear series this is `complexifySeries`, whose radius is at
least that of the real series divided by `N` (`le_radius_complexifySeries`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric
open scoped NNReal ENNReal

namespace ClassicalAnalysis

variable {N m : ℕ}

/-- The real points `(t₁, …, t_N)` of `ℂ^N`, for `t ∈ ℝ^N`. -/
def euclideanRealPoint (t : EuclideanSpace ℝ (Fin N)) : Fin N → ℂ :=
  fun i ↦ (t i : ℂ)

@[simp]
theorem euclideanRealPoint_apply (t : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    euclideanRealPoint t i = (t i : ℂ) :=
  rfl

theorem euclideanRealPoint_sub (s t : EuclideanSpace ℝ (Fin N)) :
    euclideanRealPoint (s - t) = euclideanRealPoint s - euclideanRealPoint t := by
  ext i; simp

/-- The complexification of a real continuous `m`-linear form on `ℝ^N`: the coordinate monomial
sum `w ↦ ∑_{i : Fin m → Fin N} p(e_{i₁}, …, e_{i_m}) ∏ₖ (wₖ)_{iₖ}` on `ℂ^N`. -/
def complexifyMultilinear
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin N)) ℝ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin m ↦ Fin N → ℂ) ℂ :=
  ∑ i : Fin m → Fin N, ((p fun k ↦ EuclideanSpace.single (i k) 1 : ℝ) : ℂ) •
    (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin m) ℂ).compContinuousLinearMap
      fun k ↦ ContinuousLinearMap.proj (i k)

theorem complexifyMultilinear_apply
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin N)) ℝ)
    (w : Fin m → Fin N → ℂ) :
    complexifyMultilinear p w =
      ∑ i : Fin m → Fin N, ((p fun k ↦ EuclideanSpace.single (i k) 1 : ℝ) : ℂ) *
        ∏ k, w k (i k) := by
  simp [complexifyMultilinear]

/-- The coordinate monomial expansion of a real multilinear form on `ℝ^N`. -/
theorem multilinear_eq_sum_coord
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin N)) ℝ)
    (v : Fin m → EuclideanSpace ℝ (Fin N)) :
    p v = ∑ i : Fin m → Fin N, (∏ k, v k (i k)) * p fun k ↦ EuclideanSpace.single (i k) 1 := by
  classical
  have hv : v = fun k ↦ ∑ j : Fin N, v k j • EuclideanSpace.single j (1 : ℝ) := by
    funext k
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]

/-- The complexification agrees with `p` at real arguments. -/
theorem complexifyMultilinear_apply_ofReal
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin N)) ℝ)
    (v : Fin m → EuclideanSpace ℝ (Fin N)) :
    complexifyMultilinear p (fun k ↦ euclideanRealPoint (v k)) = (p v : ℂ) := by
  rw [complexifyMultilinear_apply, multilinear_eq_sum_coord p v]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- `‖complexifyMultilinear p‖ ≤ N^m ‖p‖`, in the sup norm of `ℂ^N`. -/
theorem norm_complexifyMultilinear_le
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin N)) ℝ) :
    ‖complexifyMultilinear p‖ ≤ (N : ℝ) ^ m * ‖p‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w ↦ ?_
  rw [complexifyMultilinear_apply]
  calc ‖∑ i : Fin m → Fin N, ((p fun k ↦ EuclideanSpace.single (i k) 1 : ℝ) : ℂ) *
          ∏ k, w k (i k)‖
      ≤ ∑ i : Fin m → Fin N, ‖((p fun k ↦ EuclideanSpace.single (i k) 1 : ℝ) : ℂ) *
          ∏ k, w k (i k)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin m → Fin N, ‖p‖ * ∏ k, ‖w k‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_mul, norm_prod, Complex.norm_real]
        gcongr with k
        · refine (p.le_opNorm _).trans (le_of_eq ?_)
          simp
        · exact norm_le_pi_norm (w k) (i k)
    _ = (N : ℝ) ^ m * ‖p‖ * ∏ k, ‖w k‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- The termwise complexification of a formal multilinear series on `ℝ^N`. -/
def complexifySeries (p : FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin N)) ℝ) :
    FormalMultilinearSeries ℂ (Fin N → ℂ) ℂ :=
  fun _ ↦ complexifyMultilinear (p _)

theorem norm_complexifySeries_le (p : FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin N)) ℝ)
    (m : ℕ) : ‖complexifySeries p m‖ ≤ (N : ℝ) ^ m * ‖p m‖ :=
  norm_complexifyMultilinear_le (p m)

/-- At a real point the complexified series has the terms of `p`. -/
theorem complexifySeries_apply_ofReal (p : FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin N)) ℝ)
    (m : ℕ) (h : EuclideanSpace ℝ (Fin N)) :
    complexifySeries p m (fun _ ↦ euclideanRealPoint h) = (p m fun _ ↦ h : ℂ) :=
  complexifyMultilinear_apply_ofReal (p m) fun _ ↦ h

/-- The radius of the complexified series is at least that of `p` divided by `N`. -/
theorem le_radius_complexifySeries (p : FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin N)) ℝ)
    {t : ℝ≥0} (ht : ((N : ℝ≥0) * t : ℝ≥0∞) < p.radius) :
    (t : ℝ≥0∞) ≤ (complexifySeries p).radius := by
  obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius (by exact_mod_cast ht)
  refine FormalMultilinearSeries.le_radius_of_bound _ C fun k ↦ ?_
  refine (mul_le_mul_of_nonneg_right (norm_complexifySeries_le p k) (by positivity)).trans ?_
  refine le_of_eq_of_le ?_ (hC k)
  push_cast
  ring

end ClassicalAnalysis

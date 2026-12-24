/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PDE.CauchyKowalevskiSystems

/-!
# Cauchy–Kowalevski for first-order linear systems with operator coefficients

The linear system `∂_t u = ∑ⱼ Aⱼ(x, t) ∂_{xⱼ} u`, `u(x, 0) = u₀(x)`, for `u : ℝⁿ × ℝ → V` with
`V = ι → ℝ` a finite coordinate space and the coefficients `Aⱼ(x, t)` linear operators on `V`
depending analytically on `(x, t)`: the quasilinear theorem `cauchyKowalevski_quasilinear`, read
in the coordinates `Fin N → ℝ` of `V`, `N = #ι`.

* `clm_apply_prod_zero_eq_sum` — `D(w, 0) = ∑ₖ wₖ D(eₖ, 0)`.
* `cauchyKowalevski_linear` — an analytic solution on an open neighbourhood of the origin.
* `cauchyKowalevski_linear_germ_unique` — two solutions analytic at the origin with the same data
  near the origin agree near the origin.

Clifford-free; part of the classical Cauchy–Kowalevski theorem
(`ClassicalAnalysis/PDE/CauchyKowalevski.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace ClassicalAnalysis

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- A derivative on `ℝⁿ × ℝ` along `(w, 0)` in the coordinate basis. -/
theorem clm_apply_prod_zero_eq_sum {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (D : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] V) (w : EuclideanSpace ℝ (Fin n)) :
    D (w, 0) = ∑ k, w k • D (EuclideanSpace.single k 1, 0) := by
  have hw : ((w, 0) : EuclideanSpace ℝ (Fin n) × ℝ) =
      ∑ k, w k • ((EuclideanSpace.single k 1 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      simp only [Prod.smul_mk, smul_zero]
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w]
      simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    · rw [Prod.snd_sum]
      simp
  rw [hw, map_sum]
  simp only [map_smul]

/-- The coordinates `V = ι → ℝ ≅ Fin N → ℝ`, `N = #ι`. -/
def finCoordEquiv (ι : Type*) [Fintype ι] : (ι → ℝ) ≃L[ℝ] (Fin (Fintype.card ι) → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin ι).symm).toContinuousLinearEquiv

theorem analyticAt_finCoordEquiv_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ι → ℝ} {x : X} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y => finCoordEquiv ι (f y)) x :=
  ((finCoordEquiv ι).toContinuousLinearMap.analyticAt _).comp hf

theorem analyticAt_finCoordEquiv_symm_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → Fin (Fintype.card ι) → ℝ} {x : X} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y => (finCoordEquiv ι).symm (f y)) x :=
  ((finCoordEquiv ι).symm.toContinuousLinearMap.analyticAt _).comp hf

/-- The matrix of the operator `T A T⁻¹` in the coordinates `Fin N → ℝ`, as a function of
`(x, t, Y)` that ignores `Y`. -/
def linearCoeffMatrix (A : EuclideanSpace ℝ (Fin n) × ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ)) :
    EuclideanSpace ℝ (Fin n) × ℝ × (Fin (Fintype.card ι) → ℝ) →
      (Fin (Fintype.card ι) → Fin (Fintype.card ι) → ℝ) := fun y i l =>
  finCoordEquiv ι (A (y.1, y.2.1) ((finCoordEquiv ι).symm (Pi.single l 1))) i

theorem linearCoeffMatrix_mulVec (A : EuclideanSpace ℝ (Fin n) × ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ))
    (y : EuclideanSpace ℝ (Fin n) × ℝ × (Fin (Fintype.card ι) → ℝ))
    (v : Fin (Fintype.card ι) → ℝ) :
    (fun i => ∑ l, linearCoeffMatrix A y i l * v l) =
      finCoordEquiv ι (A (y.1, y.2.1) ((finCoordEquiv ι).symm v)) := by
  have hv : (finCoordEquiv ι).symm v = ∑ l, v l • (finCoordEquiv ι).symm (Pi.single l 1) := by
    conv_lhs => rw [pi_eq_sum_univ v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul]
    congr 2
    funext j
    simp [Pi.single_apply, eq_comm]
  funext i
  rw [hv, map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

theorem analyticAt_linearCoeffMatrix {A : EuclideanSpace ℝ (Fin n) × ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ)}
    {z : EuclideanSpace ℝ (Fin n) × ℝ × (Fin (Fintype.card ι) → ℝ)}
    (hA : AnalyticAt ℝ A (z.1, z.2.1)) : AnalyticAt ℝ (linearCoeffMatrix A) z := by
  have hπ : AnalyticAt ℝ (fun y : EuclideanSpace ℝ (Fin n) × ℝ × (Fin (Fintype.card ι) → ℝ) =>
      (y.1, y.2.1)) z := analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
  have hA' := AnalyticAt.comp (g := A) (f := fun y : EuclideanSpace ℝ (Fin n) × ℝ ×
    (Fin (Fintype.card ι) → ℝ) => (y.1, y.2.1)) hA hπ
  refine AnalyticAt.pi fun i => AnalyticAt.pi fun l => ?_
  have hev : AnalyticAt ℝ (fun B : (ι → ℝ) →L[ℝ] (ι → ℝ) =>
      finCoordEquiv ι (B ((finCoordEquiv ι).symm (Pi.single l 1))) i) (A (z.1, z.2.1)) :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Fintype.card ι) => ℝ) i).comp
      ((finCoordEquiv ι).toContinuousLinearMap.comp
        (ContinuousLinearMap.apply ℝ (ι → ℝ)
          ((finCoordEquiv ι).symm (Pi.single l 1))))).analyticAt _)
  exact AnalyticAt.comp (g := fun B : (ι → ℝ) →L[ℝ] (ι → ℝ) =>
    finCoordEquiv ι (B ((finCoordEquiv ι).symm (Pi.single l 1))) i) hev hA'

/-- In the coordinates `Fin N → ℝ`, the linear system is the quasilinear one with the matrices
`linearCoeffMatrix A j` and `B = 0`. -/
theorem quasilinear_iff_linear
    (A : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ))
    (u : EuclideanSpace ℝ (Fin n) × ℝ → (ι → ℝ)) (p : EuclideanSpace ℝ (Fin n) × ℝ)
    (hu : DifferentiableAt ℝ u p) :
    (fderiv ℝ (fun q => finCoordEquiv ι (u q)) p (0, 1) =
        ∑ j, (fun i => ∑ l, linearCoeffMatrix (A j) (p.1, p.2, finCoordEquiv ι (u p)) i l *
          fderiv ℝ (fun q => finCoordEquiv ι (u q)) p (EuclideanSpace.single j 1, 0) l) +
          (fun _ => (0 : ℝ))) ↔
      fderiv ℝ u p (0, 1) = ∑ j, A j p (fderiv ℝ u p (EuclideanSpace.single j 1, 0)) := by
  have hd : ∀ v, fderiv ℝ (fun q => finCoordEquiv ι (u q)) p v =
      finCoordEquiv ι (fderiv ℝ u p v) := fun v => by
    have h := ((finCoordEquiv ι).toContinuousLinearMap.hasFDerivAt.comp p hu.hasFDerivAt).fderiv
    rw [show (fun q => finCoordEquiv ι (u q)) =
      (finCoordEquiv ι).toContinuousLinearMap ∘ u from rfl, h]
    rfl
  have h0 : (fun _ : Fin (Fintype.card ι) => (0 : ℝ)) = 0 := rfl
  simp only [hd, h0, add_zero]
  have hrhs : ∑ j, (fun i => ∑ l, linearCoeffMatrix (A j) (p.1, p.2, finCoordEquiv ι (u p)) i l *
      finCoordEquiv ι (fderiv ℝ u p (EuclideanSpace.single j 1, 0)) l) =
      finCoordEquiv ι (∑ j, A j p (fderiv ℝ u p (EuclideanSpace.single j 1, 0))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [linearCoeffMatrix_mulVec, ContinuousLinearEquiv.symm_apply_apply]
  rw [hrhs]
  exact ⟨fun h => (finCoordEquiv ι).injective h, fun h => by rw [h]⟩

/-- **The Cauchy–Kowalevski theorem for linear systems with operator coefficients.** For
`Aⱼ : ℝⁿ × ℝ → L(V)` analytic at `0` and `u₀ : ℝⁿ → V` analytic at `0`, `V = ι → ℝ`, the system
`∂_t u = ∑ⱼ Aⱼ(x, t) ∂_{xⱼ} u` with `u(x, 0) = u₀(x)` has a solution analytic on an open
neighbourhood of the origin. -/
theorem cauchyKowalevski_linear
    (A : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ))
    (u₀ : EuclideanSpace ℝ (Fin n) → (ι → ℝ)) (hA : ∀ j, AnalyticAt ℝ (A j) 0)
    (hu₀ : AnalyticAt ℝ u₀ 0) :
    ∃ U, IsOpen U ∧ ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) ∈ U ∧
      ∃ u : EuclideanSpace ℝ (Fin n) × ℝ → (ι → ℝ), AnalyticOnNhd ℝ u U ∧
        (∀ x, (x, (0 : ℝ)) ∈ U → u (x, 0) = u₀ x) ∧
        ∀ p ∈ U, fderiv ℝ u p (0, 1) = ∑ j, A j p (fderiv ℝ u p (EuclideanSpace.single j 1, 0)) := by
  obtain ⟨U, hUo, -, hU0, w, hw, hwD, hwP, -⟩ := cauchyKowalevski_quasilinear
    (fun j => linearCoeffMatrix (A j)) (fun _ => 0) (fun x => finCoordEquiv ι (u₀ x))
    (fun j => analyticAt_linearCoeffMatrix (hA j)) analyticAt_const
    (analyticAt_finCoordEquiv_comp hu₀)
  refine ⟨U, hUo, hU0, fun q => (finCoordEquiv ι).symm (w q), fun p hp =>
    analyticAt_finCoordEquiv_symm_comp (hw p hp), fun x hx => ?_, fun p hp => ?_⟩
  · change (finCoordEquiv ι).symm (w (x, 0)) = u₀ x
    rw [hwD x hx, ContinuousLinearEquiv.symm_apply_apply]
  · have hdiff : DifferentiableAt ℝ (fun q => (finCoordEquiv ι).symm (w q)) p :=
      (analyticAt_finCoordEquiv_symm_comp (hw p hp)).differentiableAt
    rw [← quasilinear_iff_linear A _ p hdiff]
    beta_reduce
    have h0 : (fun _ : Fin (Fintype.card ι) => (0 : ℝ)) = 0 := rfl
    simp only [ContinuousLinearEquiv.apply_symm_apply, h0]
    exact hwP p hp

/-- **Uniqueness of the germ for linear systems.** Two solutions analytic at `0` of
`∂_t u = ∑ⱼ Aⱼ(x, t) ∂_{xⱼ} u` near `0`, the `Aⱼ` analytic at `0`, which agree on `t = 0` near `0`,
agree near `0`. -/
theorem cauchyKowalevski_linear_germ_unique
    (A : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ))
    (hA : ∀ j, AnalyticAt ℝ (A j) 0) {u v : EuclideanSpace ℝ (Fin n) × ℝ → (ι → ℝ)}
    (hu : AnalyticAt ℝ u 0) (hv : AnalyticAt ℝ v 0)
    (huP : ∀ᶠ p in 𝓝 0,
      fderiv ℝ u p (0, 1) = ∑ j, A j p (fderiv ℝ u p (EuclideanSpace.single j 1, 0)))
    (hvP : ∀ᶠ p in 𝓝 0,
      fderiv ℝ v p (0, 1) = ∑ j, A j p (fderiv ℝ v p (EuclideanSpace.single j 1, 0)))
    (hD : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), u (x, 0) = v (x, 0)) : u =ᶠ[𝓝 0] v := by
  set T := finCoordEquiv ι
  set u₀ : EuclideanSpace ℝ (Fin n) → (Fin (Fintype.card ι) → ℝ) := fun x => T (u (x, 0))
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) => (x, (0 : ℝ)) :=
    continuous_id.prodMk continuous_const
  have hu₀ : AnalyticAt ℝ u₀ 0 := analyticAt_finCoordEquiv_comp
    (AnalyticAt.comp (g := u) (f := fun x : EuclideanSpace ℝ (Fin n) => (x, (0 : ℝ)))
      (show AnalyticAt ℝ u ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) from hu)
      (analyticAt_id.prod analyticAt_const))
  have hF := analyticAt_quasilinearF (n := n) (N := Fintype.card ι)
    (A := fun j => linearCoeffMatrix (A j)) (B := fun _ => 0) (u₀ := u₀)
    (fun j => analyticAt_linearCoeffMatrix (by exact hA j)) analyticAt_const
  have hTu : AnalyticAt ℝ (fun q => T (u q)) 0 := analyticAt_finCoordEquiv_comp hu
  have hTv : AnalyticAt ℝ (fun q => T (v q)) 0 := analyticAt_finCoordEquiv_comp hv
  have key : (fun q => T (u q)) =ᶠ[𝓝 0] fun q => T (v q) := by
    refine cauchyKowalevski_germ_unique one_pos (quasilinearF (fun j => linearCoeffMatrix (A j))
      (fun _ => 0)) (fun _ => u₀) (fun _ _ => hu₀) hF hTu hTv ?_ ?_ ?_ ?_
    · filter_upwards [huP, hu.eventually_analyticAt] with p hp hpa
      rw [mixedPartial_one_zero, quasilinearF_jet]
      exact (quasilinear_iff_linear A u p hpa.differentiableAt).2 hp
    · filter_upwards [hvP, hv.eventually_analyticAt] with p hp hpa
      rw [mixedPartial_one_zero, quasilinearF_jet]
      exact (quasilinear_iff_linear A v p hpa.differentiableAt).2 hp
    · filter_upwards with x j hj
      obtain rfl : j = 0 := by omega
      simp [u₀]
    · filter_upwards [hD] with x hx j hj
      obtain rfl : j = 0 := by omega
      simp [u₀, hx]
  filter_upwards [key] with q hq
  exact T.injective hq

/-! ## A zeroth-order term -/

/-- The zeroth-order term `B(x, t) u` in the coordinates `Fin N → ℝ`, as a function of
`(x, t, Y)`. -/
def linearZerothTerm (B : EuclideanSpace ℝ (Fin n) × ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ)) :
    EuclideanSpace ℝ (Fin n) × ℝ × (Fin (Fintype.card ι) → ℝ) → (Fin (Fintype.card ι) → ℝ) :=
  fun y => finCoordEquiv ι (B (y.1, y.2.1) ((finCoordEquiv ι).symm y.2.2))

theorem analyticAt_linearZerothTerm {B : EuclideanSpace ℝ (Fin n) × ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ)}
    {z : EuclideanSpace ℝ (Fin n) × ℝ × (Fin (Fintype.card ι) → ℝ)}
    (hB : AnalyticAt ℝ B (z.1, z.2.1)) : AnalyticAt ℝ (linearZerothTerm B) z := by
  have hπ : AnalyticAt ℝ (fun y : EuclideanSpace ℝ (Fin n) × ℝ × (Fin (Fintype.card ι) → ℝ) =>
      (y.1, y.2.1)) z := analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
  have hB' := AnalyticAt.comp (g := B) (f := fun y : EuclideanSpace ℝ (Fin n) × ℝ ×
    (Fin (Fintype.card ι) → ℝ) => (y.1, y.2.1)) hB hπ
  have hY : AnalyticAt ℝ (fun y : EuclideanSpace ℝ (Fin n) × ℝ × (Fin (Fintype.card ι) → ℝ) =>
      (finCoordEquiv ι).symm y.2.2) z :=
    ((finCoordEquiv ι).symm.toContinuousLinearMap.analyticAt _).comp
      (analyticAt_snd.comp analyticAt_snd)
  have happ := (ContinuousLinearMap.id ℝ ((ι → ℝ) →L[ℝ] (ι → ℝ))).analyticAt_bilinear
    (B (z.1, z.2.1), (finCoordEquiv ι).symm z.2.2)
  have h := AnalyticAt.comp (g := fun q : ((ι → ℝ) →L[ℝ] (ι → ℝ)) × (ι → ℝ) => q.1 q.2)
    (f := fun y : EuclideanSpace ℝ (Fin n) × ℝ × (Fin (Fintype.card ι) → ℝ) =>
      (B (y.1, y.2.1), (finCoordEquiv ι).symm y.2.2)) happ (hB'.prod hY)
  exact analyticAt_finCoordEquiv_comp h

/-- **The Cauchy–Kowalevski theorem for linear systems with a zeroth-order term.** For
`Aⱼ, B : ℝⁿ × ℝ → L(V)` analytic at `0` and `u₀ : ℝⁿ → V` analytic at `0`, `V = ι → ℝ`, the system
`∂_t u = ∑ⱼ Aⱼ(x, t) ∂_{xⱼ} u + B(x, t) u` with `u(x, 0) = u₀(x)` has a solution analytic on an
open neighbourhood of the origin. -/
theorem cauchyKowalevski_linear_add
    (A : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ))
    (B : EuclideanSpace ℝ (Fin n) × ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ))
    (u₀ : EuclideanSpace ℝ (Fin n) → (ι → ℝ)) (hA : ∀ j, AnalyticAt ℝ (A j) 0)
    (hB : AnalyticAt ℝ B 0) (hu₀ : AnalyticAt ℝ u₀ 0) :
    ∃ U, IsOpen U ∧ ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) ∈ U ∧
      ∃ u : EuclideanSpace ℝ (Fin n) × ℝ → (ι → ℝ), AnalyticOnNhd ℝ u U ∧
        (∀ x, (x, (0 : ℝ)) ∈ U → u (x, 0) = u₀ x) ∧
        ∀ p ∈ U, fderiv ℝ u p (0, 1) =
          ∑ j, A j p (fderiv ℝ u p (EuclideanSpace.single j 1, 0)) + B p (u p) := by
  set T := finCoordEquiv ι
  obtain ⟨U, hUo, -, hU0, w, hw, hwD, hwP, -⟩ := cauchyKowalevski_quasilinear
    (fun j => linearCoeffMatrix (A j)) (linearZerothTerm B) (fun x => T (u₀ x))
    (fun j => analyticAt_linearCoeffMatrix (hA j)) (analyticAt_linearZerothTerm hB)
    (analyticAt_finCoordEquiv_comp hu₀)
  refine ⟨U, hUo, hU0, fun q => T.symm (w q), fun p hp =>
    analyticAt_finCoordEquiv_symm_comp (hw p hp), fun x hx => ?_, fun p hp => ?_⟩
  · change T.symm (w (x, 0)) = u₀ x
    rw [hwD x hx, ContinuousLinearEquiv.symm_apply_apply]
  · have hwd : DifferentiableAt ℝ w p := (hw p hp).differentiableAt
    have hd : ∀ v, fderiv ℝ (fun q => T.symm (w q)) p v = T.symm (fderiv ℝ w p v) := fun v => by
      have h := (T.symm.toContinuousLinearMap.hasFDerivAt.comp p hwd.hasFDerivAt).fderiv
      rw [show (fun q => T.symm (w q)) = T.symm.toContinuousLinearMap ∘ w from rfl, h]
      rfl
    simp only [hd]
    apply T.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, hwP p hp, map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [linearCoeffMatrix_mulVec]

end ClassicalAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.Basis
public import Mathlib.RingTheory.Artinian.Module

/-!
# The coefficients of the generalized Taylor coefficient along a basis are real analytic

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`, and `f` monogenic on an open set containing `B(0, R)`,
the coefficients `T_{k,α}(f)(y)` of `T_k(f)(x, y) = ∑_α T_{k,α}(f)(y) P_{k,α}(x)` along a basis of
`W_k` (`GeneralizedTaylor/Basis.lean`) are real analytic (and smooth) functions of `y` on the
axis ball `{y : (0, y) ∈ B(0, R)}` — [DSS92, II.5.2, Theorem 5.2.4, p. 270, "real analytic
functions"] on a ball about the origin.

`T_k(f)(x, y) = (1/k!) ∂_{(x,0)}^k f_k(0, y)` is an iterated directional derivative of `f_k`,
monogenic, hence harmonic and analytic (`analyticOnNhd_cliffordCoordinatesL2_of_smoothDirac`), so
analytic in `y` for each `x`; and a finite-dimensional space of functions is determined by its
values at finitely many points, so the coordinates in a basis are linear in finitely many values.

* `exists_finset_ker_eval_eq_bot` — a finite-dimensional space of functions on a set is separated by
  finitely many points.
* `analyticOnNhd_iteratedDirDeriv` — iterated directional derivatives of analytic functions are
  analytic.
* `axisEmbedding` — `y ↦ (0, y)`, a continuous linear map.
* `generalizedTaylorCoefficient_eq_iteratedDirDeriv` —
  `T_k(f)(x, y) = (1/k!) ∂_{(x,0)}^k f_k(0, y)`, in coordinates.
* `contDiffOn_generalizedTaylorCoefficient`, `analyticOnNhd_generalizedTaylorCoefficient` —
  `y ↦ T_k(f)(x, y)` is smooth, and real analytic, on the axis ball.
* `contDiffOn_generalizedTaylorBasisCoeff`, `analyticOnNhd_generalizedTaylorBasisCoeff` —
  **`y ↦ T_{k,α}(f)(y)` is smooth, and real analytic, on the axis ball**.

## Deviations from the source

A ball about the origin; the coefficients are those of `GeneralizedTaylor/Basis.lean`, real
coordinates in a real basis of `W_k`.

Values are compared through their coordinates.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric
open scoped ContDiff

namespace CliffordAnalysis

/-- **Finitely many points separate a finite-dimensional space of functions**: for a
finite-dimensional space `W` of functions `X → V`, there is a finite set `S ⊆ X` such that a
function of `W` vanishing on `S` vanishes. -/
theorem exists_finset_ker_eval_eq_bot {X V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : Submodule ℝ (X → V)) [FiniteDimensional ℝ W] :
    ∃ S : Finset X, ∀ w : W, (∀ x ∈ S, (w : X → V) x = 0) → w = 0 := by
  classical
  let ev : X → W →ₗ[ℝ] V := fun x => (LinearMap.proj x).comp W.subtype
  obtain ⟨K, ⟨S, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal
    (Set.range fun S : Finset X => ⨅ x ∈ S, LinearMap.ker (ev x)) ⟨_, ⟨∅, rfl⟩⟩
  refine ⟨S, fun w hw => ?_⟩
  by_contra hne
  have hw' : w ∈ ⨅ x ∈ S, LinearMap.ker (ev x) := by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker]
    exact fun x hx => hw x hx
  obtain ⟨x, hx⟩ : ∃ x, (w : X → V) x ≠ 0 := by
    by_contra h
    exact hne (Subtype.ext (funext fun x => not_not.1 fun h' => h ⟨x, h'⟩))
  refine hmin _ ⟨insert x S, rfl⟩ (lt_of_le_of_ne ?_ fun h => ?_)
  · dsimp only; rw [Finset.iInf_insert]; exact inf_le_right
  · dsimp only at h; rw [← h, Finset.iInf_insert] at hw'
    exact hx (LinearMap.mem_ker.1 (Submodule.mem_inf.1 hw').1)

/-- Iterated directional derivatives of an analytic function are analytic. -/
theorem analyticOnNhd_iteratedDirDeriv {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : AnalyticOnNhd ℝ u U)
    (vs : List (EuclideanSpace ℝ (Fin n))) : AnalyticOnNhd ℝ (iteratedDirDeriv vs u) U := by
  induction vs with
  | nil => exact hu
  | cons v vs ih =>
      rw [iteratedDirDeriv_cons]
      exact (ContinuousLinearMap.apply ℝ ℝ v).comp_analyticOnNhd ih.fderiv

variable {a b : ℕ}

/-- `y ↦ (0, y)`, as a continuous linear map into `ℝ^{a+b}` as a Euclidean space. -/
def axisEmbedding (a b : ℕ) : EuclideanPoint b →L[ℝ] EuclideanSpace ℝ (Fin (a + b)) :=
  (euclideanSpaceEquiv (a + b)).symm.toContinuousLinearMap.comp
    (LinearMap.toContinuousLinearMap
      { toFun := fun y => Fin.append (0 : EuclideanPoint a) y
        map_add' := fun y y' => by
          funext i
          refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;>
            simp [Fin.append_left, Fin.append_right]
        map_smul' := fun c y => by
          funext i
          refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;>
            simp [Fin.append_left, Fin.append_right] })

theorem axisEmbedding_apply (y : EuclideanPoint b) :
    axisEmbedding a b y = (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y) := rfl

section Coefficient

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)} {Ω : Set (EuclideanPoint (a + b))}
  (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (a + b))) R ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
include ha hb hΩ hf hD hB

/-- The coordinate `s` of `f_k`, on `ℝ^{a+b}` as a Euclidean space, is smooth on `B(0, R)`. -/
theorem contDiffOn_generalizedTaylorFunction_coord (k : ℕ) (s : Finset (Fin (a + b))) :
    ContDiffOn ℝ ∞ (fun v => cliffordCoordinatesL2 (generalizedTaylorFunction f k) v s)
      (ball (0 : EuclideanSpace ℝ (Fin (a + b))) R) := by
  have hn : 2 ≤ a + b := by omega
  have hmono := generalizedTaylorFunction_monogenic ha hb hΩ hf hD hB k
  have hΩe : euclideanSpaceEquiv (a + b) ⁻¹' ((euclideanSpaceEquiv (a + b)).symm ⁻¹'
      ball (0 : EuclideanSpace ℝ (Fin (a + b))) R) = ball 0 R := by ext v; simp
  have hh := hmono.1.harmonicOnNhd
    (isOpen_ball.preimage (euclideanSpaceEquiv (a + b)).symm.continuous) hmono.2
  rw [hΩe] at hh
  exact fun v hv => (contDiffAt_pi.1 (contDiffAt_of_harmonicAt_pi hn (hh v hv)) s).contDiffWithinAt

/-- **`T_k(f)(x, y) = (1/k!) ∂_{(x,0)}^k f_k(0, y)`**, in coordinates, for `(0, y) ∈ B(0, R)`. -/
theorem generalizedTaylorCoefficient_eq_iteratedDirDeriv (k : ℕ) (x : EuclideanPoint a)
    {y : EuclideanPoint b}
    (hy : (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y) ∈ ball 0 R)
    (s : Finset (Fin (a + b))) :
    generalizedTaylorCoefficient f k (Fin.append x y) s =
      iteratedDirDeriv (List.replicate k ((euclideanSpaceEquiv (a + b)).symm (Fin.append x 0)))
        (fun v => cliffordCoordinatesL2 (generalizedTaylorFunction f k) v s)
        ((euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y)) / k.factorial := by
  obtain ⟨e, he⟩ : ∃ e, euclideanSpaceEquiv (a + b) = e := ⟨_, rfl⟩
  rw [he] at hy ⊢
  set v₀ := e.symm (Fin.append 0 y)
  set w := e.symm (Fin.append x 0)
  have hline : ∀ t : ℝ, e.symm (blockScale (firstBlock a b) t (Fin.append x y)) = v₀ + t • w := by
    intro t
    rw [blockScale_firstBlock_append, ← map_smul, ← map_add]
    congr 1
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;>
      simp [Fin.append_left, Fin.append_right]
  set u : EuclideanSpace ℝ (Fin (a + b)) → ℝ := fun v =>
    cliffordCoordinatesL2 (generalizedTaylorFunction f k) v s
  have hu := contDiffOn_generalizedTaylorFunction_coord ha hb hΩ hf hD hB k s
  set I : Set ℝ := {t | v₀ + t • w ∈ ball 0 R}
  have hI : IsOpen I := isOpen_ball.preimage (by fun_prop)
  have hI0 : (0 : ℝ) ∈ I := by simpa [I] using hy
  have hφ : (fun t : ℝ => cliffordCoordinates (generalizedTaylorFunction f k)
      (blockScale (firstBlock a b) t (Fin.append x y)) s) = fun t => u (v₀ + t • w) := by
    funext t
    simp only [u, ← hline t, cliffordCoordinatesL2, ← he, ContinuousLinearEquiv.apply_symm_apply]
  have h := iteratedDeriv_line_eqOn (U := ball 0 R) (u := u) isOpen_ball hu v₀ w hI
    (fun t ht => ht) k hI0
  simp only [zero_smul, add_zero] at h
  simp only [generalizedTaylorCoefficient, hφ, h, u]

/-- **`y ↦ T_k(f)(x, y)` is smooth on the axis ball** `{y : (0, y) ∈ B(0, R)}`, in coordinates. -/
theorem contDiffOn_generalizedTaylorCoefficient (k : ℕ) (x : EuclideanPoint a)
    (s : Finset (Fin (a + b))) :
    ContDiffOn ℝ ∞ (fun y : EuclideanPoint b => generalizedTaylorCoefficient f k (Fin.append x y) s)
      {y | (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y) ∈ ball 0 R} := by
  have hg : ContDiff ℝ ∞ fun y : EuclideanPoint b =>
      (euclideanSpaceEquiv (a + b)).symm (Fin.append (0 : EuclideanPoint a) y) := by
    refine (euclideanSpaceEquiv (a + b)).symm.contDiff.comp (contDiff_pi.2 fun i => ?_)
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]; exact contDiff_const
    · simp only [Fin.append_right]; exact contDiff_apply ℝ (fun _ => ℝ) j
  have h := ((contDiffOn_iteratedDirDeriv isOpen_ball
    (contDiffOn_generalizedTaylorFunction_coord ha hb hΩ hf hD hB k s)
    (List.replicate k ((euclideanSpaceEquiv (a + b)).symm (Fin.append x 0)))).comp
      hg.contDiffOn (fun y hy => hy)).div_const (k.factorial : ℝ)
  exact h.congr fun y hy =>
    generalizedTaylorCoefficient_eq_iteratedDirDeriv ha hb hΩ hf hD hB k x hy s

/-- **The coefficients `T_{k,α}(f)` are smooth** ([DSS92, II.5.2, Theorem 5.2.4, p. 270], there real
analytic): for a basis `(P_{k,α})` of `W_k`, `y ↦ T_{k,α}(f)(y)` is smooth on the axis ball
`{y : (0, y) ∈ B(0, R)}`. The coordinates in the basis are a linear function of the values of
`T_k(f)(·, y)` at finitely many points `x` (`exists_finset_ker_eval_eq_bot`), each smooth in `y`. -/
theorem contDiffOn_generalizedTaylorBasisCoeff {ι : Type*} [Fintype ι] (k : ℕ)
    (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k)) (i : ι) :
    ContDiffOn ℝ ∞ (fun y => generalizedTaylorBasisCoeff β f y i)
      {y | (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y) ∈ ball 0 R} := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_ker_eval_eq_bot (generalizedTaylorSpace a b k)
  -- restriction to `S`, injective on `W_k`, and a left inverse
  let Rs : generalizedTaylorSpace a b k →ₗ[ℝ] (S → EuclideanCliffordCoordinates (a + b)) :=
    { toFun := fun w x => (w : EuclideanPoint a → EuclideanCliffordCoordinates (a + b)) x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : LinearMap.ker Rs = ⊥ := LinearMap.ker_eq_bot'.2 fun w hw =>
    hS w fun x hx => congrFun hw ⟨x, hx⟩
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective Rs hker
  let L : (S → EuclideanCliffordCoordinates (a + b)) →ₗ[ℝ] ℝ :=
    (LinearMap.proj i).comp (β.equivFun.toLinearMap.comp G)
  have hL : ContDiff ℝ ∞ L := L.toContinuousLinearMap.contDiff
  have hΦ : ContDiffOn ℝ ∞ (fun y : EuclideanPoint b => fun x : S =>
      generalizedTaylorCoefficient f k (Fin.append x.1 y))
      {y | (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y) ∈ ball 0 R} :=
    contDiffOn_pi.2 fun x => contDiffOn_pi.2 fun s =>
      contDiffOn_generalizedTaylorCoefficient ha hb hΩ hf hD hB k x.1 s
  refine (hL.comp_contDiffOn hΦ).congr fun y hy => ?_
  have hmem := generalizedTaylorCoefficient_mem ha hb hΩ hf hD hB k hy
  rw [generalizedTaylorBasisCoeff_of_mem β f hmem]
  have hR : (fun x : S => generalizedTaylorCoefficient f k (Fin.append x.1 y)) = Rs ⟨_, hmem⟩ := rfl
  simp only [Function.comp_apply, hR, L, LinearMap.comp_apply, ← LinearMap.comp_apply G Rs, hG,
    LinearMap.id_apply, LinearEquiv.coe_coe, Module.Basis.equivFun_apply, LinearMap.proj_apply]

/-- **`y ↦ T_k(f)(x, y)` is real analytic on the axis ball** `{y : (0, y) ∈ B(0, R)}`, in
coordinates: an iterated directional derivative of the analytic `f_k`, along `y ↦ (0, y)`. -/
theorem analyticOnNhd_generalizedTaylorCoefficient (k : ℕ) (x : EuclideanPoint a)
    (s : Finset (Fin (a + b))) :
    AnalyticOnNhd ℝ (fun y : EuclideanPoint b =>
      generalizedTaylorCoefficient f k (Fin.append x y) s)
      {y | (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y) ∈ ball 0 R} := by
  have hn : 2 ≤ a + b := by omega
  have hmono := generalizedTaylorFunction_monogenic ha hb hΩ hf hD hB k
  have hΩe : euclideanSpaceEquiv (a + b) ⁻¹' ((euclideanSpaceEquiv (a + b)).symm ⁻¹'
      ball (0 : EuclideanSpace ℝ (Fin (a + b))) R) = ball 0 R := by ext v; simp
  have han := analyticOnNhd_cliffordCoordinatesL2_of_smoothDirac hn
    (isOpen_ball.preimage (euclideanSpaceEquiv (a + b)).symm.continuous) hmono.1 hmono.2
  rw [hΩe] at han
  have hu : AnalyticOnNhd ℝ (fun v => cliffordCoordinatesL2 (generalizedTaylorFunction f k) v s)
      (ball 0 R) :=
    (ContinuousLinearMap.proj s : EuclideanCliffordCoordinates (a + b) →L[ℝ] ℝ).comp_analyticOnNhd
      han
  have hA : IsOpen {y : EuclideanPoint b |
      (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y) ∈ ball 0 R} :=
    isOpen_ball.preimage (axisEmbedding a b).continuous
  have h := (analyticOnNhd_const (v := ((k.factorial : ℝ))⁻¹)).mul
    (((analyticOnNhd_iteratedDirDeriv hu
      (List.replicate k ((euclideanSpaceEquiv (a + b)).symm (Fin.append x 0)))).comp
      ((axisEmbedding a b).comp_analyticOnNhd analyticOnNhd_id) fun y hy => hy))
  refine h.congr hA fun y hy => ?_
  rw [generalizedTaylorCoefficient_eq_iteratedDirDeriv ha hb hΩ hf hD hB k x hy s]
  simp only [Function.comp_apply, axisEmbedding_apply]
  ring

/-- **The coefficients `T_{k,α}(f)` are real analytic** ([DSS92, II.5.2, Theorem 5.2.4, p. 270]):
for a basis `(P_{k,α})` of `W_k`, `y ↦ T_{k,α}(f)(y)` is real analytic on the axis ball
`{y : (0, y) ∈ B(0, R)}`, a linear function of the values of `T_k(f)(·, y)` at finitely many points
(`exists_finset_ker_eval_eq_bot`), each analytic in `y`. -/
theorem analyticOnNhd_generalizedTaylorBasisCoeff {ι : Type*} [Fintype ι] (k : ℕ)
    (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k)) (i : ι) :
    AnalyticOnNhd ℝ (fun y => generalizedTaylorBasisCoeff β f y i)
      {y | (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y) ∈ ball 0 R} := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_ker_eval_eq_bot (generalizedTaylorSpace a b k)
  let Rs : generalizedTaylorSpace a b k →ₗ[ℝ] (S → EuclideanCliffordCoordinates (a + b)) :=
    { toFun := fun w x => (w : EuclideanPoint a → EuclideanCliffordCoordinates (a + b)) x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : LinearMap.ker Rs = ⊥ := LinearMap.ker_eq_bot'.2 fun w hw =>
    hS w fun x hx => congrFun hw ⟨x, hx⟩
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective Rs hker
  let L : (S → EuclideanCliffordCoordinates (a + b)) →ₗ[ℝ] ℝ :=
    (LinearMap.proj i).comp (β.equivFun.toLinearMap.comp G)
  have hA : IsOpen {y : EuclideanPoint b |
      (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y) ∈ ball 0 R} :=
    isOpen_ball.preimage (axisEmbedding a b).continuous
  have hΦ : AnalyticOnNhd ℝ (fun y : EuclideanPoint b => fun x : S =>
      generalizedTaylorCoefficient f k (Fin.append x.1 y))
      {y | (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y) ∈ ball 0 R} :=
    AnalyticOnNhd.pi fun x => AnalyticOnNhd.pi fun s =>
      analyticOnNhd_generalizedTaylorCoefficient ha hb hΩ hf hD hB k x.1 s
  refine (L.toContinuousLinearMap.comp_analyticOnNhd hΦ).congr hA fun y hy => ?_
  have hmem := generalizedTaylorCoefficient_mem ha hb hΩ hf hD hB k hy
  rw [generalizedTaylorBasisCoeff_of_mem β f hmem]
  have hR : (fun x : S => generalizedTaylorCoefficient f k (Fin.append x.1 y)) = Rs ⟨_, hmem⟩ :=
    rfl
  simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap', hR, L,
    LinearMap.comp_apply, ← LinearMap.comp_apply G Rs, hG, LinearMap.id_apply, LinearEquiv.coe_coe,
    Module.Basis.equivFun_apply, LinearMap.proj_apply]

end Coefficient

end CliffordAnalysis

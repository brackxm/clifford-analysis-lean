/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.DomainCoefficient
public import CliffordAnalysis.GeneralizedTaylor.BasisAnalytic
public import CliffordAnalysis.GeneralizedTaylor.LaurentSeriesAxisComplement

/-!
# The generalized Taylor coefficients on the invariant domain along a basis

For `ℝ^{a+b} = ℝ^a × ℝ^b` and `f` monogenic on an open `Ω` (the source's invariant domain), with
the coefficient `T_k(f)` on `Ω` of `GeneralizedTaylor/DomainCoefficient.lean`: Theorem 5.2.4
of [DSS92, II.5.2, p. 270] at every `y` with `(0, y) ∈ Ω`, the coefficients in a basis of `W_k`
real analytic in `y` there.

* `generalizedTaylorCoefficientDomain_mem` — `T_k(f)(·, y) ∈ W_k` for `(0, y) ∈ Ω`.
* `generalizedTaylorBasisCoeffDomain`, `generalizedTaylorCoefficientDomain_eq_sum_basis`,
  `generalizedTaylorBasisCoeffDomain_unique` — **`T_k(f)(x, y) = ∑_α T_{k,α}(f)(y) P_{k,α}(x)`**,
  the real coefficients unique.
* `analyticOnNhd_generalizedTaylorCoefficientDomain` — `y ↦ T_k(f)(x, y)` is real analytic on
  `{y : (0, y) ∈ Ω}`: near `(0, y₀)` it is the coefficient of the translate by `(0, y₀)`.
* `analyticOnNhd_generalizedTaylorBasisCoeffDomain` — **the `T_{k,α}(f)` are real analytic** on
  `{y : (0, y) ∈ Ω}`.

## Deviations from the source

As on balls (`GeneralizedTaylor/Basis.lean`, `GeneralizedTaylor/BasisAnalytic.lean`):
a real basis of the real span `W_k` and real coefficients, not a basis of `M⁺(p, k; C)` as a right
module; `Ω` need not be connected here. The closing expansion of 5.2.4 into generalized CK
extensions is not carried to `Ω`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric MeasureTheory

namespace CliffordAnalysis

variable {a b : ℕ}

theorem append_sub_append_zero (x : EuclideanPoint a) (y y₀ : EuclideanPoint b) :
    (Fin.append x y : EuclideanPoint (a + b)) - Fin.append 0 y₀ = Fin.append x (y - y₀) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp

open Classical in
/-- **The coefficients of `T_k(f)(·, y)` in a basis of `W_k`** on `Ω`
([DSS92, II.5.2, Theorem 5.2.4, p. 270]): `T_{k,α}(f)(y)`, `0` where `T_k(f)(·, y) ∉ W_k`. -/
def generalizedTaylorBasisCoeffDomain (ha : 0 < a) (hb : 0 < b)
    (Ω : Set (EuclideanPoint (a + b))) {ι : Type*} {k : ℕ}
    (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k))
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (y : EuclideanPoint b)
    (i : ι) : ℝ :=
  if h : (fun x => generalizedTaylorCoefficientDomain ha hb Ω f k (Fin.append x y)) ∈
      generalizedTaylorSpace a b k then β.repr ⟨_, h⟩ i else 0

theorem generalizedTaylorBasisCoeffDomain_of_mem (ha : 0 < a) (hb : 0 < b)
    (Ω : Set (EuclideanPoint (a + b))) {ι : Type*} {k : ℕ}
    (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k))
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) {y : EuclideanPoint b}
    (h : (fun x => generalizedTaylorCoefficientDomain ha hb Ω f k (Fin.append x y)) ∈
      generalizedTaylorSpace a b k) (i : ι) :
    generalizedTaylorBasisCoeffDomain ha hb Ω β f y i = β.repr ⟨_, h⟩ i := by
  unfold generalizedTaylorBasisCoeffDomain
  simp only [h, ↓reduceDIte]

section Basis

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
  {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω)
include ha hb hΩ hf hD

/-- **`T_k(f)(·, y) ∈ W_k`** on `Ω` ([DSS92, II.5.2, Theorem 5.2.4, p. 270]): for `(0, y) ∈ Ω`,
`T_k(f)(·, y)` is the slice at `y` of a polynomial of `M⁺(k)`. -/
theorem generalizedTaylorCoefficientDomain_mem (k : ℕ) {y : EuclideanPoint b}
    (hy : (Fin.append 0 y : EuclideanPoint (a + b)) ∈ Ω) :
    (fun x => generalizedTaylorCoefficientDomain ha hb Ω f k (Fin.append x y)) ∈
      generalizedTaylorSpace a b k := by
  obtain ⟨P, hP, hPeq⟩ := exists_generalizedTaylorCoefficientDomain_eq ha hb hΩ hf hD k hy
  refine (le_iSup (fun y : EuclideanPoint b =>
    (blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k).map (blockSlice y)) y)
      ⟨P, hP, ?_⟩
  funext x
  rw [hPeq x]
  rfl

/-- **Theorem 5.2.4 on `Ω`** ([DSS92, II.5.2, p. 270]): for a basis `(P_{k,α})` of `W_k` and
`(0, y) ∈ Ω`, `T_k(f)(x, y) = ∑_α T_{k,α}(f)(y) P_{k,α}(x)`. -/
theorem generalizedTaylorCoefficientDomain_eq_sum_basis {ι : Type*} [Fintype ι] (k : ℕ)
    (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k)) {y : EuclideanPoint b}
    (hy : (Fin.append 0 y : EuclideanPoint (a + b)) ∈ Ω) (x : EuclideanPoint a) :
    generalizedTaylorCoefficientDomain ha hb Ω f k (Fin.append x y) =
      ∑ i, generalizedTaylorBasisCoeffDomain ha hb Ω β f y i • (β i : EuclideanPoint a → _) x := by
  have hmem := generalizedTaylorCoefficientDomain_mem ha hb hΩ hf hD k hy
  have hsum := congrArg (fun v : generalizedTaylorSpace a b k =>
    (v : EuclideanPoint a → EuclideanCliffordCoordinates (a + b)) x) (β.sum_repr ⟨_, hmem⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply] at hsum
  rw [← hsum]
  simp only [generalizedTaylorBasisCoeffDomain_of_mem ha hb Ω β f hmem]

/-- **The coefficients are unique** on `Ω` ([DSS92, II.5.2, Theorem 5.2.4, p. 270]). -/
theorem generalizedTaylorBasisCoeffDomain_unique {ι : Type*} [Fintype ι] (k : ℕ)
    (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k)) {y : EuclideanPoint b}
    (hy : (Fin.append 0 y : EuclideanPoint (a + b)) ∈ Ω) {c : ι → ℝ}
    (hc : ∀ x, generalizedTaylorCoefficientDomain ha hb Ω f k (Fin.append x y) =
      ∑ i, c i • (β i : EuclideanPoint a → _) x) :
    c = generalizedTaylorBasisCoeffDomain ha hb Ω β f y := by
  classical
  have hmem := generalizedTaylorCoefficientDomain_mem ha hb hΩ hf hD k hy
  have hv : (⟨_, hmem⟩ : generalizedTaylorSpace a b k) = ∑ i, c i • β i := by
    ext x : 2
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply]
    exact hc x
  funext i
  rw [generalizedTaylorBasisCoeffDomain_of_mem ha hb Ω β f hmem, hv, map_sum]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
    Finset.sum_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **`y ↦ T_k(f)(x, y)` is real analytic** on `{y : (0, y) ∈ Ω}` ([DSS92, II.5.2, Theorem 5.2.4,
p. 270]): near `(0, y₀)` it is the coefficient of the translate of `f` by `(0, y₀)`
(`analyticOnNhd_generalizedTaylorCoefficient`). -/
theorem analyticOnNhd_generalizedTaylorCoefficientDomain (k : ℕ) (x : EuclideanPoint a)
    (s : Finset (Fin (a + b))) :
    AnalyticOnNhd ℝ (fun y : EuclideanPoint b =>
      generalizedTaylorCoefficientDomain ha hb Ω f k (Fin.append x y) s)
      {y | (Fin.append 0 y : EuclideanPoint (a + b)) ∈ Ω} := by
  intro y₀ hy₀
  set e := euclideanSpaceEquiv (a + b) with he
  set c : EuclideanPoint (a + b) := Fin.append 0 y₀ with hcdef
  have hc : ∀ i ∈ firstBlock a b, c i = 0 := fun i hi => by
    obtain ⟨l, -, rfl⟩ := Finset.mem_map.1 hi
    simp [hcdef]
  have hU : IsOpen (e ⁻¹' Ω) := hΩ.preimage e.continuous
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hU (e.symm c) (by
    rw [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply]; exact hy₀)
  have hcR : IsAxisBallIn Ω c R := ⟨hc, hball⟩
  obtain ⟨hf', hDf'⟩ := monogenic_comp_add hf hD c
  have hB := ball_zero_subset_preimage_add (Ω := Ω) (c := c) hcR.2
  have hA := analyticOnNhd_generalizedTaylorCoefficient ha hb (isOpen_preimage_add hΩ c) hf' hDf'
    hB k x s
  have h0 : (0 : EuclideanPoint b) ∈
      {y | e.symm (Fin.append 0 y) ∈ ball (0 : EuclideanSpace ℝ (Fin (a + b))) R} := by
    have h00 : (Fin.append (0 : EuclideanPoint a) (0 : EuclideanPoint b) : EuclideanPoint (a + b)) =
        0 := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp
    simp [h00, hR]
  have hcomp : AnalyticAt ℝ (fun y : EuclideanPoint b => generalizedTaylorCoefficient
      (fun z => f (z + c)) k (Fin.append x (y - y₀)) s) y₀ :=
    (hA 0 h0).comp_of_eq (analyticAt_id.sub analyticAt_const) (by simp)
  refine hcomp.congr ?_
  have hcont : Continuous fun y : EuclideanPoint b => e.symm (Fin.append 0 y) :=
    e.symm.continuous.comp continuous_append_zero
  filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds
    (mem_ball_self hR))] with y hy
  have hy' : e.symm (blockScale (firstBlock a b) 0 (Fin.append x y)) ∈ ball (e.symm c) R := by
    rw [blockScale_zero_append]; exact hy
  have hyΩ : blockScale (firstBlock a b) 0 (Fin.append x y) ∈ Ω := by
    have := hball hy'
    rwa [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply] at this
  rw [generalizedTaylorCoefficientDomain_eq ha hb hΩ k hyΩ,
    generalizedTaylorCoefficientOn_eq ha hb hΩ hf hD hcR k hy', generalizedTaylorCoefficientAt,
    hcdef, append_sub_append_zero]

/-- **The coefficients `T_{k,α}(f)` are real analytic** on `{y : (0, y) ∈ Ω}` ([DSS92, II.5.2,
Theorem 5.2.4, p. 270]): they are fixed linear combinations of finitely many values of `T_k(f)`. -/
theorem analyticOnNhd_generalizedTaylorBasisCoeffDomain {ι : Type*} [Fintype ι] (k : ℕ)
    (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k)) (i : ι) :
    AnalyticOnNhd ℝ (fun y => generalizedTaylorBasisCoeffDomain ha hb Ω β f y i)
      {y | (Fin.append 0 y : EuclideanPoint (a + b)) ∈ Ω} := by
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
  have hA : IsOpen {y : EuclideanPoint b | (Fin.append 0 y : EuclideanPoint (a + b)) ∈ Ω} :=
    hΩ.preimage continuous_append_zero
  have hΦ : AnalyticOnNhd ℝ (fun y : EuclideanPoint b => fun x : S =>
      generalizedTaylorCoefficientDomain ha hb Ω f k (Fin.append x.1 y))
      {y | (Fin.append 0 y : EuclideanPoint (a + b)) ∈ Ω} :=
    AnalyticOnNhd.pi fun x => AnalyticOnNhd.pi fun s =>
      analyticOnNhd_generalizedTaylorCoefficientDomain ha hb hΩ hf hD k x.1 s
  refine (L.toContinuousLinearMap.comp_analyticOnNhd hΦ).congr hA fun y hy => ?_
  have hmem := generalizedTaylorCoefficientDomain_mem ha hb hΩ hf hD k hy
  rw [generalizedTaylorBasisCoeffDomain_of_mem ha hb Ω β f hmem]
  have hR : (fun x : S => generalizedTaylorCoefficientDomain ha hb Ω f k (Fin.append x.1 y)) =
      Rs ⟨_, hmem⟩ := rfl
  simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap', hR, L,
    LinearMap.comp_apply, ← LinearMap.comp_apply G Rs, hG, LinearMap.id_apply, LinearEquiv.coe_coe,
    Module.Basis.equivFun_apply, LinearMap.proj_apply]

end Basis

end CliffordAnalysis

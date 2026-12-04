/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.SpinorForms.SpinorFormsSurjectiveSmooth
public import CliffordAnalysis.Harmonic.StarLikeAlmansi

/-!
# The Poincaré lemma for smooth spinor-valued forms, and exactness of the monogenic complex

[DSS92, IV.4, Theorem 4.4, p. 379]: on `Ω = ℝ^m` the de Rham cohomology `H^k(ℝ^m, S)`, `k ≥ 1`,
vanishes, so by Theorem 4.4 the complex of monogenic forms is exact in positive degrees. The
vanishing is the Poincaré lemma, proved here with the radial homotopy
`K w = ι_X (∫₀¹ t^{k−1} w(t x) dt)`, `X = ∑ x_i ∂_{x_i}`, for smooth `Cl_{0,m}`-valued forms:
Cartan's formula `d ι_X + ι_X d = E + k` on `k`-forms (`E` the Euler operator) and
`(E + k) ∫₀¹ t^{k−1} w(t x) dt = w` give `d K + K d = 1`.

* `rayIntegralAddHom`, `coordMulAddHom` — `f ↦ ∫₀¹ 2u^p f(u² x) du` (`rayIntegral`, the weight
  `t^{(p−1)/2}` after `t = u²`) and `f ↦ x_i f` on `C^∞(ℝ^m; Cl_{0,m})`.
* `formContractWith_formDeriv_add_eq` — **Cartan's formula**:
  `(ι_X d + d ι_X) v = E v + k v` coefficientwise on `k`-forms.
* `formDeriv_rayIntegral` — `d` commutes with the ray integral, raising the weight.
* `exists_formDeriv_eq_of_formDeriv_eq_zero` — **the Poincaré lemma**: a closed smooth `k`-form,
  `k ≥ 1`, on `ℝ^m` is `d` of a smooth `(k − 1)`-form.
* `exists_isMonogenicForm_formDeriv_eq_of_closed` — **the complex of monogenic forms on `ℝ^m` is
  exact in positive degrees**: a closed monogenic `(k + 1)`-form is `d` of a monogenic `k`-form,
  `m ≥ 2`, for both middle splittings `M` and `M̃`: the Poincaré lemma followed by
  `exists_isMonogenicForm_formDeriv_eq_smooth`, i.e. `H^{k+1}(M^•(ℝ^m)) ≅ H^{k+1}(ℝ^m, S) = 0`.

## Deviations from the source

The source quotes de Rham's theorem `H^k(Ω, S) ≅ ker d / im d` and does not compute the
cohomology; here only `Ω = ℝ^m` is treated, where it vanishes by the Poincaré lemma. The degree
`0` (the closed monogenic `0`-forms are the constants) is `Smooth/SpinorForms/SpinorFormsDegreeZero.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

open Finset

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-- `J_p` preserves smoothness on `ℝ^m`. -/
theorem CliffordSmooth.rayIntegral {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (p : ℕ) : CliffordSmooth (rayIntegral p f) :=
  cliffordSmoothOn_univ.1 (CliffordSmoothOn.rayIntegral isOpen_univ (starConvex_univ 0)
    (cliffordSmoothOn_univ.2 hf) p)

/-- **The ray integral** on `C^∞(ℝ^m; Cl_{0,m})`, an additive map. -/
noncomputable def rayIntegralAddHom (p : ℕ) :
    smoothCliffordSubmodule m →+ smoothCliffordSubmodule m where
  toFun f := ⟨rayIntegral p f, f.2.rayIntegral p⟩
  map_zero' := by
    refine Subtype.ext (funext fun x => ?_)
    have h := rayIntegral_smul_add (Ω := Set.univ) (starConvex_univ 0)
      (f := fun _ => (0 : EuclideanCliffordAlgebra m)) (g := fun _ => 0)
      (cliffordSmoothOn_const 0 _).continuousOn (cliffordSmoothOn_const 0 _).continuousOn
      (-1) p (Set.mem_univ x)
    simp only [smul_zero, add_zero, neg_smul, one_smul, neg_add_cancel] at h
    exact h
  map_add' f g := by
    refine Subtype.ext (funext fun x => ?_)
    have h := rayIntegral_smul_add (Ω := Set.univ) (starConvex_univ 0)
      (cliffordSmoothOn_univ.2 f.2).continuousOn (cliffordSmoothOn_univ.2 g.2).continuousOn
      1 p (Set.mem_univ x)
    simp only [one_smul] at h
    exact h

theorem coe_rayIntegralAddHom (p : ℕ) (f : smoothCliffordSubmodule m) :
    (rayIntegralAddHom p f : EuclideanPoint m → EuclideanCliffordAlgebra m) =
      rayIntegral p (f : EuclideanPoint m → EuclideanCliffordAlgebra m) := rfl

/-- `f ↦ x_i f` on `C^∞(ℝ^m; Cl_{0,m})`. -/
def coordMulAddHom (i : Fin m) : smoothCliffordSubmodule m →+ smoothCliffordSubmodule m where
  toFun f := ⟨fun y => y i • (f : EuclideanPoint m → EuclideanCliffordAlgebra m) y,
    CliffordSmooth.coord_smul i f.2⟩
  map_zero' := Subtype.ext (funext fun _ => smul_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => smul_add _ _ _)

theorem coe_coordMulAddHom (i : Fin m) (f : smoothCliffordSubmodule m) :
    (coordMulAddHom i f : EuclideanPoint m → EuclideanCliffordAlgebra m) =
      fun y => y i • (f : EuclideanPoint m → EuclideanCliffordAlgebra m) y := rfl

theorem smoothPartialLinear_coordMulAddHom (i j : Fin m) (f : smoothCliffordSubmodule m) :
    ((smoothPartialLinear m i (coordMulAddHom j f) : smoothCliffordSubmodule m) :
      EuclideanPoint m → EuclideanCliffordAlgebra m) =
      fun x => standardBasisVector i j • (f : EuclideanPoint m → EuclideanCliffordAlgebra m) x +
        x j • smoothPartial i (f : EuclideanPoint m → EuclideanCliffordAlgebra m) x := by
  funext x
  rw [smoothPartialLinear_coe, coe_coordMulAddHom]
  exact smoothPartial_coord_smul_apply j i (f.2.differentiable_cliffordCoordinates x)

/-- **Cartan's formula** `ι_X d + d ι_X = E + k`: on the coefficient of `dx_A`,
`(ι_X d v + d ι_X v)_A = E v_A + |A| v_A`. -/
theorem formContractWith_formDeriv_add_eq (v : Finset (Fin m) → smoothCliffordSubmodule m)
    (A : Finset (Fin m)) :
    ((formContractWith coordMulAddHom (formDeriv (smoothPartialLinear m) v) A +
        formDeriv (smoothPartialLinear m) (formContractWith coordMulAddHom v) A :
          smoothCliffordSubmodule m) : EuclideanPoint m → EuclideanCliffordAlgebra m) =
      fun x => smoothEuler (v A : EuclideanPoint m → EuclideanCliffordAlgebra m) x +
        (A.card : ℝ) • (v A : EuclideanPoint m → EuclideanCliffordAlgebra m) x := by
  rw [formDeriv_eq_formWedgeWith,
    formContractWith_formWedgeWith_add _ _ (fun i j hij f => by
      change smoothPartialLinear m i (coordMulAddHom j f) =
        coordMulAddHom j (smoothPartialLinear m i f)
      refine Subtype.ext ?_
      rw [smoothPartialLinear_coordMulAddHom, coe_coordMulAddHom, smoothPartialLinear_coe]
      funext x
      simp [standardBasisVector, hij.symm])]
  funext x
  have hY : ∀ c, ((coordMulAddHom c ((smoothPartialLinear m c).toAddMonoidHom (v A)) :
      smoothCliffordSubmodule m) : EuclideanPoint m → EuclideanCliffordAlgebra m) x =
        x c • smoothPartial c (v A : EuclideanPoint m → EuclideanCliffordAlgebra m) x :=
    fun c => rfl
  have hX : ∀ c, (((smoothPartialLinear m c).toAddMonoidHom (coordMulAddHom c (v A)) :
      smoothCliffordSubmodule m) : EuclideanPoint m → EuclideanCliffordAlgebra m) x =
        (v A : EuclideanPoint m → EuclideanCliffordAlgebra m) x +
          x c • smoothPartial c (v A : EuclideanPoint m → EuclideanCliffordAlgebra m) x := by
    intro c
    have h := congrFun (smoothPartialLinear_coordMulAddHom c c (v A)) x
    simp only [standardBasisVector, Pi.single_eq_same, one_smul] at h
    exact h
  simp only [Submodule.coe_add, Submodule.coe_sum, Pi.add_apply, Finset.sum_apply, hY, hX,
    sum_add_distrib, smoothEuler]
  rw [← sum_sdiff (subset_univ A) (f := fun i => x i • smoothPartial i
    (v A : EuclideanPoint m → EuclideanCliffordAlgebra m) x), sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ]
  abel

/-- `d` passes through the ray integral, raising the weight: `d J_p v = J_{p+2} d v`. -/
theorem formDeriv_rayIntegral (p : ℕ) (v : Finset (Fin m) → smoothCliffordSubmodule m) :
    formDeriv (smoothPartialLinear m) (fun A => rayIntegralAddHom p (v A)) =
      fun B => rayIntegralAddHom (p + 2) (formDeriv (smoothPartialLinear m) v B) := by
  funext B
  rw [formDeriv, formDeriv, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_formSign_smul]
  congr 1
  refine Subtype.ext (funext fun x => ?_)
  rw [smoothPartialLinear_coe, coe_rayIntegralAddHom, coe_rayIntegralAddHom,
    smoothPartialLinear_coe]
  exact smoothPartial_rayIntegral isOpen_univ (starConvex_univ 0)
    (cliffordSmoothOn_univ.2 (v (B.erase i)).2) p i (Set.mem_univ x)

/-- **The Poincaré lemma** for smooth `Cl_{0,m}`-valued forms on `ℝ^m`: a closed `k`-form,
`k ≥ 1`, is `d τ` for the `(k − 1)`-form `τ = ι_X ∫₀¹ t^{k−1} w(t x) dt`. -/
theorem exists_formDeriv_eq_of_formDeriv_eq_zero {k : ℕ} (hk : 1 ≤ k)
    {w : Finset (Fin m) → smoothCliffordSubmodule m} (hw : IsHomogeneousForm k w)
    (hdw : formDeriv (smoothPartialLinear m) w = 0) :
    ∃ τ, IsHomogeneousForm (k - 1) τ ∧ formDeriv (smoothPartialLinear m) τ = w := by
  set Jw : Finset (Fin m) → smoothCliffordSubmodule m :=
    fun A => rayIntegralAddHom (2 * k - 1) (w A) with hJw
  have hJh : IsHomogeneousForm k Jw := fun A hA => by rw [hJw]; simp only [hw A hA, map_zero]
  have hdJ : formDeriv (smoothPartialLinear m) Jw = 0 := by
    rw [hJw, formDeriv_rayIntegral, hdw]
    funext B
    simp only [Pi.zero_apply, map_zero]
  refine ⟨formContractWith coordMulAddHom Jw, fun A hA => ?_, ?_⟩
  · refine sum_eq_zero fun i hi => ?_
    rw [hJh _ (by rw [card_insert_of_notMem (mem_sdiff.1 hi).2]; omega), map_zero, smul_zero]
  · funext A
    have hC := formContractWith_formDeriv_add_eq Jw A
    rw [hdJ] at hC
    have h0 : formContractWith coordMulAddHom (0 : Finset (Fin m) → smoothCliffordSubmodule m) A =
        0 := sum_eq_zero fun _ _ => by rw [Pi.zero_apply, map_zero, smul_zero]
    rw [h0, zero_add] at hC
    refine Subtype.ext ?_
    rw [hC]
    funext x
    by_cases hA : A.card = k
    · rw [hA, hJw]
      have h := smul_rayIntegral_add_smoothEuler isOpen_univ (starConvex_univ 0)
        (cliffordSmoothOn_univ.2 (w A).2) (2 * k - 1) (Set.mem_univ x)
      rw [show (((2 * k - 1 : ℕ) : ℝ) + 1) / 2 = k by
        rw [Nat.cast_sub (by omega)]; push_cast; ring] at h
      rw [coe_rayIntegralAddHom, add_comm]
      exact h
    · rw [hJh A hA, hw A hA]
      simp only [ZeroMemClass.coe_zero, smul_zero, add_zero, Pi.zero_apply]
      have h0' : ∀ i, smoothPartial i (0 : EuclideanPoint m → EuclideanCliffordAlgebra m) x = 0 :=
        fun i => congrFun (smoothPartial_const (n := m) i 0) x
      simp [smoothEuler, h0']

/-- **The complex of monogenic forms on `ℝ^m` is exact in positive degrees**
([DSS92, IV.4, Theorem 4.4, p. 379], with `H^{k+1}(ℝ^m, S) = 0`): for `m ≥ 2`, a closed
monogenic `(k + 1)`-form is `d` of a monogenic `k`-form, for both `M` and `M̃`. -/
theorem exists_isMonogenicForm_formDeriv_eq_of_closed (hm : 2 ≤ m) (b : Bool) {k : ℕ}
    {β : Finset (Fin m) → smoothCliffordSubmodule m}
    (hβ : IsMonogenicForm (smoothPartialLinear m) b (k + 1) β)
    (hdβ : formDeriv (smoothPartialLinear m) β = 0) :
    ∃ μ, IsMonogenicForm (smoothPartialLinear m) b k μ ∧
      formDeriv (smoothPartialLinear m) μ = β := by
  obtain ⟨τ, hτ, hdτ⟩ := exists_formDeriv_eq_of_formDeriv_eq_zero (k := k + 1) (by omega)
    hβ.1.isHomogeneousForm hdβ
  rw [Nat.add_sub_cancel] at hτ
  exact exists_isMonogenicForm_formDeriv_eq_smooth hm b hβ hτ hdτ

end CliffordAnalysis

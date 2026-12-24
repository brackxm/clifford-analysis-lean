/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HodgeDeRhamIrreducibilityLowDimension
public import CliffordAnalysis.Spherical.HodgeDeRhamInequivalence
public import ClassicalAnalysis.Calculus.FiniteDimensionalCurve
public import ClassicalAnalysis.Sphere.SpecialOrthogonal

/-!
# The `O(m)`-modules `H^s_k` are mutually inequivalent for `m ≤ 2`

[DLS11, Theorem 2]: the nonzero `O(m)`-modules `H^s_k` (`formOrthogonalAction`) are mutually
inequivalent. `Spherical/HodgeDeRhamInequivalence.lean` proves it for `m ≥ 3`; here the low
dimensions and the combined statement:

* `hodgeDeRham_inequivalent_one` (`m = 1`), `hodgeDeRham_inequivalent_two` (`m = 2`), and
  `hodgeDeRham_inequivalent'` — **for every `m ≥ 1`, an `O(m)`-equivariant isomorphism
  `H^s_k ≅ H^{s'}_{k'}` between nonzero modules forces `(s, k) = (s', k')`**.

## The argument

The nonzero `H^0_k`, `H^m_k` are `H^0_0 = ℝ`, on which `O(m)` acts trivially, and `H^m_0 = ℝ e_N`,
on which it acts by the determinant; a reflection separates them. For `m = 2`,
`dim H^1_k = 2` separates `H^1_k` from these lines. For `H^1_k ≅ H^1_{k'}` the dimension does not
help. An equivariant map commutes with the generator `D` of the rotors
`s(t) = cos(t/2) + sin(t/2) e₀e₁`, the derivative at `t = 0` of `s(t) P(s̄(t) x s(t)) s̄(t)`,
which is `D P = −L₀₁ P + ½(e₀e₁ P − P e₀e₁)`. The curve `t ↦ s(t) P s̄(t)` stays in the
finite-dimensional `H^1_k` and is differentiable through the point coordinates, so its
derivative lies in `H^1_k` and passes through the equivariant map
(`ClassicalAnalysis.exists_hasDerivAt_of_finiteDimensional`, as in
`Spherical/SpinorMonogenicInequivalence.lean`). On `H^1_k`, `P e₀e₁ = −e₀e₁ P` and
`L₀₁ = −k e₀e₁` (`polynomialAngularMomentum_of_mem_hodgeDeRham_two_one`), so
`D = (k + 1) e₀e₁` and `D² = −(k + 1)²`, which determines `k`.

See the reference key in `references.md`.

-/

@[expose] public section

noncomputable section

open Finset

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-! ## The generator of the rotor conjugation -/

/-- The derivative at `t = 0` of `spinConj (s(t)) P`: `dL(½ eᵢ eⱼ) P − ½ P eᵢ eⱼ`. -/
private def conjGenerator (i j : Fin m) (P : CliffordPolynomial m) : CliffordPolynomial m :=
  polynomialSpinGenerator i j P -
    (1 / 2 : ℝ) • polynomialRightMul (euclideanCliffordGenerator i * euclideanCliffordGenerator j) P

/-- `t ↦ (s(t) P(s̄(t) x s(t)) s̄(t))` has derivative `(conjGenerator i j P)(x)` at `0`, in
coordinates. -/
private theorem hasDerivAt_spinConj_spinRotor {i j : Fin m} (hij : i ≠ j)
    (P : CliffordPolynomial m) (x : EuclideanPoint m) :
    HasDerivAt (fun t => cliffordCoordinates (cliffordPolynomialRealize m
        (spinConj (spinRotor hij t) P)) x)
      (cliffordCoordinates (cliffordPolynomialRealize m (conjGenerator i j P)) x) 0 := by
  set B := euclideanCliffordGenerator i * euclideanCliffordGenerator j
  set MR := cliffordCoordinateMap (LinearMap.mulRight ℝ B)
  set A : ℝ → EuclideanCliffordCoordinates m := fun t =>
    cliffordCoordinates (cliffordPolynomialRealize m (spinActionLinear (spinRotor hij t) P)) x
  have hA := hasDerivAt_spinAction_spinRotor hij P x
  have hc : HasDerivAt (fun t : ℝ => Real.cos (t / 2)) 0 0 :=
    ((hasDerivAt_id' (0 : ℝ)).div_const 2).cos.congr_deriv (by simp)
  have hS : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (1 / 2) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).div_const 2).sin.congr_deriv (by simp)
  have hf := (hc.smul hA).sub (hS.smul (MR.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hA))
  have hfun : (fun t => cliffordCoordinates (cliffordPolynomialRealize m
      (spinConj (spinRotor hij t) P)) x) =
      fun t => Real.cos (t / 2) • A t - Real.sin (t / 2) • MR (A t) := by
    funext t
    simp only [A, MR, spinConj, LinearMap.comp_apply, cliffordPolynomialRealize_polynomialRightMul,
      star_coe_spinRotor, cliffordCoordinates_apply]
    rw [cliffordCoordinateMap_apply, LinearMap.mulRight_apply, mul_sub, mul_smul_comm, mul_one,
      mul_smul_comm, map_sub, map_smul, map_smul]
  have hA0 : cliffordPolynomialRealize m (spinActionLinear (spinRotor hij 0) P) x =
      cliffordPolynomialRealize m P x := by
    simp only [spinActionLinear_apply, cliffordPolynomialRealize_cliffordLinearSubst,
      linearSubstMap_spinMatrix_spinRotor, planeRotation_zero, coe_spinRotor, zero_div,
      Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
  rw [hfun]
  refine hf.congr_deriv ?_
  simp only [Function.comp_apply, zero_div, Real.cos_zero, Real.sin_zero, one_smul,
    zero_smul, add_zero, zero_add]
  simp only [conjGenerator, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply,
    cliffordPolynomialRealize_polynomialRightMul, MR, cliffordCoordinates_apply,
    cliffordCoordinateMap_apply, LinearMap.mulRight_apply]
  rw [hA0]

/-- The point-coordinate functional `P ↦` the `A`-th coordinate of `P(x)`. -/
private def pointCoordinate (p : EuclideanPoint m × Finset (Fin m)) :
    CliffordPolynomial m →ₗ[ℝ] ℝ :=
  LinearMap.proj p.2 ∘ₗ (euclideanCliffordCoordinateEquiv m).toLinearMap ∘ₗ
    LinearMap.proj p.1 ∘ₗ cliffordPolynomialRealize m

private theorem eq_zero_of_pointCoordinate {P : CliffordPolynomial m}
    (h : ∀ p, pointCoordinate p P = 0) : P = 0 := by
  refine cliffordPolynomialRealize_injective m ?_
  rw [map_zero]
  funext x
  refine (euclideanCliffordCoordinateEquiv m).injective ?_
  funext A
  simpa [pointCoordinate] using h (x, A)

private theorem hasDerivAt_pointCoordinate_spinConj {i j : Fin m} (hij : i ≠ j)
    (P : CliffordPolynomial m) (p : EuclideanPoint m × Finset (Fin m)) :
    HasDerivAt (fun t => pointCoordinate p (spinConj (spinRotor hij t) P))
      (pointCoordinate p (conjGenerator i j P)) 0 := by
  have h := hasDerivAt_pi.mp (hasDerivAt_spinConj_spinRotor hij P p.1) p.2
  simp only [cliffordCoordinates_apply] at h
  exact h

/-- **An equivariant map commutes with the generator**: for a finite-dimensional `W` kept by the
conjugations `spinConj s` and a linear `T : W → Cl_m[x]` commuting with them, `D` keeps `W` and
`T D = D T` on `W`. -/
private theorem conjGenerator_mem_and_commute {W : Submodule ℝ (CliffordPolynomial m)}
    [FiniteDimensional ℝ W]
    (hW : ∀ s : spinGroup (euclideanQuadraticForm m), ∀ P ∈ W, spinConj s P ∈ W)
    (T : W →ₗ[ℝ] CliffordPolynomial m)
    (hT : ∀ (s : spinGroup (euclideanQuadraticForm m)) (P : CliffordPolynomial m) (hP : P ∈ W),
      T ⟨spinConj s P, hW s P hP⟩ = spinConj s (T ⟨P, hP⟩))
    {i j : Fin m} (hij : i ≠ j) {P : CliffordPolynomial m} (hP : P ∈ W) :
    ∃ hD : conjGenerator i j P ∈ W, T ⟨_, hD⟩ = conjGenerator i j (T ⟨P, hP⟩) := by
  obtain ⟨w, -, hw⟩ := exists_hasDerivAt_of_finiteDimensional (⊤ : Submodule ℝ W)
    (fun p => pointCoordinate p ∘ₗ W.subtype)
    (fun w _ h => Subtype.ext (eq_zero_of_pointCoordinate fun p => by
      simpa only [LinearMap.comp_apply, Submodule.subtype_apply] using h p))
    (γ := fun t => (⟨spinConj (spinRotor hij t) P, hW _ P hP⟩ : W))
    (D := fun p => pointCoordinate p (conjGenerator i j P))
    (fun _ => Submodule.mem_top) (fun p => by
      simp only [LinearMap.comp_apply, Submodule.subtype_apply]
      exact hasDerivAt_pointCoordinate_spinConj hij P p)
  have hGw : conjGenerator i j P = w := sub_eq_zero.mp <| eq_zero_of_pointCoordinate fun p => by
    rw [map_sub, (hasDerivAt_pointCoordinate_spinConj hij P p).unique
      (hw (pointCoordinate p ∘ₗ W.subtype)), LinearMap.comp_apply, Submodule.subtype_apply,
      sub_self]
  have hD : conjGenerator i j P ∈ W := hGw ▸ w.2
  have hDw : (⟨_, hD⟩ : W) = w := Subtype.ext hGw
  refine ⟨hD, sub_eq_zero.mp <| eq_zero_of_pointCoordinate fun p => ?_⟩
  have h1 := hw (pointCoordinate p ∘ₗ T)
  have h2 := hasDerivAt_pointCoordinate_spinConj hij (T ⟨P, hP⟩) p
  have hfun : (fun t => (pointCoordinate p ∘ₗ T)
      (⟨spinConj (spinRotor hij t) P, hW _ P hP⟩ : W)) =
      fun t => pointCoordinate p (spinConj (spinRotor hij t) (T ⟨P, hP⟩)) :=
    funext fun t => by rw [LinearMap.comp_apply, hT]
  rw [hfun] at h1
  rw [map_sub, hDw]
  exact sub_eq_zero.mpr (h1.unique h2)

/-! ## The plane: `D² = −(k + 1)²` on `H^1_k` -/

local notation "𝔢₀" => euclideanCliffordGenerator (0 : Fin 2)
local notation "𝔢₁" => euclideanCliffordGenerator (1 : Fin 2)
local notation "𝓗¹" => hodgeDeRhamSubmodule 2 1

/-- `D = (k + 1) e₀e₁` on `H^1_k(ℝ²)`. -/
private theorem conjGenerator_of_mem {k : ℕ} {P : CliffordPolynomial 2}
    (hP : P ∈ hodgeDeRhamSubmodule 2 1 k) :
    conjGenerator 0 1 P = ((k : ℝ) + 1) • ((𝔢₀ * 𝔢₁) • P) := by
  rw [conjGenerator, polynomialSpinGenerator,
    polynomialAngularMomentum_of_mem_hodgeDeRham_two_one hP,
    polynomialRightMul_planeBivector_of_mem hP]
  generalize (𝔢₀ * 𝔢₁) • P = Q
  module

/-- `D² = −(k + 1)²` on `H^1_k(ℝ²)`. -/
private theorem conjGenerator_conjGenerator_of_mem {k : ℕ} {P : CliffordPolynomial 2}
    (hP : P ∈ hodgeDeRhamSubmodule 2 1 k)
    (hDP : conjGenerator 0 1 P ∈ hodgeDeRhamSubmodule 2 1 k) :
    conjGenerator 0 1 (conjGenerator 0 1 P) = (-((k : ℝ) + 1) ^ 2) • P := by
  rw [conjGenerator_of_mem hDP, conjGenerator_of_mem hP, smul_comm (𝔢₀ * 𝔢₁) ((k : ℝ) + 1),
    smul_smul, smul_smul (𝔢₀ * 𝔢₁), planeBivector_mul_self, neg_smul, one_smul, smul_neg,
    ← neg_smul, sq]

/-- **`H^1_k(ℝ²) ≅ H^1_{k'}(ℝ²)` equivariantly forces `k = k'`.** -/
private theorem eq_of_equivariant_two_one {k k' : ℕ}
    (e : hodgeDeRhamSubmodule 2 1 k ≃ₗ[ℝ] hodgeDeRhamSubmodule 2 1 k')
    (he : ∀ (A : Matrix.orthogonalGroup (Fin 2) ℝ) (P : hodgeDeRhamSubmodule 2 1 k),
      (e ⟨formOrthogonalAction A P, formOrthogonalAction_mem_hodgeDeRham A P.2⟩ :
        CliffordPolynomial 2) = formOrthogonalAction A (e P)) :
    k = k' := by
  set T : (𝓗¹ k) →ₗ[ℝ] CliffordPolynomial 2 := (𝓗¹ k').subtype ∘ₗ e.toLinearMap
  have hW : ∀ s : spinGroup (euclideanQuadraticForm 2), ∀ P ∈ (𝓗¹ k), spinConj s P ∈ (𝓗¹ k) :=
    fun s P hP => by
      rw [spinConj_eq_formOrthogonalAction]
      exact formOrthogonalAction_mem_hodgeDeRham _ hP
  have hT : ∀ (s : spinGroup (euclideanQuadraticForm 2)) (P : CliffordPolynomial 2)
      (hP : P ∈ (𝓗¹ k)),
      T ⟨spinConj s P, hW s P hP⟩ = spinConj s (T ⟨P, hP⟩) := fun s P hP => by
    rw [show (⟨spinConj s P, hW s P hP⟩ : (𝓗¹ k)) =
        ⟨formOrthogonalAction (spinOrthogonal s)⁻¹ P, formOrthogonalAction_mem_hodgeDeRham _ hP⟩
        from Subtype.ext (spinConj_eq_formOrthogonalAction s P),
      spinConj_eq_formOrthogonalAction]
    exact he _ ⟨P, hP⟩
  have hTmem : ∀ x : (𝓗¹ k), T x ∈ (𝓗¹ k') := fun x => (e x).2
  have hH0 : hodgeDeRhamSubmodule 2 1 k ≠ ⊥ := fun h => by
    have := finrank_hodgeDeRham_two_one k
    rw [show hodgeDeRhamSubmodule 2 1 k = ⊥ from h, finrank_bot] at this
    exact absurd this (by norm_num)
  obtain ⟨P, hP, hP0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hH0
  have hij : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨hDP, hTD⟩ := conjGenerator_mem_and_commute hW T hT hij hP
  obtain ⟨hDDP, hTDD⟩ := conjGenerator_mem_and_commute hW T hT hij hDP
  have hDTP : conjGenerator 0 1 (T ⟨P, hP⟩) ∈ (𝓗¹ k') := hTD ▸ hTmem _
  have hsub : (⟨_, hDDP⟩ : (𝓗¹ k)) = (-((k : ℝ) + 1) ^ 2) • (⟨P, hP⟩ : (𝓗¹ k)) :=
    Subtype.ext (conjGenerator_conjGenerator_of_mem hP hDP)
  rw [hTD, hsub, map_smul, conjGenerator_conjGenerator_of_mem (hTmem _) hDTP] at hTDD
  have hTP0 : T ⟨P, hP⟩ ≠ 0 := by
    intro h0
    apply hP0
    have h1 : e ⟨P, hP⟩ = 0 := Subtype.ext h0
    rw [← map_zero e] at h1
    exact congrArg Subtype.val (e.injective h1)
  have h2 : (-((k : ℝ) + 1) ^ 2 - -((k' : ℝ) + 1) ^ 2) • T ⟨P, hP⟩ = 0 := by
    linear_combination (norm := module) hTDD
  have h3 := (smul_eq_zero.1 h2).resolve_right hTP0
  have h4 : ((k : ℝ) + 1) ^ 2 = ((k' : ℝ) + 1) ^ 2 := by linarith
  have h5 := (sq_eq_sq₀ (by positivity) (by positivity)).1 h4
  exact_mod_cast (by linarith : (k : ℝ) = k')

/-! ## The extreme degrees -/

/-- An equivariant isomorphism between nonzero modules on which one `A` acts by two different
scalars is impossible. -/
private theorem false_of_equivariant_of_smul {s k s' k' : ℕ}
    (hne : hodgeDeRhamSubmodule m s k ≠ ⊥)
    (e : hodgeDeRhamSubmodule m s k ≃ₗ[ℝ] hodgeDeRhamSubmodule m s' k')
    (he : ∀ (A : Matrix.orthogonalGroup (Fin m) ℝ) (P : hodgeDeRhamSubmodule m s k),
      (e ⟨formOrthogonalAction A P, formOrthogonalAction_mem_hodgeDeRham A P.2⟩ :
        CliffordPolynomial m) = formOrthogonalAction A (e P))
    (A : Matrix.orthogonalGroup (Fin m) ℝ) {c c' : ℝ} (hc : c ≠ c')
    (hA : ∀ P ∈ hodgeDeRhamSubmodule m s k, formOrthogonalAction A P = c • P)
    (hA' : ∀ P ∈ hodgeDeRhamSubmodule m s' k', formOrthogonalAction A P = c' • P) : False := by
  obtain ⟨P, hP, hP0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  set x : hodgeDeRhamSubmodule m s k := ⟨P, hP⟩
  have h1 : (⟨formOrthogonalAction A x, formOrthogonalAction_mem_hodgeDeRham A x.2⟩ :
      hodgeDeRhamSubmodule m s k) = c • x := Subtype.ext (hA P hP)
  have h2 : c • ((e x : hodgeDeRhamSubmodule m s' k') : CliffordPolynomial m) =
      c' • ((e x : hodgeDeRhamSubmodule m s' k') : CliffordPolynomial m) := by
    have h := he A x
    rw [h1, map_smul, hA' _ (e x).2] at h
    exact h
  have h3 : (c - c') • ((e x : hodgeDeRhamSubmodule m s' k') : CliffordPolynomial m) = 0 := by
    linear_combination (norm := module) h2
  have h4 := (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hc)
  apply hP0
  have h5 : e x = 0 := Subtype.ext h4
  rw [← map_zero e] at h5
  exact congrArg Subtype.val (e.injective h5)

/-- A nonzero `H^s_k` with `s = 0` or `s = m` has `k = 0`. -/
private theorem eq_zero_of_ne_bot_of_extreme {s k : ℕ} (hne : hodgeDeRhamSubmodule m s k ≠ ⊥)
    (hs : s = 0 ∨ s = m) : k = 0 := by
  by_contra hk
  rcases hs with rfl | rfl
  · exact hne (hodgeDeRhamSubmodule_zero_left_eq_bot hk)
  · exact hne (hodgeDeRhamSubmodule_self_eq_bot hk)

/-- `H^0_0 ≇ H^m_0` and `H^m_0 ≇ H^0_0`, `m ≥ 1`: a reflection acts by `1` and by `−1`. -/
private theorem false_of_equivariant_zero_self (hm : 1 ≤ m) {s s' : ℕ}
    (hss : s = 0 ∧ s' = m ∨ s = m ∧ s' = 0)
    (hne : hodgeDeRhamSubmodule m s 0 ≠ ⊥)
    (e : hodgeDeRhamSubmodule m s 0 ≃ₗ[ℝ] hodgeDeRhamSubmodule m s' 0)
    (he : ∀ (A : Matrix.orthogonalGroup (Fin m) ℝ) (P : hodgeDeRhamSubmodule m s 0),
      (e ⟨formOrthogonalAction A P, formOrthogonalAction_mem_hodgeDeRham A P.2⟩ :
        CliffordPolynomial m) = formOrthogonalAction A (e P)) : False := by
  set R := coordinateReflection (⟨0, hm⟩ : Fin m)
  have hdet : (R : Matrix (Fin m) (Fin m) ℝ).det = -1 := det_reflectionOrthogonal _
  have h0 : ∀ P ∈ hodgeDeRhamSubmodule m 0 0, formOrthogonalAction R P = (1 : ℝ) • P :=
    fun P hP => by rw [one_smul]; exact formOrthogonalAction_of_mem_hodgeDeRham_zero_zero R hP
  have hm' : ∀ P ∈ hodgeDeRhamSubmodule m m 0, formOrthogonalAction R P = (-1 : ℝ) • P :=
    fun P hP => by rw [← hdet]; exact formOrthogonalAction_of_mem_hodgeDeRham_self_zero R hP
  rcases hss with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact false_of_equivariant_of_smul hne e he R (by norm_num) h0 hm'
  · exact false_of_equivariant_of_smul hne e he R (by norm_num) hm' h0

/-! ## Inequivalence for `m ≤ 2` -/

/-- **[DLS11, Theorem 2] for `m = 1`**: the nonzero `O(1)`-modules `H^s_k(ℝ)`, `H^0_0` (trivial)
and `H^1_0` (the determinant), are inequivalent. -/
theorem hodgeDeRham_inequivalent_one {s k s' k' : ℕ}
    (hne : hodgeDeRhamSubmodule 1 s k ≠ ⊥) (hne' : hodgeDeRhamSubmodule 1 s' k' ≠ ⊥)
    (e : hodgeDeRhamSubmodule 1 s k ≃ₗ[ℝ] hodgeDeRhamSubmodule 1 s' k')
    (he : ∀ (A : Matrix.orthogonalGroup (Fin 1) ℝ) (P : hodgeDeRhamSubmodule 1 s k),
      (e ⟨formOrthogonalAction A P, formOrthogonalAction_mem_hodgeDeRham A P.2⟩ :
        CliffordPolynomial 1) = formOrthogonalAction A (e P)) :
    s = s' ∧ k = k' := by
  have hs : s ≤ 1 := by
    by_contra h
    exact hne (hodgeDeRhamSubmodule_eq_bot_of_lt (by omega))
  have hs' : s' ≤ 1 := by
    by_contra h
    exact hne' (hodgeDeRhamSubmodule_eq_bot_of_lt (by omega))
  have hk := eq_zero_of_ne_bot_of_extreme hne (by omega)
  have hk' := eq_zero_of_ne_bot_of_extreme hne' (by omega)
  subst hk hk'
  refine ⟨?_, rfl⟩
  by_contra hss
  exact false_of_equivariant_zero_self le_rfl (by omega) hne e he

/-- **[DLS11, Theorem 2] for `m = 2`**: the nonzero `O(2)`-modules `H^s_k(ℝ²)` are mutually
inequivalent. `H^0_0` and `H^2_0` are lines, separated by a reflection, and `dim H^1_k = 2`; on
`H^1_k` the generator `D` of the rotations has `D² = −(k + 1)²`, and an equivariant map commutes
with it. -/
theorem hodgeDeRham_inequivalent_two {s k s' k' : ℕ}
    (hne : hodgeDeRhamSubmodule 2 s k ≠ ⊥) (hne' : hodgeDeRhamSubmodule 2 s' k' ≠ ⊥)
    (e : hodgeDeRhamSubmodule 2 s k ≃ₗ[ℝ] hodgeDeRhamSubmodule 2 s' k')
    (he : ∀ (A : Matrix.orthogonalGroup (Fin 2) ℝ) (P : hodgeDeRhamSubmodule 2 s k),
      (e ⟨formOrthogonalAction A P, formOrthogonalAction_mem_hodgeDeRham A P.2⟩ :
        CliffordPolynomial 2) = formOrthogonalAction A (e P)) :
    s = s' ∧ k = k' := by
  have hs : s ≤ 2 := by
    by_contra h
    exact hne (hodgeDeRhamSubmodule_eq_bot_of_lt (by omega))
  have hs' : s' ≤ 2 := by
    by_contra h
    exact hne' (hodgeDeRhamSubmodule_eq_bot_of_lt (by omega))
  -- the lines `H^0_k`, `H^2_k` have dimension `≤ 1`
  have hline : ∀ {t j : ℕ}, (t = 0 ∨ t = 2) →
      Module.finrank ℝ (hodgeDeRhamSubmodule 2 t j) ≠ 2 := fun {t j} ht h => by
    have hd := finrank_hodgeDeRhamSubmodule le_rfl (by omega : t ≤ 2) j
    rw [h, hodgeDeRhamDim, ite_eq_left (by omega)] at hd
    split_ifs at hd <;> norm_num at hd
  by_cases h1 : s = 1
  · subst h1
    by_cases h1' : s' = 1
    · subst h1'
      exact ⟨rfl, eq_of_equivariant_two_one e he⟩
    · exact absurd (e.finrank_eq.symm.trans (finrank_hodgeDeRham_two_one k))
        (hline (by omega))
  · by_cases h1' : s' = 1
    · subst h1'
      exact absurd (e.finrank_eq.trans (finrank_hodgeDeRham_two_one k')) (hline (by omega))
    · have hk := eq_zero_of_ne_bot_of_extreme hne (by omega)
      have hk' := eq_zero_of_ne_bot_of_extreme hne' (by omega)
      subst hk hk'
      refine ⟨?_, rfl⟩
      by_contra hss
      exact false_of_equivariant_zero_self (by norm_num) (by omega) hne e he

/-- **[DLS11, Theorem 2]: the nonzero `O(m)`-modules `H^s_k` are mutually inequivalent**, every
`m ≥ 1`: an `O(m)`-equivariant linear isomorphism `H^s_k ≅ H^{s'}_{k'}` between nonzero ones forces
`(s, k) = (s', k')` (`hodgeDeRham_inequivalent_one`, `hodgeDeRham_inequivalent_two`,
`hodgeDeRham_inequivalent`). -/
theorem hodgeDeRham_inequivalent' (hm : 1 ≤ m) {s k s' k' : ℕ}
    (hne : hodgeDeRhamSubmodule m s k ≠ ⊥) (hne' : hodgeDeRhamSubmodule m s' k' ≠ ⊥)
    (e : hodgeDeRhamSubmodule m s k ≃ₗ[ℝ] hodgeDeRhamSubmodule m s' k')
    (he : ∀ (A : Matrix.orthogonalGroup (Fin m) ℝ) (P : hodgeDeRhamSubmodule m s k),
      (e ⟨formOrthogonalAction A P, formOrthogonalAction_mem_hodgeDeRham A P.2⟩ :
        CliffordPolynomial m) = formOrthogonalAction A (e P)) :
    s = s' ∧ k = k' := by
  rcases Nat.lt_or_ge m 3 with h3 | h3
  · interval_cases m
    · exact hodgeDeRham_inequivalent_one hne hne' e he
    · exact hodgeDeRham_inequivalent_two hne hne' e he
  · exact hodgeDeRham_inequivalent h3 hne hne' e he

end CliffordAnalysis

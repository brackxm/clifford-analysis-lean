/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The Skolem–Noether theorem for complex matrix algebras

An injective algebra map `φ : ℂ(n) → ℂ(n')` between matrix algebras of the same size is
conjugation by a bijective `P`, `φ(B) P = P B` (`exists_bijective_mul_eq`); for `n = n'`, every
injective algebra endomorphism of `ℂ(N)` is inner (`exists_isUnit_mul_eq`). mathlib has no
Skolem–Noether theorem; the matrix case is proved directly. `P` has `j`-th column `φ(E_{j j₀}) v`
for a nonzero `v = φ(E_{j₀ j₀}) u`; it intertwines because `B E_{j j₀} = ∑ₖ B_{kj} E_{k j₀}`, and it
is injective because its kernel is invariant under every matrix, the column `j₀` being `v ≠ 0`.

Two nonzero matrices `X`, `Y` have `X E Y ≠ 0` for some matrix unit `E`
(`exists_matrix_mul_mul_ne_zero`): the matrix algebra is prime.  The left ideal `K(N) P` of a
primitive `P`, `P K(N) P = K P ≠ 0`, has dimension `N` (`finrank_range_mulRight_of_primitive`).

It is Clifford-free, used for the spinor representations (`Euclidean/OddSpinorEquivalence.lean`,
`Euclidean/FockHermitian.lean`) and for the spinor monogenics (`Spherical/
SpinorMonogenicLowDimension.lean`).
-/

@[expose] public section

noncomputable section

open Matrix

namespace ClassicalAnalysis

/-- **The Skolem–Noether theorem for matrix algebras**: an injective algebra map
`φ : ℂ(n) → ℂ(n')`, `#n = #n'`, is conjugation by a bijective `P`, `φ(B) P = P B`; the `j`-th
column of `P` is `φ(E_{j j₀}) v` for a nonzero `v = φ(E_{j₀ j₀}) u`. -/
theorem exists_bijective_mul_eq {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] (hcard : Fintype.card n = Fintype.card n')
    (φ : Matrix n n ℂ →ₐ[ℂ] Matrix n' n' ℂ) (hφ : Function.Injective φ) :
    ∃ P : Matrix n' n ℂ, Function.Bijective P.mulVec ∧ ∀ B, φ B * P = P * B := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨j₀⟩⟩
  · have : IsEmpty n' := Fintype.card_eq_zero_iff.mp (hcard ▸ Fintype.card_eq_zero)
    exact ⟨0, ⟨fun x y _ => Subsingleton.elim x y, fun y => ⟨0, Subsingleton.elim _ _⟩⟩,
      fun B => Subsingleton.elim _ _⟩
  set E : n → Matrix n n ℂ := fun j => single j j₀ 1
  have hF : φ (E j₀) ≠ 0 := fun h => by
    have := hφ (h.trans (map_zero φ).symm)
    have h00 := congrFun (congrFun this j₀) j₀
    simp [E, single] at h00
  obtain ⟨u, hu⟩ : ∃ u, φ (E j₀) *ᵥ u ≠ 0 := by
    by_contra! h
    exact hF (Matrix.toLin'.injective (LinearMap.ext fun u => by simpa using h u))
  set v := φ (E j₀) *ᵥ u
  set P : Matrix n' n ℂ := Matrix.of fun i j => (φ (E j) *ᵥ v) i
  have hBE : ∀ (B : Matrix n n ℂ) j, B * E j = ∑ k, B k j • E k := by
    intro B j
    ext a b
    simp only [E, Matrix.mul_apply, single, of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    by_cases hb : j₀ = b
    · simp [hb]
    · simp [hb]
  have hint : ∀ B, φ B * P = P * B := by
    intro B
    ext i j
    have h1 : (φ B * P) i j = (φ (B * E j) *ᵥ v) i := by
      rw [map_mul, ← mulVec_mulVec]
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, P, of_apply]
    rw [h1, hBE, map_sum, Matrix.sum_mulVec, Finset.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  have hinj : Function.Injective P.mulVec := by
    intro x y hxy
    by_contra hne
    have hw : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hP0 : P *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
    obtain ⟨a, ha⟩ : ∃ a, (x - y) a ≠ 0 := by
      by_contra! h
      exact hw (funext h)
    set B : Matrix n n ℂ := ((x - y) a)⁻¹ • single j₀ a 1
    have hBw : B *ᵥ (x - y) = Pi.single j₀ 1 := by
      rw [smul_mulVec, single_mulVec, one_mul]
      funext i
      by_cases hi : i = j₀
      · subst hi
        simpa using inv_mul_cancel₀ ha
      · simp [hi]
    have hEE : E j₀ * E j₀ = E j₀ := by simp [E, single_mul_single_same]
    have hcol : P *ᵥ Pi.single j₀ 1 = v := by
      rw [mulVec_single_one]
      change φ (E j₀) *ᵥ (φ (E j₀) *ᵥ u) = v
      rw [mulVec_mulVec, ← map_mul, hEE]
    apply hu
    rw [← hcol, ← hBw, mulVec_mulVec, ← hint, ← mulVec_mulVec, hP0, mulVec_zero]
  refine ⟨P, ⟨hinj, ?_⟩, hint⟩
  have hd : Module.finrank ℂ (n → ℂ) = Module.finrank ℂ (n' → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, hcard]
  have := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := Matrix.toLin' P)).mp fun x y h => hinj (by rwa [Matrix.toLin'_apply,
      Matrix.toLin'_apply] at h)
  intro y
  obtain ⟨x, hx⟩ := this y
  exact ⟨x, by rwa [Matrix.toLin'_apply] at hx⟩

/-- **Every injective algebra endomorphism of `ℂ(N)` is inner**: `φ(B) P = P B` for an invertible
`P`. -/
theorem exists_isUnit_mul_eq {N : ℕ}
    (φ : Matrix (Fin N) (Fin N) ℂ →ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ) (hφ : Function.Injective φ) :
    ∃ P : Matrix (Fin N) (Fin N) ℂ, IsUnit P ∧ ∀ B, φ B * P = P * B := by
  obtain ⟨P, hP, h⟩ := exists_bijective_mul_eq rfl φ hφ
  exact ⟨P, mulVec_injective_iff_isUnit.mp hP.1, h⟩

/-- Two nonzero square matrices `X`, `Y` have `X E Y ≠ 0` for a matrix unit `E`. -/
theorem exists_matrix_mul_mul_ne_zero {N : Type*} [Fintype N] [DecidableEq N]
    {X Y : Matrix N N ℂ} (hX : X ≠ 0) (hY : Y ≠ 0) : ∃ E : Matrix N N ℂ, X * E * Y ≠ 0 := by
  obtain ⟨a, b, hab⟩ : ∃ a b, X a b ≠ 0 := by
    by_contra h
    push Not at h
    exact hX (Matrix.ext h)
  obtain ⟨p, q, hpq⟩ : ∃ p q, Y p q ≠ 0 := by
    by_contra h
    push Not at h
    exact hY (Matrix.ext h)
  refine ⟨Matrix.single b p 1, fun h => ?_⟩
  have h1 := congrFun (congrFun h a) q
  rw [Matrix.mul_apply, Finset.sum_eq_single p (fun l _ hl => by simp [hl])
      (fun h => absurd (Finset.mem_univ p) h)] at h1
  simp only [Matrix.mul_single_apply_same, mul_one, Matrix.zero_apply] at h1
  exact mul_ne_zero hab hpq h1

/-- **The left ideal of a primitive matrix has dimension `N`**: for a nonzero `P ∈ K(N)` with
`P K(N) P = K P`, the left ideal `K(N) P = {X P}` has dimension `N`.  The relation for the matrix
unit `E_{j₀ i₀}`, `P_{i₀ j₀} ≠ 0`, gives `P_{a j₀} P_{i₀ b} = P_{i₀ j₀} P_{a b}`, so
`P = u vᵀ` with `v_{j₀} = 1`, every `X P = (X u) vᵀ` and `X P ↦ (X P)_{· j₀}` is bijective. -/
theorem finrank_range_mulRight_of_primitive {K : Type*} [Field K] {N : Type*} [Fintype N]
    [DecidableEq N] {P : Matrix N N K} (hP0 : P ≠ 0)
    (hprim : ∀ M : Matrix N N K, ∃ z : K, P * M * P = z • P) :
    Module.finrank K (LinearMap.range (LinearMap.mulRight K P)) = Fintype.card N := by
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j, P i j ≠ 0 := by
    by_contra h
    exact hP0 (Matrix.ext fun i j => not_ne_iff.mp fun hne => h ⟨i, j, hne⟩)
  obtain ⟨z, hz⟩ := hprim (Matrix.single j₀ i₀ 1)
  have hentry : ∀ a b, P a j₀ * P i₀ b = z * P a b := fun a b => by
    have := congrFun (congrFun hz a) b
    simpa [Matrix.mul_apply, Matrix.single_apply, Finset.sum_ite_eq', Finset.sum_ite_eq,
      ite_and] using this
  have hz' : z = P i₀ j₀ := by
    have := hentry i₀ j₀
    exact (mul_right_cancel₀ hij this).symm
  -- `P = u vᵀ`, `v j₀ = 1`
  set v : N → K := fun b => P i₀ b / P i₀ j₀
  have hPuv : ∀ a b, P a b = P a j₀ * v b := fun a b => by
    simp only [v]
    rw [mul_div_assoc', eq_div_iff hij, hentry, hz', mul_comm]
  have hv : v j₀ = 1 := div_self hij
  -- the column `j₀`
  let col : LinearMap.range (LinearMap.mulRight K P) →ₗ[K] N → K :=
    { toFun := fun Y a => (Y : Matrix N N K) a j₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hY : ∀ Y : LinearMap.range (LinearMap.mulRight K P), ∀ a b,
      (Y : Matrix N N K) a b = (Y : Matrix N N K) a j₀ * v b := by
    rintro ⟨_, X, rfl⟩ a b
    simp only [LinearMap.mulRight_apply, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by rw [hPuv c b, mul_assoc]
  have hinj : Function.Injective col := fun Y Y' h => Subtype.ext <| Matrix.ext fun a b => by
    rw [hY Y, hY Y']
    exact congrArg (· * v b) (congrFun h a)
  have hsurj : Function.Surjective col := fun w => by
    refine ⟨⟨Matrix.vecMulVec w v, Matrix.vecMulVec w (Pi.single i₀ (P i₀ j₀)⁻¹), ?_⟩, ?_⟩
    · ext a b
      simp only [LinearMap.mulRight_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        Pi.single_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [hPuv i₀ b, ← mul_assoc, mul_assoc (w a), inv_mul_cancel₀ hij, mul_one]
    · funext a
      show w a * v j₀ = w a
      rw [hv, mul_one]
  rw [(LinearEquiv.ofBijective col ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fintype_fun_eq_card]

end ClassicalAnalysis

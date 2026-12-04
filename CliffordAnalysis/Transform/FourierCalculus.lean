/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.Fourier
public import CliffordAnalysis.FunctionTheory.CK.CKSpatialPrimitive

/-!
# Calculation rules for the hypercomplex Fourier transform

[BDS82, 30.7, pp. 247–248]. For the hypercomplex Fourier transform on `ℝⁿ` [BDS82, 30.2],

`Fφ(x) = ∫ exp(t₁x₁e₁) ⋯ exp(tₙxₙeₙ) φ(t) dt`   (`boundaryFourier`, in coordinates),

the restriction to `x₀ = 0` of the generalized Fourier transform of `Transform/Fourier.lean`,
and the reflections `Sⱼ φ(x) = φ(x₁, …, −xⱼ, …, xₙ)` (`coordReflect`, for a set of coordinates):

* (i) `F(∂_{tᵢ} φ)(x) = −xᵢ eᵢ S₁ ⋯ Sᵢ₋₁ Fφ(x)` (`boundaryFourier_lineDeriv`), by integration by
  parts;
* (ii) `F(eᵢ φ) = eᵢ S₁ ⋯ Sᵢ₋₁ Sᵢ₊₁ ⋯ Sₙ Fφ` (`boundaryFourier_ι_mul`);
* (iii) `F(eᵢ ∂_{tᵢ} φ)(x) = xᵢ Sᵢ₊₁ ⋯ Sₙ Fφ(x)` (`boundaryFourier_ι_mul_lineDeriv`);
* (iv) `F(tᵢ φ) = −eᵢ ∂_{xᵢ} S₁ ⋯ Sᵢ₋₁ Fφ` (`boundaryFourier_coord_smul`,
  `hasLineDerivAt_boundaryFourier`), by differentiation under the integral;
* (v) `F(tᵢ eᵢ φ) = ∂_{xᵢ} Sᵢ₊₁ ⋯ Sₙ Fφ` (`boundaryFourier_coord_smul_ι_mul`);
* (vi), one coordinate at a time:
  `F(φ(· + a εᵢ))(x) = cos(a xᵢ) Fφ(x) − sin(a xᵢ) eᵢ S₁ ⋯ Sᵢ₋₁ Fφ(x)` (`boundaryFourier_comp_add_smul`); the source's (vi) is the composite of these shifts.

`φ` is integrable, with `∂_{tᵢ} φ`, resp. `tᵢ φ`, integrable where they occur, rather than in
`S(ℝⁿ; A)`. Everything rests on `exp(tⱼxⱼeⱼ) eᵢ = eᵢ exp(−tⱼxⱼeⱼ)`, `j ≠ i`
(`cliffordExpProduct_mul_ι`), and on `∂ᵢ` of the ordered product
(`smoothPartial_cliffordExpProduct_of_mem`), symmetric in `t` and `x`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set CliffordAlgebra

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝕄" => cliffordMulCoord n
local notation "𝔢 " k:max => ι (euclideanQuadraticForm n) (standardBasisVector k)

/-- The reflection `S_s` in the coordinates `xⱼ`, `j ∈ s`. -/
def coordReflect (s : Finset (Fin n)) (x : EuclideanPoint n) : EuclideanPoint n :=
  fun j => if j ∈ s then -x j else x j

theorem coordReflect_apply_of_not_mem {s : Finset (Fin n)} {j : Fin n} (hj : j ∉ s)
    (x : EuclideanPoint n) : coordReflect s x j = x j := by
  simp [coordReflect, hj]

theorem coordReflect_involutive (s : Finset (Fin n)) (x : EuclideanPoint n) :
    coordReflect s (coordReflect s x) = x := by
  funext j; simp only [coordReflect]; split_ifs <;> simp

/-- `S_{<i} S_{≠i} = S_{>i}`. -/
theorem coordReflect_lt_erase (i : Fin n) (x : EuclideanPoint n) :
    coordReflect (Finset.univ.filter (· < i)) (coordReflect (Finset.univ.erase i) x) =
      coordReflect (Finset.univ.filter (i < ·)) x := by
  funext j
  simp only [coordReflect, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    ne_eq, and_true]
  rcases lt_trichotomy j i with h | h | h
  · simp [h, h.ne, not_lt.2 h.le]
  · subst h; simp
  · simp [h, h.ne', not_lt.2 h.le]

/-- `S_{<i} S_{>i} = S_{≠i}`. -/
theorem coordReflect_lt_gt (i : Fin n) (x : EuclideanPoint n) :
    coordReflect (Finset.univ.filter (· < i)) (coordReflect (Finset.univ.filter (i < ·)) x) =
      coordReflect (Finset.univ.erase i) x := by
  funext j
  simp only [coordReflect, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    ne_eq, and_true]
  rcases lt_trichotomy j i with h | h | h
  · simp [h, h.ne, not_lt.2 h.le]
  · subst h; simp
  · simp [h, h.ne', not_lt.2 h.le]

/-- `S_s` moves along `εᵢ`, `i ∉ s`, unchanged. -/
theorem coordReflect_add_smul_of_not_mem {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s)
    (x : EuclideanPoint n) (r : ℝ) :
    coordReflect s (x + r • standardBasisVector i) =
      coordReflect s x + r • standardBasisVector i := by
  funext j
  simp only [coordReflect, Pi.add_apply, Pi.smul_apply, smul_eq_mul, standardBasisVector,
    Pi.single_apply]
  by_cases hj : j ∈ s
  · have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [hj, hji]
  · simp [hj]

/-- **The hypercomplex Fourier transform** on `ℝⁿ` [BDS82, 30.2, p. 246], in coordinates:
`Fφ(x) = ∫ exp(t₁x₁e₁) ⋯ exp(tₙxₙeₙ) φ(t) dt`. -/
def boundaryFourier (u : EuclideanPoint n → EuclideanCliffordCoordinates n) (x : EuclideanPoint n) :
    EuclideanCliffordCoordinates n :=
  ∫ t, 𝕄 (𝔈 (cliffordExpBoundary t x)) (u t)

/-- `Fφ` is the restriction to `x₀ = 0` of the generalized Fourier transform. -/
theorem cliffordFourier_zero_fst_eq_boundaryFourier
    (u : EuclideanPoint n → EuclideanCliffordCoordinates n) (x : EuclideanPoint n) :
    cliffordFourier u (0, x) = (𝔈).symm (boundaryFourier u x) :=
  cliffordFourier_zero_fst u x

/-! ## The exponential factors and the reflections -/

theorem cliffordExpFactor_coordReflect_of_not_mem {s : Finset (Fin n)} {j : Fin n} (hj : j ∉ s)
    (t x : EuclideanPoint n) :
    cliffordExpFactor t j (coordReflect s x) = cliffordExpFactor t j x := by
  simp only [cliffordExpFactor, coordReflect, hj, ite_false]

theorem cliffordExpFactor_coordReflect_of_mem {s : Finset (Fin n)} {j : Fin n} (hj : j ∈ s)
    (t x : EuclideanPoint n) : cliffordExpFactor t j (coordReflect s x) =
      Real.cos (t j * x j) • (1 : EuclideanCliffordAlgebra n) - Real.sin (t j * x j) • 𝔢 j := by
  simp only [cliffordExpFactor, coordReflect, hj, ite_true, mul_neg, Real.cos_neg, Real.sin_neg,
    neg_smul, sub_eq_add_neg]

/-- `exp(tⱼxⱼeⱼ)` commutes with `eⱼ`. -/
theorem cliffordExpFactor_mul_ι_self (t x : EuclideanPoint n) (i : Fin n) :
    cliffordExpFactor t i x * 𝔢 i = 𝔢 i * cliffordExpFactor t i x := by
  simp only [cliffordExpFactor, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

/-- `exp(tⱼxⱼeⱼ) eᵢ = eᵢ exp(−tⱼxⱼeⱼ)`, `j ≠ i`. -/
theorem cliffordExpFactor_mul_ι_of_ne {s : Finset (Fin n)} {i j : Fin n} (hij : j ≠ i)
    (hj : j ∈ s) (t x : EuclideanPoint n) :
    cliffordExpFactor t j x * 𝔢 i = 𝔢 i * cliffordExpFactor t j (coordReflect s x) := by
  rw [cliffordExpFactor_coordReflect_of_mem hj]
  simp only [cliffordExpFactor, add_mul, mul_add, mul_neg, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one, ι_standardBasisVector_mul_comm hij, smul_neg, sub_eq_add_neg]

/-- `∏_{j ∈ L} exp(tⱼxⱼeⱼ) eᵢ = eᵢ ∏_{j ∈ L} exp(tⱼ(S_s x)ⱼeⱼ)` when `s` holds exactly the
`j ∈ L` other than `i`. -/
theorem cliffordExpProduct_mul_ι {s : Finset (Fin n)} {i : Fin n} {L : List (Fin n)}
    (hL : ∀ j ∈ L, (j ∈ s ↔ j ≠ i)) (t x : EuclideanPoint n) :
    cliffordExpProduct t L x * 𝔢 i = 𝔢 i * cliffordExpProduct t L (coordReflect s x) := by
  induction L with
  | nil => simp [cliffordExpProduct]
  | cons j L ih =>
    have ih := ih fun k hk => hL k (List.mem_cons_of_mem j hk)
    rw [cliffordExpProduct_cons]
    dsimp only
    by_cases hji : j = i
    · subst hji
      have hj : j ∉ s := fun h => (hL j List.mem_cons_self).1 h rfl
      rw [mul_assoc, ih, ← mul_assoc, cliffordExpFactor_mul_ι_self,
        cliffordExpFactor_coordReflect_of_not_mem hj, mul_assoc]
    · have hj : j ∈ s := (hL j List.mem_cons_self).2 hji
      rw [mul_assoc, ih, ← mul_assoc, cliffordExpFactor_mul_ι_of_ne hji hj, mul_assoc]

theorem cliffordExpProduct_coordReflect_of_forall_not_mem {s : Finset (Fin n)} {L : List (Fin n)}
    (hL : ∀ j ∈ L, j ∉ s) (t x : EuclideanPoint n) :
    cliffordExpProduct t L (coordReflect s x) = cliffordExpProduct t L x := by
  induction L with
  | nil => simp [cliffordExpProduct]
  | cons j L ih =>
    rw [cliffordExpProduct_cons]
    dsimp only
    rw [ih fun k hk => hL k (List.mem_cons_of_mem j hk),
      cliffordExpFactor_coordReflect_of_not_mem (hL j List.mem_cons_self)]

/-- `exp(tⱼxⱼeⱼ)` is symmetric in `t` and `x`. -/
theorem cliffordExpFactor_comm (t x : EuclideanPoint n) (j : Fin n) :
    cliffordExpFactor t j x = cliffordExpFactor x j t := by
  simp only [cliffordExpFactor, mul_comm (t j)]

theorem cliffordExpProduct_comm (t x : EuclideanPoint n) (L : List (Fin n)) :
    cliffordExpProduct t L x = cliffordExpProduct x L t := by
  simp only [cliffordExpProduct, cliffordExpFactor_comm t x]

theorem cliffordExpFactor_coordReflect_comm (s : Finset (Fin n)) (t x : EuclideanPoint n)
    (j : Fin n) : cliffordExpFactor (coordReflect s t) j x =
      cliffordExpFactor t j (coordReflect s x) := by
  simp only [cliffordExpFactor, coordReflect]
  split_ifs <;> simp only [neg_mul, mul_neg]

theorem cliffordExpProduct_coordReflect_comm (s : Finset (Fin n)) (t x : EuclideanPoint n)
    (L : List (Fin n)) : cliffordExpProduct (coordReflect s t) L x =
      cliffordExpProduct t L (coordReflect s x) := by
  simp only [cliffordExpProduct, cliffordExpFactor_coordReflect_comm]

/-! ## Multiplication by `eᵢ` -/

/-- Left multiplication by `eᵢ` in coordinates, invertible since `eᵢ² = −1`. -/
def ιCoordEquiv (i : Fin n) : EuclideanCliffordCoordinates n ≃L[ℝ] EuclideanCliffordCoordinates n :=
  ContinuousLinearEquiv.equivOfInverse (𝕄 (𝔈 (𝔢 i))) (-𝕄 (𝔈 (𝔢 i)))
    (fun a => by
      simp only [neg_apply, map_neg, cliffordMulCoord_apply_coords,
        LinearEquiv.symm_apply_apply, ← mul_assoc, gen_mul_gen_self, neg_one_mul,
        neg_neg, LinearEquiv.apply_symm_apply])
    (fun a => by
      simp only [neg_apply, cliffordMulCoord_apply_coords,
        LinearEquiv.symm_apply_apply, map_neg, LinearEquiv.symm_apply_apply,
        ← mul_assoc, gen_mul_gen_self, neg_one_mul, neg_neg,
        LinearEquiv.apply_symm_apply])

theorem ιCoordEquiv_apply (i : Fin n) (a : EuclideanCliffordCoordinates n) :
    ιCoordEquiv i a = 𝕄 (𝔈 (𝔢 i)) a := rfl

/-- **[BDS82, 30.7 (ii), p. 248]**: `F(eᵢ φ) = eᵢ S₁ ⋯ Sᵢ₋₁ Sᵢ₊₁ ⋯ Sₙ Fφ`. -/
theorem boundaryFourier_ι_mul (i : Fin n) (u : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (x : EuclideanPoint n) :
    boundaryFourier (fun t => 𝕄 (𝔈 (𝔢 i)) (u t)) x =
      𝕄 (𝔈 (𝔢 i)) (boundaryFourier u (coordReflect (Finset.univ.erase i) x)) := by
  simp only [boundaryFourier, ← ιCoordEquiv_apply]
  rw [← (ιCoordEquiv i).integral_comp_comm]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have h := cliffordExpProduct_mul_ι (s := Finset.univ.erase i) (i := i) (L := List.finRange n)
    (fun j _ => by simp) t x
  simp only [ιCoordEquiv_apply, cliffordMulCoord_apply_coords, LinearEquiv.symm_apply_apply,
    cliffordExpBoundary, ← mul_assoc, h]

/-! ## Derivatives and shifts of the exponential product -/

/-- `∂ᵢ exp(tᵢxᵢeᵢ) = tᵢ eᵢ exp(tᵢxᵢeᵢ)`. -/
theorem cliffordExpFactorDeriv_eq (t x : EuclideanPoint n) (i : Fin n) :
    cliffordExpFactorDeriv t i x = t i • (𝔢 i * cliffordExpFactor t i x) := by
  simp only [cliffordExpFactorDeriv, cliffordExpFactor, mul_add, mul_smul_comm, mul_one,
    gen_mul_gen_self, smul_add, smul_smul, smul_neg]
  module

/-- **`∂ᵢ` of an ordered product** in increasing order containing `i`:
`∂ᵢ ∏_{j ∈ L} exp(tⱼxⱼeⱼ) = tᵢ eᵢ ∏_{j ∈ L} exp(tⱼ(S_{<i} x)ⱼeⱼ)`. -/
theorem smoothPartial_cliffordExpProduct_of_mem (t : EuclideanPoint n) {i : Fin n}
    {L : List (Fin n)} (hL : L.Pairwise (· < ·)) (hi : i ∈ L) (x : EuclideanPoint n) :
    smoothPartial i (cliffordExpProduct t L) x = t i • (𝔢 i *
      cliffordExpProduct t L (coordReflect (Finset.univ.filter (· < i)) x)) := by
  induction L with
  | nil => simp at hi
  | cons j L ih =>
    rw [List.pairwise_cons] at hL
    rw [cliffordExpProduct_cons, smoothPartial_mul_apply i
      ((cliffordSmooth_cliffordExpFactor t j).differentiable_cliffordCoordinates x)
      ((cliffordSmooth_cliffordExpProduct t L).differentiable_cliffordCoordinates x),
      smoothPartial_cliffordExpFactor]
    dsimp only
    by_cases hji : j = i
    · subst hji
      have hjL : j ∉ L := fun h => lt_irrefl j (hL.1 j h)
      simp only [smoothPartial_cliffordExpProduct_of_not_mem t hjL, ite_true, mul_zero, add_zero]
      rw [
        cliffordExpFactorDeriv_eq, cliffordExpFactor_coordReflect_of_not_mem (by simp),
        cliffordExpProduct_coordReflect_of_forall_not_mem
          (fun k hk => by simpa using (hL.1 k hk).le), smul_mul_assoc, mul_assoc]
    · have hiL : i ∈ L := (List.mem_cons.1 hi).resolve_left (Ne.symm hji)
      have hjs : j ∈ Finset.univ.filter (· < i) := by simpa using hL.1 i hiL
      rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hji)), zero_mul, zero_add,
        ih hL.2 hiL, mul_smul_comm, ← mul_assoc,
        cliffordExpFactor_mul_ι_of_ne hji hjs, mul_assoc]

/-- **A shift of `tᵢ` in an ordered product** in increasing order containing `i`:
`∏ exp((t − a εᵢ)ⱼxⱼeⱼ) = cos(a xᵢ) ∏ exp(tⱼxⱼeⱼ) − sin(a xᵢ) eᵢ ∏ exp(tⱼ(S_{<i} x)ⱼeⱼ)`. -/
theorem cliffordExpProduct_sub_smul (t : EuclideanPoint n) (a : ℝ) {i : Fin n}
    {L : List (Fin n)} (hL : L.Pairwise (· < ·)) (hi : i ∈ L) (x : EuclideanPoint n) :
    cliffordExpProduct (t - a • standardBasisVector i) L x =
      Real.cos (a * x i) • cliffordExpProduct t L x - Real.sin (a * x i) • (𝔢 i *
        cliffordExpProduct t L (coordReflect (Finset.univ.filter (· < i)) x)) := by
  induction L with
  | nil => simp at hi
  | cons j L ih =>
    rw [List.pairwise_cons] at hL
    rw [cliffordExpProduct_cons, cliffordExpProduct_cons]
    dsimp only
    by_cases hji : j = i
    · subst hji
      have hjL : j ∉ L := fun h => lt_irrefl j (hL.1 j h)
      have hP : cliffordExpProduct (t - a • standardBasisVector j) L x =
          cliffordExpProduct t L x := by
        simp only [cliffordExpProduct]
        congr 1
        refine List.map_congr_left fun k hk => ?_
        have hkj : k ≠ j := fun h => hjL (h ▸ hk)
        simp [cliffordExpFactor, standardBasisVector, hkj]
      rw [hP, cliffordExpFactor_coordReflect_of_not_mem (by simp),
        cliffordExpProduct_coordReflect_of_forall_not_mem
          (fun k hk => by simpa using (hL.1 k hk).le)]
      have hF : cliffordExpFactor (t - a • standardBasisVector j) j x =
          Real.cos (a * x j) • cliffordExpFactor t j x -
            Real.sin (a * x j) • (𝔢 j * cliffordExpFactor t j x) := by
        have hj : (t - a • standardBasisVector j) j = t j - a := by simp [standardBasisVector]
        simp only [cliffordExpFactor, hj, sub_mul, Real.cos_sub, Real.sin_sub, mul_add,
          mul_smul_comm, mul_one, gen_mul_gen_self]
        rw [mul_comm a (x j)]
        module
      rw [hF, sub_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc]
    · have hiL : i ∈ L := (List.mem_cons.1 hi).resolve_left (Ne.symm hji)
      have hjs : j ∈ Finset.univ.filter (· < i) := by simpa using hL.1 i hiL
      have hF : cliffordExpFactor (t - a • standardBasisVector i) j x =
          cliffordExpFactor t j x := by
        simp [cliffordExpFactor, standardBasisVector, hji]
      rw [hF, ih hL.2 hiL, mul_sub, mul_smul_comm, mul_smul_comm,
        ← mul_assoc (cliffordExpFactor t j x),
        cliffordExpFactor_mul_ι_of_ne hji hjs, mul_assoc]

/-! ## Integrability -/

theorem cliffordExpBoundary_comm (t x : EuclideanPoint n) :
    cliffordExpBoundary t x = cliffordExpBoundary x t :=
  cliffordExpProduct_comm t x _

theorem continuous_cliffordExpBoundary_left (x : EuclideanPoint n) :
    Continuous fun t => 𝔈 (cliffordExpBoundary t x) := by
  have h := (cliffordSmooth_cliffordExpBoundary x).continuous
  simp only [cliffordExpBoundary_comm _ x]
  exact h

theorem norm_cliffordExpBoundary_le (t x : EuclideanPoint n) :
    ‖𝔈 (cliffordExpBoundary t x)‖ ≤ ‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n := by
  have h := norm_cliffordExpProduct_le t (List.finRange n) x
  rwa [List.length_finRange] at h

/-- A bounded continuous factor times an integrable function, in coordinates, is integrable. -/
theorem integrable_cliffordCoordMul {f u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hf : Continuous f) {C : ℝ} (hC : ∀ t, ‖f t‖ ≤ C) (hu : Integrable u) :
    Integrable fun t => 𝕄 (f t) (u t) := by
  refine Integrable.mono' (hu.norm.const_mul (‖𝕄‖ * C))
    ((𝕄).aestronglyMeasurable_comp₂ hf.aestronglyMeasurable hu.1)
    (Eventually.of_forall fun t => ?_)
  refine ((𝕄).le_opNorm₂ _ _).trans ?_
  have hM := norm_nonneg (𝕄)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC t) hM) (norm_nonneg _)

theorem integrable_boundaryFourier_integrand
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Integrable u)
    (x : EuclideanPoint n) : Integrable fun t => 𝕄 (𝔈 (cliffordExpBoundary t x)) (u t) :=
  integrable_cliffordCoordMul (continuous_cliffordExpBoundary_left x)
    (fun t => norm_cliffordExpBoundary_le t x) hu

/-! ## Shifts -/

/-- **[BDS82, 30.7 (vi), p. 248], one coordinate**: for `φ` integrable,
`F(φ(· + a εᵢ))(x) = cos(a xᵢ) Fφ(x) − sin(a xᵢ) eᵢ S₁ ⋯ Sᵢ₋₁ Fφ(x)`. -/
theorem boundaryFourier_comp_add_smul {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : Integrable u) (i : Fin n) (a : ℝ) (x : EuclideanPoint n) :
    boundaryFourier (fun t => u (t + a • standardBasisVector i)) x =
      Real.cos (a * x i) • boundaryFourier u x - Real.sin (a * x i) •
        𝕄 (𝔈 (𝔢 i)) (boundaryFourier u (coordReflect (Finset.univ.filter (· < i)) x)) := by
  set S := coordReflect (Finset.univ.filter (· < i)) x
  have h1 : boundaryFourier (fun t => u (t + a • standardBasisVector i)) x =
      ∫ t, 𝕄 (𝔈 (cliffordExpBoundary (t - a • standardBasisVector i) x)) (u t) := by
    have h := integral_add_right_eq_self (μ := (volume : Measure (EuclideanPoint n)))
      (fun s => 𝕄 (𝔈 (cliffordExpBoundary (s - a • standardBasisVector i) x)) (u s))
      (a • standardBasisVector i)
    simp only [add_sub_cancel_right] at h
    exact h
  have h2 : ∀ t, 𝕄 (𝔈 (cliffordExpBoundary (t - a • standardBasisVector i) x)) (u t) =
      Real.cos (a * x i) • 𝕄 (𝔈 (cliffordExpBoundary t x)) (u t) - Real.sin (a * x i) •
        𝕄 (𝔈 (𝔢 i)) (𝕄 (𝔈 (cliffordExpBoundary t S)) (u t)) := fun t => by
    rw [cliffordExpBoundary, cliffordExpProduct_sub_smul t a (List.pairwise_lt_finRange n)
      (List.mem_finRange i)]
    simp only [map_sub, map_smul, sub_apply, smul_apply,
      cliffordMulCoord_apply_coords, LinearEquiv.symm_apply_apply, mul_assoc,
      cliffordExpBoundary, S]
  have hA := integrable_boundaryFourier_integrand hu x
  have hB := (𝕄 (𝔈 (𝔢 i))).integrable_comp (integrable_boundaryFourier_integrand hu S)
  rw [h1, integral_congr_ae (Eventually.of_forall h2),
    integral_sub (f := fun t => Real.cos (a * x i) • 𝕄 (𝔈 (cliffordExpBoundary t x)) (u t))
      (g := fun t => Real.sin (a * x i) • 𝕄 (𝔈 (𝔢 i)) (𝕄 (𝔈 (cliffordExpBoundary t S)) (u t)))
      (hA.smul (Real.cos (a * x i))) (hB.smul (Real.sin (a * x i))),
    integral_smul, integral_smul]
  congr 2
  exact (ιCoordEquiv i).integral_comp_comm _

/-! ## Derivatives -/

/-- `∂_{tᵢ} ∏ exp(tⱼxⱼeⱼ) = xᵢ eᵢ ∏ exp(tⱼ(S_{<i} x)ⱼeⱼ)`, as a line derivative in `t`. -/
theorem hasLineDerivAt_cliffordExpBoundary_left (i : Fin n) (t x : EuclideanPoint n) :
    HasLineDerivAt ℝ (fun t => 𝔈 (cliffordExpBoundary t x))
      (x i • 𝔈 (𝔢 i * cliffordExpBoundary t (coordReflect (Finset.univ.filter (· < i)) x)))
      t (standardBasisVector i) := by
  have hs := cliffordSmooth_cliffordExpBoundary x
  have hfun : (fun t => 𝔈 (cliffordExpBoundary t x)) =
      cliffordCoordinates (cliffordExpBoundary x) := by
    funext y; rw [cliffordCoordinates_apply, cliffordExpBoundary_comm]
  have hd := (hs.differentiable_cliffordCoordinates t).hasFDerivAt.hasLineDerivAt
    (standardBasisVector i)
  rw [← cliffordCoordinates_smoothPartial_apply i _ t (hs.differentiable_cliffordCoordinates t),
    cliffordCoordinates_apply, cliffordExpBoundary,
    smoothPartial_cliffordExpProduct_of_mem x (List.pairwise_lt_finRange n) (List.mem_finRange i),
    cliffordExpProduct_comm x, cliffordExpProduct_coordReflect_comm, map_smul] at hd
  rw [hfun]
  exact hd

/-- **[BDS82, 30.7 (i), p. 247]**: `F(∂_{tᵢ} φ)(x) = −xᵢ eᵢ S₁ ⋯ Sᵢ₋₁ Fφ(x)` for `φ` with a
line derivative `∂_{tᵢ} φ` everywhere, both integrable; by integration by parts. -/
theorem boundaryFourier_lineDeriv (i : Fin n)
    {u u' : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Integrable u)
    (hu' : Integrable u') (hd : ∀ t, HasLineDerivAt ℝ u (u' t) t (standardBasisVector i))
    (x : EuclideanPoint n) :
    boundaryFourier u' x = -(x i • 𝕄 (𝔈 (𝔢 i))
      (boundaryFourier u (coordReflect (Finset.univ.filter (· < i)) x))) := by
  set S := coordReflect (Finset.univ.filter (· < i)) x
  have hf'g : Integrable fun t =>
      𝕄 (x i • 𝔈 (𝔢 i * cliffordExpBoundary t S)) (u t) := by
    have h := ((𝕄 (𝔈 (𝔢 i))).integrable_comp (integrable_boundaryFourier_integrand hu S)).smul (x i)
    refine h.congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.smul_apply, map_smul, smul_apply, cliffordMulCoord_apply_coords,
      LinearEquiv.symm_apply_apply, mul_assoc]
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (B := 𝕄) hf'g (integrable_boundaryFourier_integrand hu' x)
    (integrable_boundaryFourier_integrand hu x)
    (fun t _ => hasLineDerivAt_cliffordExpBoundary_left i t x) (fun t _ => hd t)
  rw [boundaryFourier, h, boundaryFourier, ← smul_apply, ← map_smul,
    ← (𝕄 (x i • 𝔈 (𝔢 i))).integral_comp_comm (integrable_boundaryFourier_integrand hu S)]
  congr 2
  funext t
  simp only [map_smul, smul_apply, cliffordMulCoord_apply_coords, LinearEquiv.symm_apply_apply,
    mul_assoc]

theorem cliffordCoordMul_ι_ι (i : Fin n) (a : EuclideanCliffordCoordinates n) :
    𝕄 (𝔈 (𝔢 i)) (𝕄 (𝔈 (𝔢 i)) a) = -a := by
  simp only [cliffordMulCoord_apply_coords, LinearEquiv.symm_apply_apply, ← mul_assoc,
    gen_mul_gen_self, neg_one_mul, map_neg, LinearEquiv.apply_symm_apply]

/-- **[BDS82, 30.7 (iii), p. 248]**: `F(eᵢ ∂_{tᵢ} φ)(x) = xᵢ Sᵢ₊₁ ⋯ Sₙ Fφ(x)`. -/
theorem boundaryFourier_ι_mul_lineDeriv (i : Fin n)
    {u u' : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Integrable u)
    (hu' : Integrable u') (hd : ∀ t, HasLineDerivAt ℝ u (u' t) t (standardBasisVector i))
    (x : EuclideanPoint n) :
    boundaryFourier (fun t => 𝕄 (𝔈 (𝔢 i)) (u' t)) x =
      x i • boundaryFourier u (coordReflect (Finset.univ.filter (i < ·)) x) := by
  rw [boundaryFourier_ι_mul, boundaryFourier_lineDeriv i hu hu' hd, coordReflect_lt_erase,
    coordReflect_apply_of_not_mem (by simp), map_neg, map_smul, cliffordCoordMul_ι_ι, smul_neg,
    neg_neg]

/-- `∂_{xᵢ} ∏ exp(tⱼxⱼeⱼ) = tᵢ eᵢ ∏ exp(tⱼ(S_{<i} x)ⱼeⱼ)`, along the line through `x`. -/
theorem hasDerivAt_cliffordExpBoundary_line (i : Fin n) (t x : EuclideanPoint n) (r : ℝ) :
    HasDerivAt (fun r => 𝔈 (cliffordExpBoundary t (x + r • standardBasisVector i)))
      (t i • 𝔈 (𝔢 i * cliffordExpBoundary t
        (coordReflect (Finset.univ.filter (· < i)) (x + r • standardBasisVector i)))) r := by
  have hs := cliffordSmooth_cliffordExpBoundary t
  set y := x + r • standardBasisVector i
  have hl : HasDerivAt (fun r : ℝ => x + r • standardBasisVector i) (standardBasisVector i) r := by
    simpa using ((hasDerivAt_id r).smul_const (standardBasisVector i)).const_add x
  have hd := (hs.differentiable_cliffordCoordinates y).hasFDerivAt.comp_hasDerivAt r hl
  rw [← cliffordCoordinates_smoothPartial_apply i _ y (hs.differentiable_cliffordCoordinates y),
    cliffordCoordinates_apply, cliffordExpBoundary,
    smoothPartial_cliffordExpProduct_of_mem t (List.pairwise_lt_finRange n) (List.mem_finRange i),
    map_smul] at hd
  exact hd

/-- **The derivative of `Fφ` in `xᵢ`** [BDS82, 30.7 (iv), p. 248]: for `φ` and `tᵢ φ` integrable,
`∂_{xᵢ} Fφ(x) = eᵢ S₁ ⋯ Sᵢ₋₁ F(tᵢ φ)(x)`. -/
theorem hasLineDerivAt_boundaryFourier (i : Fin n)
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Integrable u)
    (hu1 : Integrable fun t => t i • u t) (x : EuclideanPoint n) :
    HasLineDerivAt ℝ (boundaryFourier u) (𝕄 (𝔈 (𝔢 i))
      (boundaryFourier (fun t => t i • u t) (coordReflect (Finset.univ.filter (· < i)) x)))
      x (standardBasisVector i) := by
  set v := standardBasisVector (n := n) i
  set s := Finset.univ.filter (· < i)
  set BK := ‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n
  set F : ℝ → EuclideanPoint n → EuclideanCliffordCoordinates n := fun r t =>
    𝕄 (𝔈 (cliffordExpBoundary t (x + r • v))) (u t)
  set F' : ℝ → EuclideanPoint n → EuclideanCliffordCoordinates n := fun r t =>
    𝕄 (t i • 𝔈 (𝔢 i * cliffordExpBoundary t (coordReflect s (x + r • v)))) (u t)
  have hF'0 : F' 0 = fun t => 𝕄 (𝔈 (𝔢 i))
      (𝕄 (𝔈 (cliffordExpBoundary t (coordReflect s x))) (t i • u t)) := by
    funext t
    simp only [F', zero_smul, add_zero, map_smul, smul_apply, cliffordMulCoord_apply_coords,
      LinearEquiv.symm_apply_apply, mul_assoc]
  have hint1 := integrable_boundaryFourier_integrand hu1 (coordReflect s x)
  have hF'i : Integrable (F' 0) := by
    rw [hF'0]; exact (𝕄 (𝔈 (𝔢 i))).integrable_comp hint1
  have hbound : ∀ r t, ‖F' r t‖ ≤ ‖𝕄‖ * (‖𝕄‖ * ‖𝔈 (𝔢 i)‖ * BK) * ‖t i • u t‖ := fun r t => by
    have hM := norm_nonneg (𝕄)
    refine ((𝕄).le_opNorm₂ _ _).trans ?_
    rw [norm_smul, norm_smul]
    have h1 := (norm_euclideanCliffordCoordinateEquiv_mul_le (𝔢 i)
      (cliffordExpBoundary t (coordReflect s (x + r • v)))).trans
      (mul_le_mul_of_nonneg_left (norm_cliffordExpBoundary_le t _) (by positivity))
    calc ‖𝕄‖ * (‖t i‖ * ‖𝔈 (𝔢 i * cliffordExpBoundary t (coordReflect s (x + r • v)))‖) * ‖u t‖
        ≤ ‖𝕄‖ * (‖t i‖ * (‖𝕄‖ * ‖𝔈 (𝔢 i)‖ * BK)) * ‖u t‖ := by gcongr
      _ = _ := by ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := 0)
    (bound := fun t => ‖𝕄‖ * (‖𝕄‖ * ‖𝔈 (𝔢 i)‖ * BK) * ‖t i • u t‖) Filter.univ_mem
    (Eventually.of_forall fun r => ((𝕄).aestronglyMeasurable_comp₂
      (continuous_cliffordExpBoundary_left _).aestronglyMeasurable hu.1))
    (by simpa [F] using integrable_boundaryFourier_integrand hu x) hF'i.1
    (Eventually.of_forall fun t r _ => hbound r t) (hu1.norm.const_mul _)
    (Eventually.of_forall fun t r _ =>
      ((𝕄).flip (u t)).hasFDerivAt.comp_hasDerivAt r (hasDerivAt_cliffordExpBoundary_line i t x r))
  have hval : ∫ t, F' 0 t =
      𝕄 (𝔈 (𝔢 i)) (boundaryFourier (fun t => t i • u t) (coordReflect s x)) := by
    rw [hF'0, boundaryFourier]
    exact (𝕄 (𝔈 (𝔢 i))).integral_comp_comm hint1
  rw [← hval]
  show HasDerivAt (fun r => boundaryFourier u (x + r • v)) _ 0
  simpa [F, boundaryFourier] using h.2

/-- A line derivative along `εᵢ` survives a reflection `S_s`, `i ∉ s`. -/
theorem HasLineDerivAt.comp_coordReflect {f : EuclideanPoint n → EuclideanCliffordCoordinates n}
    {f' : EuclideanCliffordCoordinates n} {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s)
    {x : EuclideanPoint n} (h : HasLineDerivAt ℝ f f' (coordReflect s x) (standardBasisVector i)) :
    HasLineDerivAt ℝ (fun y => f (coordReflect s y)) f' x (standardBasisVector i) := by
  unfold HasLineDerivAt at h ⊢
  simp only [coordReflect_add_smul_of_not_mem hi]
  exact h

/-- **[BDS82, 30.7 (iv), p. 248]**: `∂_{xᵢ} S₁ ⋯ Sᵢ₋₁ Fφ = eᵢ F(tᵢ φ)`. -/
theorem hasLineDerivAt_boundaryFourier_coordReflect_lt (i : Fin n)
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Integrable u)
    (hu1 : Integrable fun t => t i • u t) (x : EuclideanPoint n) :
    HasLineDerivAt ℝ (fun y => boundaryFourier u (coordReflect (Finset.univ.filter (· < i)) y))
      (𝕄 (𝔈 (𝔢 i)) (boundaryFourier (fun t => t i • u t) x)) x (standardBasisVector i) := by
  have h := hasLineDerivAt_boundaryFourier i hu hu1 (coordReflect (Finset.univ.filter (· < i)) x)
  rw [coordReflect_involutive] at h
  exact HasLineDerivAt.comp_coordReflect (by simp) h

/-- **[BDS82, 30.7 (iv), p. 248]**: `F(tᵢ φ)(x) = −eᵢ ∂_{xᵢ} S₁ ⋯ Sᵢ₋₁ Fφ(x)`. -/
theorem boundaryFourier_coord_smul (i : Fin n)
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Integrable u)
    (hu1 : Integrable fun t => t i • u t) (x : EuclideanPoint n) :
    boundaryFourier (fun t => t i • u t) x = -𝕄 (𝔈 (𝔢 i)) (lineDeriv ℝ
      (fun y => boundaryFourier u (coordReflect (Finset.univ.filter (· < i)) y)) x
        (standardBasisVector i)) := by
  rw [(hasLineDerivAt_boundaryFourier_coordReflect_lt i hu hu1 x).lineDeriv, cliffordCoordMul_ι_ι,
    neg_neg]

/-- **[BDS82, 30.7 (v), p. 248]**: `∂_{xᵢ} Sᵢ₊₁ ⋯ Sₙ Fφ = F(tᵢ eᵢ φ)`. -/
theorem hasLineDerivAt_boundaryFourier_coordReflect_gt (i : Fin n)
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Integrable u)
    (hu1 : Integrable fun t => t i • u t) (x : EuclideanPoint n) :
    HasLineDerivAt ℝ (fun y => boundaryFourier u (coordReflect (Finset.univ.filter (i < ·)) y))
      (boundaryFourier (fun t => t i • 𝕄 (𝔈 (𝔢 i)) (u t)) x) x (standardBasisVector i) := by
  have h := hasLineDerivAt_boundaryFourier i hu hu1 (coordReflect (Finset.univ.filter (i < ·)) x)
  rw [coordReflect_lt_gt] at h
  have he : boundaryFourier (fun t => t i • 𝕄 (𝔈 (𝔢 i)) (u t)) x =
      𝕄 (𝔈 (𝔢 i))
        (boundaryFourier (fun t => t i • u t) (coordReflect (Finset.univ.erase i) x)) := by
    rw [← boundaryFourier_ι_mul]
    simp only [map_smul]
  rw [he]
  exact HasLineDerivAt.comp_coordReflect (by simp) h

/-- **[BDS82, 30.7 (v), p. 248]**: `F(tᵢ eᵢ φ)(x) = ∂_{xᵢ} Sᵢ₊₁ ⋯ Sₙ Fφ(x)`. -/
theorem boundaryFourier_coord_smul_ι_mul (i : Fin n)
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Integrable u)
    (hu1 : Integrable fun t => t i • u t) (x : EuclideanPoint n) :
    boundaryFourier (fun t => t i • 𝕄 (𝔈 (𝔢 i)) (u t)) x = lineDeriv ℝ
      (fun y => boundaryFourier u (coordReflect (Finset.univ.filter (i < ·)) y)) x
        (standardBasisVector i) :=
  (hasLineDerivAt_boundaryFourier_coordReflect_gt i hu hu1 x).lineDeriv.symm

end CliffordAnalysis

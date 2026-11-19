/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.HarmonicTimePrimitive
public import CliffordAnalysis.GeneralizedPower.PlaneWaveGlobal
public import CliffordAnalysis.Hardy.BoundaryValuePrimitives
public import CliffordAnalysis.Polynomial.CliffordHStar
public import CliffordAnalysis.Ball.HarmonicOrthonormal
public import CliffordAnalysis.Smooth.NormalConjugatedDirac

/-!
# The Goursat decomposition of polyharmonic functions

[BDDeSS12, §§4–5] in the CK point model `ℝ^{m+1} = ℝ × ℝᵐ`, `m ≥ 2`, `D = ∂₀ + ∑ⱼ eⱼ∂ⱼ`: the paper's
`R_{0,m+1}` with `D = ∂_{x₀} + e̅₀∂ₓ` and values in `ℝ ⊕ e̅₀ℝ^{(1)}_m` is read through `e̅₀eⱼ ↦ eⱼ`, an
isomorphism of the even subalgebra of `R_{0,m+1}` with `R_{0,m}` carrying `z = x₀ + e̅₀x` to the
paravector `x₀ + x` (`ckParavector`), `z̄` to `x₀ − x` (`ckParavectorConj`), the conjugation to the
conjugation of `R_{0,m}` and the scalar part to the scalar part. Real functions live on mathlib's
`EuclideanSpace ℝ (Fin (m + 1))`, read in `ℝ × ℝᵐ` through `ckSpaceEquiv`.

* `smoothCKConjugateDirac_realLift`, `smoothCKDirac_realLift`, `smoothCKMonogenicOnNhd_goursatPotential`
  — **[BDDeSS12, Remark 1, p. 7]**: for `h₀` harmonic with `∂₀h₀ = h`, `H = h − e̅₀∂ₓh₀` is `D̄h₀`,
  `H̄ = Dh₀`, `H` is monogenic and `H̄` anti-monogenic (`smoothCKConjugateDirac_conj_goursatPotential`,
  through the reflection `x₀ ↦ −x₀`), and `−e̅₀∂ₓh₀` is conjugate harmonic to `h` in the sense of
  [BDS02] (`conjugateSystem_goursatPotential`).
* `exists_smoothCKMonogenicOnNhd_cliffordScalarCoord_eq` — **Lemma 2**: `h = Scal H = Scal H̄`.
* `cliffordScalarCoord_ckParavectorConj_pow_mul_goursatPotential` — **Lemma 7**:
  `Scal[z̄ʲH] = Scal[zʲH̄] = 2ʲx₀ʲh + g⁽ʲ⁾`, `g⁽ʲ⁾` `(j)`-polyharmonic. The paper expands `z̄ʲ`
  binomially; here `z̄² = 2x₀z̄ − ρ²` gives `Scal[z̄^{j+2}H] = 2x₀ Scal[z̄^{j+1}H] − ρ² Scal[z̄ʲH]`, and
  Propositions 1–3 carry the polyharmonic orders through the recursion.
* `exists_coord_mul_eq_cliffordScalarCoord` — **Lemma 3**; `exists_eq_cliffordScalarCoord_add` —
  **Lemma 5**, Goursat for biharmonic functions; `exists_eq_cliffordScalarCoord_sum` —
  **Proposition 4**, Goursat for polyharmonic functions: `h⁽ᵖ⁾ = Scal[H₀ + z̄H₁ + ⋯ + z̄^{p−1}H_{p−1}]`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology InnerProductSpace Laplacian
open scoped ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ### Real functions of `ℝ^{m+1}` in the CK model -/

theorem ckSpaceEquiv_symm_one_zero :
    (ckSpaceEquiv m).symm ((1 : ℝ), (0 : EuclideanPoint m)) = EuclideanSpace.single 0 1 := by
  rw [ContinuousLinearEquiv.symm_apply_eq, ckSpaceEquiv_single_zero]

theorem ckSpaceEquiv_symm_zero_standardBasisVector (j : Fin m) :
    (ckSpaceEquiv m).symm ((0 : ℝ), standardBasisVector j) = EuclideanSpace.single j.succ 1 := by
  rw [ContinuousLinearEquiv.symm_apply_eq, ckSpaceEquiv_single_succ]

/-- The coordinates of a real function of `ℝ^{m+1}` read as a scalar function of `(x₀, x)`. -/
theorem ckCoordinates_realLift (h₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :
    ckCoordinates (fun p => h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) =
      fun p => h₀ ((ckSpaceEquiv m).symm p) • euclideanCliffordCoordinateEquiv m 1 := by
  funext p; simp [ckCoordinates]

theorem hasFDerivAt_ckCoordinates_realLift {h₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {p : ℝ × EuclideanPoint m} (hd : DifferentiableAt ℝ h₀ ((ckSpaceEquiv m).symm p)) :
    HasFDerivAt (ckCoordinates (fun p => h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)))
      (((fderiv ℝ h₀ ((ckSpaceEquiv m).symm p)).comp
        ((ckSpaceEquiv m).symm : ℝ × EuclideanPoint m →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))).smulRight
          (euclideanCliffordCoordinateEquiv m 1)) p := by
  rw [ckCoordinates_realLift]
  exact (hd.hasFDerivAt.comp p (ckSpaceEquiv m).symm.hasFDerivAt).smul_const _

/-- A real harmonic function of `ℝ^{m+1}` has harmonic coordinates in the CK model. -/
theorem harmonicOnNhd_ckCoordinates_realLift {h₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh₀ : HarmonicOnNhd h₀ univ) :
    HarmonicOnNhd (ckCoordinates (fun p => h₀ ((ckSpaceEquiv m).symm p) •
      (1 : EuclideanCliffordAlgebra m)) ∘ ckSpaceEquiv m) (ckSpaceEquiv m ⁻¹' univ) := by
  rw [preimage_univ]
  have h1 := hh₀.comp_CLM ((ContinuousLinearMap.id ℝ ℝ).smulRight (euclideanCliffordCoordinateEquiv m 1))
  convert h1 using 1
  funext y
  simp only [Function.comp_apply, ckCoordinates_realLift, ContinuousLinearEquiv.symm_apply_apply]
  simp

/-- **`∂₀` of a real function**: `∂₀[h₀] = (∂h₀/∂x₀)`. -/
theorem smoothCKTimeDerivative_realLift {h₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {p : ℝ × EuclideanPoint m} (hd : DifferentiableAt ℝ h₀ ((ckSpaceEquiv m).symm p)) :
    smoothCKTimeDerivative (fun p => h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) p =
      fderiv ℝ h₀ ((ckSpaceEquiv m).symm p) (EuclideanSpace.single 0 1) • 1 := by
  apply (euclideanCliffordCoordinateEquiv m).injective
  rw [euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative
    (hasFDerivAt_ckCoordinates_realLift hd).differentiableAt, (hasFDerivAt_ckCoordinates_realLift hd).fderiv]
  simp [ckSpaceEquiv_symm_one_zero]

/-- `x = ∑ⱼ xⱼ eⱼ` in coordinates. -/
theorem euclideanPoint_eq_sum_smul_standardBasisVector (a : EuclideanPoint m) :
    a = ∑ j, a j • standardBasisVector j := by
  funext j
  simp [standardBasisVector, Finset.sum_apply, Pi.single_apply]

/-- **`∂ₓ` of a real function is the vector of its spatial derivatives**:
`∂ₓ[h₀] = ∑ⱼ (∂h₀/∂xⱼ) eⱼ`. -/
theorem smoothCKSpatialDirac_realLift {h₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {p : ℝ × EuclideanPoint m} (hd : DifferentiableAt ℝ h₀ ((ckSpaceEquiv m).symm p)) :
    smoothCKSpatialDirac (fun p => h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) p =
      ιₘ (fun j => fderiv ℝ h₀ ((ckSpaceEquiv m).symm p) (EuclideanSpace.single j.succ 1)) := by
  apply (euclideanCliffordCoordinateEquiv m).injective
  rw [euclideanCliffordCoordinateEquiv_smoothCKSpatialDirac
    (hasFDerivAt_ckCoordinates_realLift hd).differentiableAt, (hasFDerivAt_ckCoordinates_realLift hd).fderiv]
  conv_rhs => rw [euclideanPoint_eq_sum_smul_standardBasisVector (fun j =>
    fderiv ℝ h₀ ((ckSpaceEquiv m).symm p) (EuclideanSpace.single j.succ 1))]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_comp,
    ContinuousLinearEquiv.coe_coe, Function.comp_apply, ckSpaceEquiv_symm_zero_standardBasisVector,
    map_smul]
  show _ • euclideanCliffordCoordinateEquiv m (ιₘ (standardBasisVector j) *
    (euclideanCliffordCoordinateEquiv m).symm (euclideanCliffordCoordinateEquiv m 1)) = _
  rw [LinearEquiv.symm_apply_apply, mul_one]

/-! ### Paravectors -/

/-- A scalar minus a vector has no part of degree `≥ 2`. -/
theorem euclideanCliffordCoordinateEquiv_smul_one_sub_ι (c : ℝ) (v : EuclideanPoint m)
    {s : Finset (Fin m)} (hs : 1 < s.card) :
    euclideanCliffordCoordinateEquiv m (c • 1 - ιₘ v) s = 0 := by
  classical
  have hs0 : s ≠ ∅ := fun h => by simp [h] at hs
  rw [euclideanPoint_eq_sum_smul_standardBasisVector v]
  simp only [map_sub, map_smul, map_sum, euclideanCliffordCoordinateEquiv_one,
    euclideanCliffordCoordinateEquiv_ι_standardBasisVector, Pi.sub_apply, Pi.smul_apply,
    Finset.sum_apply, Pi.single_apply, hs0, ite_false, smul_eq_mul, mul_zero, sub_eq_zero]
  symm
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj : s ≠ {j} := fun h => by rw [h, Finset.card_singleton] at hs; omega
  simp [hj]

/-- The scalar part of `c − v`. -/
theorem cliffordScalarCoord_smul_one_sub_ι (c : ℝ) (v : EuclideanPoint m) :
    cliffordScalarCoord m (c • 1 - ιₘ v) = c := by
  simp [cliffordScalarCoord_ι]

/-- The conjugate of `c − v` is `c + v`. -/
theorem cliffordConj_smul_one_sub_ι (c : ℝ) (v : EuclideanPoint m) :
    cliffordConj (c • 1 - ιₘ v) = c • 1 + ιₘ v := by
  simp [map_smul, sub_eq_add_neg]

/-- `Scal[z̄(c − v)] = x₀c − ⟨x, v⟩`. -/
theorem cliffordScalarCoord_ckParavectorConj_mul (p : ℝ × EuclideanPoint m) (c : ℝ)
    (v : EuclideanPoint m) :
    cliffordScalarCoord m (ckParavectorConj p * (c • 1 - ιₘ v)) = p.1 * c - ∑ j, p.2 j * v j := by
  simp only [ckParavectorConj, Algebra.algebraMap_eq_smul_one, sub_mul, mul_sub, smul_mul_assoc,
    one_mul, mul_smul_comm, mul_one, map_sub, map_smul, cliffordScalarCoord_one, cliffordScalarCoord_ι,
    cliffordScalarCoord_ι_mul_ι, smul_eq_mul]
  ring

/-- **`z̄² = 2x₀z̄ − ρ²`**. -/
theorem ckParavectorConj_mul_self (p : ℝ × EuclideanPoint m) :
    ckParavectorConj p * ckParavectorConj p =
      (2 * p.1) • ckParavectorConj p - ckNormSq p • (1 : EuclideanCliffordAlgebra m) := by
  simp only [ckParavectorConj, ckNormSq, Algebra.algebraMap_eq_smul_one, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ι_mul_ι_self]
  module

/-- The recursion of the scalar parts: `Scal[z̄^{j+2}X] = 2x₀ Scal[z̄^{j+1}X] − ρ² Scal[z̄ʲX]`. -/
theorem cliffordScalarCoord_ckParavectorConj_pow_add_two_mul (p : ℝ × EuclideanPoint m) (j : ℕ)
    (X : EuclideanCliffordAlgebra m) :
    cliffordScalarCoord m (ckParavectorConj p ^ (j + 2) * X) =
      2 * p.1 * cliffordScalarCoord m (ckParavectorConj p ^ (j + 1) * X) -
        ckNormSq p * cliffordScalarCoord m (ckParavectorConj p ^ j * X) := by
  rw [show j + 2 = j + 1 + 1 by ring, pow_succ', pow_succ', ← mul_assoc (ckParavectorConj p),
    ckParavectorConj_mul_self, ← pow_succ']
  simp only [sub_mul, smul_mul_assoc, one_mul, mul_assoc, map_sub, map_smul, smul_eq_mul]
  rw [← mul_assoc (ckParavectorConj p), ← pow_succ']

/-- `z̄̄ = z`. -/
theorem cliffordConj_ckParavectorConj (p : ℝ × EuclideanPoint m) :
    cliffordConj (ckParavectorConj p) = ckParavector p := by
  simp [ckParavectorConj, ckParavector, map_sub, cliffordConj_algebraMap, sub_neg_eq_add]

/-- Conjugation commutes with powers. -/
theorem cliffordConj_pow_eq_pow (a : EuclideanCliffordAlgebra m) (j : ℕ) :
    cliffordConj (a ^ j) = cliffordConj a ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, cliffordConj_mul, ih, ← pow_succ']

/-- **`Scal[zʲX̄] = Scal[z̄ʲX]`**: conjugation and the trace property of the scalar part. -/
theorem cliffordScalarCoord_ckParavector_pow_mul_cliffordConj (p : ℝ × EuclideanPoint m) (j : ℕ)
    (X : EuclideanCliffordAlgebra m) :
    cliffordScalarCoord m (ckParavector p ^ j * cliffordConj X) =
      cliffordScalarCoord m (ckParavectorConj p ^ j * X) := by
  rw [← cliffordScalarCoord_cliffordConj (ckParavectorConj p ^ j * X), cliffordConj_mul, cliffordConj_pow_eq_pow,
    cliffordConj_ckParavectorConj, cliffordScalarCoord_mul_comm]

/-- `ρ²` read in `ℝ × ℝᵐ`. -/
theorem ckNormSq_ckSpaceEquiv (y : EuclideanSpace ℝ (Fin (m + 1))) :
    ckNormSq (ckSpaceEquiv m y) = ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, ckNormSq, euclideanNormSq]
  simp [Real.norm_eq_abs, sq_abs]

/-- The Euler operator split as `E_{m+1} = x₀∂₀ + E_m` [BDDeSS12, (7), p. 4]. -/
theorem fderiv_apply_self_eq_coord_add_sum {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (y : EuclideanSpace ℝ (Fin (m + 1))) :
    fderiv ℝ f y y = y 0 * fderiv ℝ f y (EuclideanSpace.single 0 1) +
      ∑ j : Fin m, y j.succ * fderiv ℝ f y (EuclideanSpace.single j.succ 1) := by
  have hy : y = ∑ i, y i • EuclideanSpace.single i (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).sum_repr y]
    simp
  have h1 : fderiv ℝ f y y = fderiv ℝ f y (∑ i, y i • EuclideanSpace.single i (1 : ℝ)) := by
    rw [← hy]
  rw [h1]
  simp [map_sum, Fin.sum_univ_succ]

/-! ### Remark 1 and Lemma 2 -/

/-- **[BDDeSS12, Remark 1, p. 7]**: for `h₀` differentiable with `∂₀h₀ = h`,
`D̄h₀ = ∂₀h₀ − e̅₀∂ₓh₀ = h − e̅₀∂ₓh₀ = H`. -/
theorem smoothCKConjugateDirac_realLift {h h₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hd : Differentiable ℝ h₀) (hh : ∀ y, fderiv ℝ h₀ y (EuclideanSpace.single 0 1) = h y) :
    smoothCKConjugateDirac (fun p => h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) =
      fun p => h ((ckSpaceEquiv m).symm p) • 1 -
        smoothCKSpatialDirac (fun p => h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) p := by
  funext p
  rw [smoothCKConjugateDirac, smoothCKTimeDerivative_realLift (hd _), hh]

/-- **[BDDeSS12, Remark 1, p. 7]**: `Dh₀ = H̄`. -/
theorem smoothCKDirac_realLift {h h₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hd : Differentiable ℝ h₀) (hh : ∀ y, fderiv ℝ h₀ y (EuclideanSpace.single 0 1) = h y)
    (p : ℝ × EuclideanPoint m) :
    smoothCKDirac (fun p => h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) p =
      cliffordConj (h ((ckSpaceEquiv m).symm p) • 1 -
        smoothCKSpatialDirac (fun p => h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) p) := by
  rw [smoothCKDirac, smoothCKTimeDerivative_realLift (hd _), hh, smoothCKSpatialDirac_realLift (hd _),
    cliffordConj_smul_one_sub_ι]

/-- **[BDDeSS12, Remark 1, p. 7]**, `m ≥ 1`: for `h₀` harmonic with `∂₀h₀ = h`, `H = h − e̅₀∂ₓh₀`
is monogenic on `ℝ^{m+1}`: `DH = DD̄h₀ = Δh₀ = 0` (`smoothCKMonogenicOnNhd_smoothCKConjugateDirac`). -/
theorem smoothCKMonogenicOnNhd_goursatPotential (hm : 1 ≤ m)
    {h h₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hh₀ : HarmonicOnNhd h₀ univ)
    (hh : ∀ y, fderiv ℝ h₀ y (EuclideanSpace.single 0 1) = h y) :
    SmoothCKMonogenicOnNhd (fun p => h ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m) -
      smoothCKSpatialDirac (fun p => h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) p)
      univ := by
  rw [← smoothCKConjugateDirac_realLift ((contDiff_of_harmonicOnNhd_univ hm hh₀).differentiable
    (by simp)) hh]
  exact smoothCKMonogenicOnNhd_smoothCKConjugateDirac (by omega) isOpen_univ
    (harmonicOnNhd_ckCoordinates_realLift hh₀)

/-- The potential `H = h − e̅₀∂ₓh₀` takes values in `ℝ ⊕ e̅₀ℝ^{(1)}_m`: its parts of degree `≥ 2`
vanish, and `Scal H = Scal H̄ = h`. -/
theorem goursatPotential_paravector {h h₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hd : Differentiable ℝ h₀) (p : ℝ × EuclideanPoint m) :
    (∀ s : Finset (Fin m), 1 < s.card → euclideanCliffordCoordinateEquiv m
      (h ((ckSpaceEquiv m).symm p) • 1 - smoothCKSpatialDirac (fun p => h₀ ((ckSpaceEquiv m).symm p) •
        (1 : EuclideanCliffordAlgebra m)) p) s = 0) ∧
    cliffordScalarCoord m (h ((ckSpaceEquiv m).symm p) • 1 - smoothCKSpatialDirac (fun p =>
      h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) p) = h ((ckSpaceEquiv m).symm p) ∧
    cliffordScalarCoord m (cliffordConj (h ((ckSpaceEquiv m).symm p) • 1 - smoothCKSpatialDirac
      (fun p => h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) p)) =
        h ((ckSpaceEquiv m).symm p) := by
  rw [smoothCKSpatialDirac_realLift (hd _)]
  exact ⟨fun s hs => euclideanCliffordCoordinateEquiv_smul_one_sub_ι _ _ hs,
    cliffordScalarCoord_smul_one_sub_ι _ _, by
      rw [cliffordScalarCoord_cliffordConj, cliffordScalarCoord_smul_one_sub_ι]⟩

/-- **[BDDeSS12, Lemma 2, p. 7]**, `m ≥ 2`: for a real harmonic `h` on `ℝ^{m+1}` there is `H`
monogenic on `ℝ^{m+1}` with values in `ℝ ⊕ e̅₀ℝ^{(1)}_m` and `h = Scal H = Scal H̄`:
`H = h − e̅₀∂ₓh₀` for `h₀` of Lemma 1 (`exists_harmonic_fderiv_eq`). -/
theorem exists_smoothCKMonogenicOnNhd_cliffordScalarCoord_eq (hm : 2 ≤ m)
    {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hh : HarmonicOnNhd h univ) :
    ∃ H : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m, SmoothCKMonogenicOnNhd H univ ∧
      (∀ q (s : Finset (Fin m)), 1 < s.card → euclideanCliffordCoordinateEquiv m (H q) s = 0) ∧
      ∀ y, h y = cliffordScalarCoord m (H (ckSpaceEquiv m y)) ∧
        h y = cliffordScalarCoord m (cliffordConj (H (ckSpaceEquiv m y))) := by
  obtain ⟨h₀, hh₀, hd₀⟩ := exists_harmonic_fderiv_eq hm hh
  have hd := (contDiff_of_harmonicOnNhd_univ (by omega) hh₀).differentiable (by simp)
  refine ⟨_, smoothCKMonogenicOnNhd_goursatPotential (by omega) hh₀ hd₀,
    fun q s hs => (goursatPotential_paravector hd q).1 s hs, fun y => ?_⟩
  obtain ⟨-, h1, h2⟩ := goursatPotential_paravector (h := h) hd (ckSpaceEquiv m y)
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h1 h2 ⊢
  exact ⟨h1.symm, h2.symm⟩

/-! ### Lemma 7 -/

/-- `Scal[H] = h` and `Scal[z̄H] = 2x₀h − E_{m+1}h₀` for `H = h − e̅₀∂ₓh₀`, `∂₀h₀ = h`
[BDDeSS12, proof of Lemma 3, pp. 7–8]. -/
theorem cliffordScalarCoord_ckParavectorConj_mul_goursatPotential
    {h h₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hd : Differentiable ℝ h₀)
    (hh : ∀ y, fderiv ℝ h₀ y (EuclideanSpace.single 0 1) = h y) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    cliffordScalarCoord m (ckParavectorConj (ckSpaceEquiv m y) * (h y • 1 -
      smoothCKSpatialDirac (fun p => h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m))
        (ckSpaceEquiv m y))) = 2 * y 0 * h y - fderiv ℝ h₀ y y := by
  rw [smoothCKSpatialDirac_realLift (hd _), ContinuousLinearEquiv.symm_apply_apply,
    cliffordScalarCoord_ckParavectorConj_mul, fderiv_apply_self_eq_coord_add_sum, hh]
  simp only [ckSpaceEquiv_apply]
  ring

/-- **[BDDeSS12, Lemma 7, p. 10]**, `m ≥ 1`: for `h₀` harmonic on `ℝ^{m+1}` with `∂₀h₀ = h` and
`H = h − e̅₀∂ₓh₀`, every `j` has `Scal[z̄ʲH] = 2ʲx₀ʲh + g⁽ʲ⁾` with `g⁽ʲ⁾` smooth and `Δʲg⁽ʲ⁾ = 0`:
`g⁽⁰⁾ = 0`, `g⁽¹⁾ = −E_{m+1}h₀` (Proposition 2), and by `z̄² = 2x₀z̄ − ρ²`,
`g^{(j+2)} = 2x₀g^{(j+1)} − ρ²g⁽ʲ⁾ − 2ʲρ²x₀ʲh` (Propositions 1 and 3). -/
theorem exists_cliffordScalarCoord_ckParavectorConj_pow_mul_goursatPotential (hm : 1 ≤ m)
    {h h₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hh₀ : HarmonicOnNhd h₀ univ)
    (hh : ∀ y, fderiv ℝ h₀ y (EuclideanSpace.single 0 1) = h y) (j : ℕ) :
    ∃ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ, ContDiffOn ℝ ∞ g univ ∧
      (∀ y ∈ univ, (laplacian^[j] g) y = 0) ∧ ∀ y,
        cliffordScalarCoord m (ckParavectorConj (ckSpaceEquiv m y) ^ j * (h y • 1 -
          smoothCKSpatialDirac (fun p => h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m))
            (ckSpaceEquiv m y))) = 2 ^ j * y 0 ^ j * h y + g y := by
  set e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
  have hs₀ : ContDiffOn ℝ ∞ h₀ univ := (contDiff_of_harmonicOnNhd_univ hm hh₀).contDiffOn
  have hd : Differentiable ℝ h₀ := (contDiff_of_harmonicOnNhd_univ hm hh₀).differentiable (by simp)
  have hΔ₀ : ∀ y ∈ (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))), (laplacian^[1] h₀) y = 0 :=
    ((harmonicOnNhd_iff_polyharmonicOn_one isOpen_univ).1 hh₀).2
  have hhH : HarmonicOnNhd h univ := by
    have := harmonicOnNhd_fderiv_apply (by omega) hh₀ e₀
    convert this using 1
    funext y; exact (hh y).symm
  have hsh : ContDiffOn ℝ ∞ h univ := (contDiff_of_harmonicOnNhd_univ hm hhH).contDiffOn
  have hΔh : ∀ y ∈ (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))), (laplacian^[1] h) y = 0 :=
    ((harmonicOnNhd_iff_polyharmonicOn_one isOpen_univ).1 hhH).2
  set T : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun j y =>
    cliffordScalarCoord m (ckParavectorConj (ckSpaceEquiv m y) ^ j * (h y • 1 -
      smoothCKSpatialDirac (fun p => h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m))
        (ckSpaceEquiv m y))) with hT
  have hT0 : ∀ y, T 0 y = h y := fun y => by
    simp only [hT, pow_zero, one_mul]
    rw [smoothCKSpatialDirac_realLift (hd _), cliffordScalarCoord_smul_one_sub_ι]
  have hT1 : ∀ y, T 1 y = 2 * y 0 * h y - fderiv ℝ h₀ y y := fun y => by
    simp only [hT, pow_one]
    exact cliffordScalarCoord_ckParavectorConj_mul_goursatPotential hd hh y
  have hTr : ∀ j y, T (j + 2) y = 2 * y 0 * T (j + 1) y - ‖y‖ ^ 2 * T j y := fun j y => by
    simp only [hT]
    rw [cliffordScalarCoord_ckParavectorConj_pow_add_two_mul, ckNormSq_ckSpaceEquiv]
    rfl
  have hinner : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), y 0 = inner ℝ e₀ y := coord_zero_eq_inner
  -- the two-step induction
  let P : ℕ → Prop := fun j => ∃ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ, ContDiffOn ℝ ∞ g univ ∧
    (∀ y ∈ univ, (laplacian^[j] g) y = 0) ∧ ∀ y, T j y = 2 ^ j * y 0 ^ j * h y + g y
  have hP0 : P 0 := ⟨fun _ => 0, contDiffOn_const, fun y _ => rfl, fun y => by simp [hT0]⟩
  have hP1 : P 1 := by
    refine ⟨(-1 : ℝ) • fun y => fderiv ℝ h₀ y y, by
      rw [Pi.smul_def]; exact (contDiffOn_euler isOpen_univ hs₀).const_smul _,
      laplacian_iterate_smul_eqOn_zero isOpen_univ (contDiffOn_euler isOpen_univ hs₀) _
        (laplacian_iterate_euler_eqOn_zero isOpen_univ 1 hs₀ hΔ₀), fun y => ?_⟩
    rw [hT1]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hstep : ∀ j, P j → P (j + 1) → P (j + 2) := by
    rintro j ⟨g₀, hg₀s, hg₀Δ, hg₀⟩ ⟨g₁, hg₁s, hg₁Δ, hg₁⟩
    set A : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y => inner ℝ e₀ y * g₁ y
    set B : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y => ‖y‖ ^ 2 * g₀ y
    set C : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y => ‖y‖ ^ 2 * (inner ℝ e₀ y ^ j * h y)
    have hAs : ContDiffOn ℝ ∞ A univ := (innerSL ℝ e₀).contDiff.contDiffOn.mul hg₁s
    have hBs : ContDiffOn ℝ ∞ B univ := (contDiff_norm_sq ℝ).contDiffOn.mul hg₀s
    have hCs : ContDiffOn ℝ ∞ C univ :=
      (contDiff_norm_sq ℝ).contDiffOn.mul (contDiffOn_inner_pow_mul e₀ j hsh)
    have hAΔ : ∀ y ∈ (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))), (laplacian^[j + 2] A) y = 0 :=
      laplacian_iterate_inner_mul_eqOn_zero isOpen_univ e₀ (j + 1) hg₁s hg₁Δ
    have hBΔ : ∀ y ∈ (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))), (laplacian^[j + 2] B) y = 0 :=
      laplacian_iterate_succ_eqOn_zero isOpen_univ
        (laplacian_iterate_normSq_mul_eqOn_zero isOpen_univ j hg₀s hg₀Δ)
    have hCΔ : ∀ y ∈ (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))), (laplacian^[j + 2] C) y = 0 := by
      have h1 := laplacian_iterate_inner_pow_mul_eqOn_zero isOpen_univ e₀ 1 j hsh hΔh
      have h2 := laplacian_iterate_normSq_mul_eqOn_zero isOpen_univ (1 + j)
        (contDiffOn_inner_pow_mul e₀ j hsh) h1
      rw [show 1 + j + 1 = j + 2 by ring] at h2
      exact h2
    refine ⟨(2 : ℝ) • A + ((-1 : ℝ) • B + (-(2 : ℝ) ^ j) • C), ?_, ?_, fun y => ?_⟩
    · rw [Pi.add_def, Pi.add_def, Pi.smul_def, Pi.smul_def, Pi.smul_def]
      exact (hAs.const_smul _).add ((hBs.const_smul _).add (hCs.const_smul _))
    · have hB' : ContDiffOn ℝ ∞ ((-1 : ℝ) • B) univ := by
        rw [Pi.smul_def]; exact hBs.const_smul _
      have hC' : ContDiffOn ℝ ∞ ((-(2 : ℝ) ^ j) • C) univ := by
        rw [Pi.smul_def]; exact hCs.const_smul _
      have hA' : ContDiffOn ℝ ∞ ((2 : ℝ) • A) univ := by
        rw [Pi.smul_def]; exact hAs.const_smul _
      have hBC : ContDiffOn ℝ ∞ ((-1 : ℝ) • B + (-(2 : ℝ) ^ j) • C) univ := by
        rw [Pi.add_def]; exact hB'.add hC'
      exact laplacian_iterate_add_eqOn_zero isOpen_univ hA' hBC
        (laplacian_iterate_smul_eqOn_zero isOpen_univ hAs _ hAΔ)
        (laplacian_iterate_add_eqOn_zero isOpen_univ hB' hC'
          (laplacian_iterate_smul_eqOn_zero isOpen_univ hBs _ hBΔ)
          (laplacian_iterate_smul_eqOn_zero isOpen_univ hCs _ hCΔ))
    · rw [hTr, hg₁, hg₀]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, A, B, C, ← hinner]
      ring
  have hpair : ∀ j, P j ∧ P (j + 1) := fun j => by
    induction j with
    | zero => exact ⟨hP0, hP1⟩
    | succ j ih => exact ⟨ih.2, hstep j ih.1 ih.2⟩
  exact (hpair j).1

/-- **[BDDeSS12, Lemma 7, p. 10]**, both forms: `Scal[zʲH̄] = Scal[z̄ʲH] = 2ʲx₀ʲh + g⁽ʲ⁾` with `g⁽ʲ⁾`
`(j)`-polyharmonic on `ℝ^{m+1}`. -/
theorem cliffordScalarCoord_ckParavectorConj_pow_mul_goursatPotential (hm : 1 ≤ m)
    {h h₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hh₀ : HarmonicOnNhd h₀ univ)
    (hh : ∀ y, fderiv ℝ h₀ y (EuclideanSpace.single 0 1) = h y)
    {H : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hH : ∀ p, H p = h ((ckSpaceEquiv m).symm p) • 1 -
      smoothCKSpatialDirac (fun p => h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) p)
    (j : ℕ) :
    ∃ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ, PolyharmonicOn j g univ ∧ ∀ y,
      cliffordScalarCoord m (ckParavector (ckSpaceEquiv m y) ^ j * cliffordConj (H (ckSpaceEquiv m y))) =
          cliffordScalarCoord m (ckParavectorConj (ckSpaceEquiv m y) ^ j * H (ckSpaceEquiv m y)) ∧
        cliffordScalarCoord m (ckParavectorConj (ckSpaceEquiv m y) ^ j * H (ckSpaceEquiv m y)) =
          2 ^ j * y 0 ^ j * h y + g y := by
  obtain ⟨g, hgs, hgΔ, hg⟩ :=
    exists_cliffordScalarCoord_ckParavectorConj_pow_mul_goursatPotential hm hh₀ hh j
  refine ⟨g, polyharmonicOn_of_contDiffOn hgs hgΔ, fun y => ⟨
    cliffordScalarCoord_ckParavector_pow_mul_cliffordConj _ _ _, ?_⟩⟩
  rw [hH, ContinuousLinearEquiv.symm_apply_apply]
  exact hg y

/-! ### Lemma 3 -/

/-- **[BDDeSS12, Lemma 3, p. 7]**, `m ≥ 2`: for a real harmonic `h` on `ℝ^{m+1}` there are `G`, `H`
monogenic on `ℝ^{m+1}` with values in `ℝ ⊕ e̅₀ℝ^{(1)}_m`, `x₀h = ½ Scal[G + z̄H] = ½ Scal[Ḡ + zH̄]` and
`h = Scal H = Scal H̄`: `H = h − e̅₀∂ₓh₀` with `Scal[z̄H] = 2x₀h − E_{m+1}h₀`, and `G` of Lemma 2 for
the harmonic `E_{m+1}h₀` (Proposition 2). -/
theorem exists_coord_mul_eq_cliffordScalarCoord (hm : 2 ≤ m) {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh : HarmonicOnNhd h univ) :
    ∃ G H : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m,
      (SmoothCKMonogenicOnNhd G univ ∧
        ∀ q (s : Finset (Fin m)), 1 < s.card → euclideanCliffordCoordinateEquiv m (G q) s = 0) ∧
      (SmoothCKMonogenicOnNhd H univ ∧
        ∀ q (s : Finset (Fin m)), 1 < s.card → euclideanCliffordCoordinateEquiv m (H q) s = 0) ∧
      ∀ y, y 0 * h y = 1 / 2 * cliffordScalarCoord m (G (ckSpaceEquiv m y) +
          ckParavectorConj (ckSpaceEquiv m y) * H (ckSpaceEquiv m y)) ∧
        y 0 * h y = 1 / 2 * cliffordScalarCoord m (cliffordConj (G (ckSpaceEquiv m y)) +
          ckParavector (ckSpaceEquiv m y) * cliffordConj (H (ckSpaceEquiv m y))) ∧
        h y = cliffordScalarCoord m (H (ckSpaceEquiv m y)) ∧
        h y = cliffordScalarCoord m (cliffordConj (H (ckSpaceEquiv m y))) := by
  obtain ⟨h₀, hh₀, hd₀⟩ := exists_harmonic_fderiv_eq hm hh
  have hd := (contDiff_of_harmonicOnNhd_univ (by omega) hh₀).differentiable (by simp)
  have hE : HarmonicOnNhd (fun y => fderiv ℝ h₀ y y) univ :=
    (harmonicOnNhd_iff_polyharmonicOn_one isOpen_univ).2 (polyharmonicOn_euler (by omega) isOpen_univ
      ((harmonicOnNhd_iff_polyharmonicOn_one isOpen_univ).1 hh₀))
  obtain ⟨G, hG, hGp, hGs⟩ := exists_smoothCKMonogenicOnNhd_cliffordScalarCoord_eq hm hE
  refine ⟨G, _, ⟨hG, hGp⟩, ⟨smoothCKMonogenicOnNhd_goursatPotential (by omega) hh₀ hd₀,
    fun q s hs => (goursatPotential_paravector hd q).1 s hs⟩, fun y => ?_⟩
  obtain ⟨-, h1, h2⟩ := goursatPotential_paravector (h := h) hd (ckSpaceEquiv m y)
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h1 h2 ⊢
  have hT1 := cliffordScalarCoord_ckParavectorConj_mul_goursatPotential hd hd₀ y
  have hconj := cliffordScalarCoord_ckParavector_pow_mul_cliffordConj (ckSpaceEquiv m y) 1
    (h y • 1 - smoothCKSpatialDirac (fun p => h₀ ((ckSpaceEquiv m).symm p) •
      (1 : EuclideanCliffordAlgebra m)) (ckSpaceEquiv m y))
  simp only [pow_one] at hconj
  refine ⟨?_, ?_, h1.symm, h2.symm⟩
  · rw [map_add, hT1, ← (hGs y).1]
    ring
  · rw [map_add, hconj, hT1, cliffordScalarCoord_cliffordConj, ← (hGs y).1]
    ring

/-! ### Proposition 4 and Lemma 5 -/

/-- **[BDDeSS12, Proposition 4, p. 11]**, Goursat for polyharmonic functions, `m ≥ 2`: for a real
`(p)`-polyharmonic `h` on `ℝ^{m+1}` there are `H₀, …, H_{p−1}` monogenic on `ℝ^{m+1}` with values in
`ℝ ⊕ e̅₀ℝ^{(1)}_m` and `h = Scal[H₀ + z̄H₁ + ⋯ + z̄^{p−1}H_{p−1}] = Scal[H̄₀ + zH̄₁ + ⋯ + z^{p−1}H̄_{p−1}]`:
by induction, Lemma 6 (`exists_eq_sum_coord_pow_mul`) writes `h = g₁ + x₀^{p−1}h_{p−1}`, Lemma 7
`x₀^{p−1}h_{p−1} = 2^{1−p} Scal[z̄^{p−1}H_{p−1}] − 2^{1−p}g₂`, and `g₁ − 2^{1−p}g₂` is
`(p − 1)`-polyharmonic. -/
theorem exists_eq_cliffordScalarCoord_sum (hm : 2 ≤ m) (p : ℕ)
    {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hp : PolyharmonicOn p h univ) :
    ∃ H : ℕ → ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m,
      (∀ i, SmoothCKMonogenicOnNhd (H i) univ ∧
        ∀ q (s : Finset (Fin m)), 1 < s.card → euclideanCliffordCoordinateEquiv m (H i q) s = 0) ∧
      ∀ y, h y = cliffordScalarCoord m (∑ i ∈ Finset.range p,
          ckParavectorConj (ckSpaceEquiv m y) ^ i * H i (ckSpaceEquiv m y)) ∧
        h y = cliffordScalarCoord m (∑ i ∈ Finset.range p,
          ckParavector (ckSpaceEquiv m y) ^ i * cliffordConj (H i (ckSpaceEquiv m y))) := by
  -- the conjugate form follows termwise
  suffices key : ∃ H : ℕ → ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m,
      (∀ i, SmoothCKMonogenicOnNhd (H i) univ ∧
        ∀ q (s : Finset (Fin m)), 1 < s.card → euclideanCliffordCoordinateEquiv m (H i q) s = 0) ∧
      ∀ y, h y = cliffordScalarCoord m (∑ i ∈ Finset.range p,
          ckParavectorConj (ckSpaceEquiv m y) ^ i * H i (ckSpaceEquiv m y)) by
    obtain ⟨H, hH, hHs⟩ := key
    refine ⟨H, hH, fun y => ⟨hHs y, ?_⟩⟩
    rw [hHs y, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (cliffordScalarCoord_ckParavector_pow_mul_cliffordConj _ _ _).symm
  induction p generalizing h with
  | zero =>
    refine ⟨fun _ _ => 0, fun _ => ⟨smoothCKMonogenicOnNhd_zero, fun q s _ => by simp⟩,
      fun y => ?_⟩
    simpa using hp.2 y trivial
  | succ p ih =>
    obtain ⟨v, hvH, hv⟩ := exists_eq_sum_coord_pow_mul hm hp
    obtain ⟨h₀, hh₀, hd₀⟩ := exists_harmonic_fderiv_eq hm (hvH p)
    have hd := (contDiff_of_harmonicOnNhd_univ (by omega) hh₀).differentiable (by simp)
    obtain ⟨g, hgs, hgΔ, hg⟩ :=
      exists_cliffordScalarCoord_ckParavectorConj_pow_mul_goursatPotential (by omega) hh₀ hd₀ p
    set e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
    -- the lower part `h' = ∑_{i<p} x₀ⁱvᵢ − 2⁻ᵖg` is `(p)`-polyharmonic
    set h' : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y =>
      ∑ i ∈ Finset.range p, inner ℝ e₀ y ^ i * v i y + (-((2 : ℝ) ^ p)⁻¹) * g y with hh'
    have hvs : ∀ i, ContDiffOn ℝ ∞ (v i) univ := fun i =>
      (contDiff_of_harmonicOnNhd_univ (by omega) (hvH i)).contDiffOn
    have hS : ContDiffOn ℝ ∞ (fun y => ∑ i ∈ Finset.range p, inner ℝ e₀ y ^ i * v i y) univ :=
      ContDiffOn.sum fun i _ => contDiffOn_inner_pow_mul e₀ i (hvs i)
    have hSΔ : ∀ y ∈ (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        (laplacian^[p] (fun y => ∑ i ∈ Finset.range p, inner ℝ e₀ y ^ i * v i y)) y = 0 :=
      laplacian_iterate_finsetSum_eqOn_zero isOpen_univ _ (fun i _ => contDiffOn_inner_pow_mul e₀ i
        (hvs i)) fun i hi => by
          have h1 := laplacian_iterate_inner_pow_mul_eqOn_zero isOpen_univ e₀ 1 i (hvs i)
            ((harmonicOnNhd_iff_polyharmonicOn_one isOpen_univ).1 (hvH i)).2
          exact laplacian_iterate_eqOn_zero_of_le isOpen_univ
            (by have := Finset.mem_range.1 hi; omega) h1
    have hg' : ContDiffOn ℝ ∞ ((-((2 : ℝ) ^ p)⁻¹) • g) univ := by
      rw [Pi.smul_def]; exact hgs.const_smul _
    have hh'p : PolyharmonicOn p h' univ := by
      have heq : h' = (fun y => ∑ i ∈ Finset.range p, inner ℝ e₀ y ^ i * v i y) +
          (-((2 : ℝ) ^ p)⁻¹) • g := by
        funext y; simp [hh']
      rw [heq]
      refine polyharmonicOn_of_contDiffOn (by rw [Pi.add_def]; exact hS.add hg') ?_
      exact laplacian_iterate_add_eqOn_zero isOpen_univ hS hg' hSΔ
        (laplacian_iterate_smul_eqOn_zero isOpen_univ hgs _ hgΔ)
    obtain ⟨H', hH', hH'eq⟩ := ih hh'p
    set Hp : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m := fun q =>
      v p ((ckSpaceEquiv m).symm q) • 1 - smoothCKSpatialDirac (fun q =>
        h₀ ((ckSpaceEquiv m).symm q) • (1 : EuclideanCliffordAlgebra m)) q with hHp
    refine ⟨fun i => if i = p then fun q => ((2 : ℝ) ^ p)⁻¹ • Hp q else H' i, fun i => ?_,
      fun y => ?_⟩
    · by_cases hi : i = p
      · simp only [hi, ↓reduceIte]
        refine ⟨(smoothCKMonogenicOnNhd_goursatPotential (by omega) hh₀ hd₀).const_smul isOpen_univ _,
          fun q s hs => ?_⟩
        rw [map_smul, Pi.smul_apply, (goursatPotential_paravector hd q).1 s hs, smul_zero]
      · simp only [hi, ↓reduceIte]
        exact hH' i
    · have hsum : ∑ i ∈ Finset.range (p + 1), ckParavectorConj (ckSpaceEquiv m y) ^ i *
          (if i = p then fun q => ((2 : ℝ) ^ p)⁻¹ • Hp q else H' i) (ckSpaceEquiv m y) =
          ∑ i ∈ Finset.range p, ckParavectorConj (ckSpaceEquiv m y) ^ i * H' i (ckSpaceEquiv m y) +
            ((2 : ℝ) ^ p)⁻¹ • (ckParavectorConj (ckSpaceEquiv m y) ^ p * Hp (ckSpaceEquiv m y)) := by
        rw [Finset.sum_range_succ]
        simp only [↓reduceIte, mul_smul_comm]
        congr 1
        exact Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_range.1 hi).ne]
      have hHpy : Hp (ckSpaceEquiv m y) = v p y • 1 - smoothCKSpatialDirac (fun q =>
          h₀ ((ckSpaceEquiv m).symm q) • (1 : EuclideanCliffordAlgebra m)) (ckSpaceEquiv m y) := by
        simp only [hHp, ContinuousLinearEquiv.symm_apply_apply]
      rw [hsum, map_add, map_smul, ← hH'eq y, hHpy, hg y, hv y, Finset.sum_range_succ]
      have hinner : ∀ y, inner ℝ e₀ y = y 0 := fun y => (coord_zero_eq_inner y).symm
      simp only [hh', smul_eq_mul, hinner]
      field_simp
      ring

/-- **[BDDeSS12, Lemma 5, p. 8]**, Goursat for biharmonic functions, `m ≥ 2`: for a real biharmonic
`h⁽²⁾` on `ℝ^{m+1}` there are `G`, `H` monogenic on `ℝ^{m+1}` with values in `ℝ ⊕ e̅₀ℝ^{(1)}_m` and
`h⁽²⁾ = Scal[G + z̄H] = Scal[Ḡ + zH̄]` (`exists_eq_cliffordScalarCoord_sum` at `p = 2`). -/
theorem exists_eq_cliffordScalarCoord_add (hm : 2 ≤ m) {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hp : PolyharmonicOn 2 h univ) :
    ∃ G H : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m,
      (SmoothCKMonogenicOnNhd G univ ∧
        ∀ q (s : Finset (Fin m)), 1 < s.card → euclideanCliffordCoordinateEquiv m (G q) s = 0) ∧
      (SmoothCKMonogenicOnNhd H univ ∧
        ∀ q (s : Finset (Fin m)), 1 < s.card → euclideanCliffordCoordinateEquiv m (H q) s = 0) ∧
      ∀ y, h y = cliffordScalarCoord m (G (ckSpaceEquiv m y) +
          ckParavectorConj (ckSpaceEquiv m y) * H (ckSpaceEquiv m y)) ∧
        h y = cliffordScalarCoord m (cliffordConj (G (ckSpaceEquiv m y)) +
          ckParavector (ckSpaceEquiv m y) * cliffordConj (H (ckSpaceEquiv m y))) := by
  obtain ⟨H, hH, hHs⟩ := exists_eq_cliffordScalarCoord_sum hm 2 hp
  refine ⟨H 0, H 1, hH 0, hH 1, fun y => ?_⟩
  simpa [Finset.sum_range_succ] using hHs y

/-! ### Remark 1: `H̄` is anti-monogenic, `−e̅₀∂ₓh₀` is conjugate harmonic -/

/-- **[BDDeSS12, Remark 1, p. 7]**, `m ≥ 1`: for `h₀` harmonic with `∂₀h₀ = h`, `H̄ = Dh₀` is smooth with
`D̄H̄ = 0`: through the reflection `x₀ ↦ −x₀` (`smoothCKConjugateDirac_comp_neg`), `D̄(Dh₀)` is
`D` of `D̄` of the reflected harmonic function, monogenic. -/
theorem smoothCKConjugateDirac_conj_goursatPotential (hm : 1 ≤ m)
    {h h₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hh₀ : HarmonicOnNhd h₀ univ)
    (hh : ∀ y, fderiv ℝ h₀ y (EuclideanSpace.single 0 1) = h y) :
    ContDiff ℝ ∞ (ckCoordinates (fun p => cliffordConj (h ((ckSpaceEquiv m).symm p) • 1 -
      smoothCKSpatialDirac (fun p => h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) p))) ∧
    ∀ p, smoothCKConjugateDirac (fun p => cliffordConj (h ((ckSpaceEquiv m).symm p) • 1 -
      smoothCKSpatialDirac (fun p => h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) p)) p =
        0 := by
  have hd := (contDiff_of_harmonicOnNhd_univ hm hh₀).differentiable (by simp)
  set F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m :=
    fun p => h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m) with hF
  have hA : (fun p => cliffordConj (h ((ckSpaceEquiv m).symm p) • 1 - smoothCKSpatialDirac F p)) =
      smoothCKDirac F := funext fun p => (smoothCKDirac_realLift hd hh p).symm
  rw [hA]
  -- the reflected function
  set R := ckReflection m
  have hR : ∀ q : ℝ × EuclideanPoint m,
      R ((ckSpaceEquiv m).symm q) = (ckSpaceEquiv m).symm (-q.1, q.2) := fun q => by
    apply (ckSpaceEquiv m).injective
    rw [ckSpaceEquiv_ckReflection]
    simp
  have hh₁ : HarmonicOnNhd (h₀ ∘ R) univ := fun y _ =>
    harmonicAt_comp_linearIsometryEquiv R (hh₀ (R y) (mem_univ _))
  have hF₁ : (fun q => (h₀ ∘ R) ((ckSpaceEquiv m).symm q) • (1 : EuclideanCliffordAlgebra m)) =
      fun q => F (-q.1, q.2) := funext fun q => by simp [hF, hR]
  have hK : SmoothCKMonogenicOnNhd (smoothCKConjugateDirac fun q => F (-q.1, q.2)) univ := by
    rw [← hF₁]
    exact smoothCKMonogenicOnNhd_smoothCKConjugateDirac (by omega) isOpen_univ
      (harmonicOnNhd_ckCoordinates_realLift hh₁)
  set B : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m :=
    fun q => 0 - smoothCKConjugateDirac (fun q => F (-q.1, q.2)) q with hBdef
  have hB : SmoothCKMonogenicOnNhd B univ := smoothCKMonogenicOnNhd_zero.sub isOpen_univ hK
  have hDF : smoothCKDirac F = fun q => B (-q.1, q.2) := funext fun q => by
    simp only [hBdef, zero_sub, smoothCKConjugateDirac_comp_neg, neg_neg]
  have hBs : ContDiff ℝ ∞ (ckCoordinates B) :=
    contDiff_iff_contDiffAt.2 fun q => (hB q (mem_univ q)).1
  rw [hDF]
  refine ⟨?_, fun p => ?_⟩
  · have hc : ckCoordinates (fun q => B (-q.1, q.2)) = ckCoordinates B ∘ fun q => (-q.1, q.2) := rfl
    rw [hc]
    exact hBs.comp (contDiff_fst.neg.prodMk contDiff_snd)
  · rw [smoothCKConjugateDirac_comp_neg, (hB _ (mem_univ _)).2, neg_zero]

/-- The conjugate harmonic of [BDS02] from a harmonic potential: for `H` with harmonic smooth
coordinates on an open `Ω` and `∂₀H = U`, `V = −∂ₓH` is harmonic and solves [BDS02, (7)],
`∂₀V + ∂ₓU = 0`, `∂ₓV + ∂₀U = 0`, and `U + V = D̄H` is monogenic (the argument of
`ckTimePotential_conjugate`, for any such `H`). -/
theorem conjugateSystem_of_fderiv_eq {Ω : Set (ℝ × EuclideanPoint m)} (hΩ : IsOpen Ω)
    {H U : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hHh : HarmonicOnNhd (ckCoordinates H ∘ ckSpaceEquiv m) (ckSpaceEquiv m ⁻¹' Ω))
    (hGs : ContDiffOn ℝ ∞ (ckCoordinates H) Ω) (hUs : ContDiffOn ℝ ∞ (ckCoordinates U) Ω)
    (hGd0 : ∀ r ∈ Ω, fderiv ℝ (ckCoordinates H) r ((1 : ℝ), (0 : EuclideanPoint m)) = ckCoordinates U r) :
    HarmonicOnNhd (ckCoordinates (fun p => -smoothCKSpatialDirac H p) ∘ ckSpaceEquiv m)
        (ckSpaceEquiv m ⁻¹' Ω) ∧
      ∀ p ∈ Ω, smoothCKTimeDerivative (fun p => -smoothCKSpatialDirac H p) p +
          smoothCKSpatialDirac U p = 0 ∧
        smoothCKSpatialDirac (fun p => -smoothCKSpatialDirac H p) p + smoothCKTimeDerivative U p = 0 := by
  have hHlap := fun r (hr : r ∈ Ω) => fderiv_fderiv_ckCoordinates_laplacian_eq_zero hHh hr
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m,
      V = fun p => -smoothCKSpatialDirac H p := ⟨_, rfl⟩
  rw [← hVdef]
  obtain ⟨G, hGdef⟩ : ∃ G, G = ckCoordinates H := ⟨_, rfl⟩
  obtain ⟨Uc, hUcdef⟩ : ∃ Uc, Uc = ckCoordinates U := ⟨_, rfl⟩
  rw [← hGdef] at hGs hGd0 hHlap
  rw [← hUcdef] at hGd0 hUs
  have hdG : ∀ r ∈ Ω, DifferentiableAt ℝ G r := fun r hr =>
    (hGs.contDiffAt (hΩ.mem_nhds hr)).differentiableAt (by simp)
  have hdd : ∀ r ∈ Ω, DifferentiableAt ℝ (fderiv ℝ G) r := fun r hr =>
    ((hGs.contDiffAt (hΩ.mem_nhds hr)).fderiv_right (m := 1) (by norm_cast)).differentiableAt
      (by simp)
  have hsymm : ∀ r ∈ Ω, IsSymmSndFDerivAt ℝ G r := fun r hr =>
    (hGs.contDiffAt (hΩ.mem_nhds hr)).isSymmSndFDerivAt (by simp)
  have hd0 : ∀ r ∈ Ω, ∀ v : ℝ × EuclideanPoint m,
      fderiv ℝ (fderiv ℝ G) r v ((1 : ℝ), (0 : EuclideanPoint m)) = fderiv ℝ Uc r v := fun r hr v => by
    have hev : (fun r => fderiv ℝ G r ((1 : ℝ), (0 : EuclideanPoint m))) =ᶠ[𝓝 r] Uc :=
      Filter.eventually_of_mem (hΩ.mem_nhds hr) hGd0
    rw [fderiv_fderiv_apply_eq_fderiv (hdd r hr), hev.fderiv_eq]
  have hVc : EqOn (ckCoordinates V) (fun r => -∑ j, cliffordCoordinateMulι j
      (fderiv ℝ G r ((0 : ℝ), standardBasisVector j))) Ω := fun r hr => by
    show euclideanCliffordCoordinateEquiv m (V r) = _
    simp only [hVdef]
    rw [map_neg, euclideanCliffordCoordinateEquiv_smoothCKSpatialDirac (hGdef ▸ hdG r hr), hGdef]
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ G) Ω := hGs.fderiv_of_isOpen hΩ (by simp)
  have hVs : ContDiffOn ℝ ∞ (ckCoordinates V) Ω := by
    refine ContDiffOn.congr ?_ hVc
    exact (ContDiffOn.sum fun j _ => (cliffordCoordinateMulι j).contDiff.comp_contDiffOn
      ((ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates m)
        ((0 : ℝ), standardBasisVector j)).contDiff.comp_contDiffOn hfd)).neg
  have hVd : ∀ r ∈ Ω, ∀ w, fderiv ℝ (ckCoordinates V) r w =
      -∑ j, cliffordCoordinateMulι j (fderiv ℝ (fderiv ℝ G) r w ((0 : ℝ), standardBasisVector j)) :=
    fun r hr w => by
      have hS : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) r) r := (hdd r hr).hasFDerivAt
      have hap : ∀ v, HasFDerivAt (fun q => fderiv ℝ G q v)
          ((ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates m) v).comp
            (fderiv ℝ (fderiv ℝ G) r)) r := fun v =>
        (ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates m) v).hasFDerivAt.comp r hS
      have hsum : HasFDerivAt (fun r => -∑ j, cliffordCoordinateMulι j
          (fderiv ℝ G r ((0 : ℝ), standardBasisVector j)))
          (-∑ j, (cliffordCoordinateMulι j).comp ((ContinuousLinearMap.apply ℝ
            (EuclideanCliffordCoordinates m) ((0 : ℝ), standardBasisVector j)).comp
              (fderiv ℝ (fderiv ℝ G) r))) r :=
        (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
          (cliffordCoordinateMulι j).hasFDerivAt.comp r (hap ((0 : ℝ), standardBasisVector j))).neg
      have hev : ckCoordinates V =ᶠ[𝓝 r] fun r => -∑ j, cliffordCoordinateMulι j
          (fderiv ℝ G r ((0 : ℝ), standardBasisVector j)) :=
        Filter.eventually_of_mem (hΩ.mem_nhds hr) hVc
      rw [hev.fderiv_eq, hsum.fderiv]
      simp
  have hdV : ∀ r ∈ Ω, DifferentiableAt ℝ (ckCoordinates V) r := fun r hr =>
    (hVs.contDiffAt (hΩ.mem_nhds hr)).differentiableAt (by simp)
  have hdU : ∀ r ∈ Ω, DifferentiableAt ℝ (ckCoordinates U) r := fun r hr => by
    rw [← hUcdef]; exact (hUs.contDiffAt (hΩ.mem_nhds hr)).differentiableAt (by simp)
  have h7 : ∀ p ∈ Ω, smoothCKTimeDerivative V p + smoothCKSpatialDirac U p = 0 ∧
      smoothCKSpatialDirac V p + smoothCKTimeDerivative U p = 0 := fun p hp => by
    constructor
    · apply (euclideanCliffordCoordinateEquiv m).injective
      rw [map_add, map_zero, euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative (hdV p hp),
        hVd p hp, euclideanCliffordCoordinateEquiv_smoothCKSpatialDirac (hdU p hp), ← hUcdef,
        neg_add_eq_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(hsymm p hp).eq, hd0 p hp]
    · apply (euclideanCliffordCoordinateEquiv m).injective
      rw [map_add, map_zero, euclideanCliffordCoordinateEquiv_smoothCKSpatialDirac (hdV p hp),
        euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative (hdU p hp), ← hUcdef]
      simp only [hVd p hp, map_neg, map_sum, Finset.sum_neg_distrib]
      rw [sum_sum_cliffordCoordinateMulι_of_symm
        (fun k j => fderiv ℝ (fderiv ℝ G) p ((0 : ℝ), standardBasisVector k)
          ((0 : ℝ), standardBasisVector j)) (fun j k => (hsymm p hp).eq _ _), neg_neg,
        ← hd0 p hp]
      rw [add_comm]
      exact hHlap p hp
  obtain ⟨-, hVh, -⟩ := harmonicOnNhd_of_conjugateSystem hΩ (hUcdef ▸ hUs) hVs h7
  exact ⟨hVh, h7⟩

/-- **[BDDeSS12, Remark 1, p. 7]**, `m ≥ 1`: for `h₀` harmonic with `∂₀h₀ = h`, `−e̅₀∂ₓh₀` is a
conjugate harmonic function to `h` in the sense of [BDS02]: harmonic, and solving [BDS02, (7)]
with `U = h` (`conjugateSystem_of_fderiv_eq`). -/
theorem conjugateSystem_goursatPotential (hm : 1 ≤ m)
    {h h₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hh₀ : HarmonicOnNhd h₀ univ)
    (hh : ∀ y, fderiv ℝ h₀ y (EuclideanSpace.single 0 1) = h y) :
    HarmonicOnNhd (ckCoordinates (fun p => -smoothCKSpatialDirac (fun p =>
        h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) p) ∘ ckSpaceEquiv m) univ ∧
      ∀ p, smoothCKTimeDerivative (fun p => -smoothCKSpatialDirac (fun p =>
          h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) p) p +
          smoothCKSpatialDirac (fun p => h ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) p =
            0 ∧
        smoothCKSpatialDirac (fun p => -smoothCKSpatialDirac (fun p =>
          h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) p) p +
          smoothCKTimeDerivative (fun p => h ((ckSpaceEquiv m).symm p) •
            (1 : EuclideanCliffordAlgebra m)) p = 0 := by
  have hs₀ := contDiff_of_harmonicOnNhd_univ hm hh₀
  have hhH : HarmonicOnNhd h univ := by
    have := harmonicOnNhd_fderiv_apply (by omega) hh₀ (EuclideanSpace.single 0 1)
    convert this using 1
    funext y; exact (hh y).symm
  have hs := contDiff_of_harmonicOnNhd_univ hm hhH
  have h1 := conjugateSystem_of_fderiv_eq isOpen_univ (harmonicOnNhd_ckCoordinates_realLift hh₀)
    (U := fun p => h ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m))
    (by rw [ckCoordinates_realLift]
        exact ((hs₀.comp (ckSpaceEquiv m).symm.contDiff).smul contDiff_const).contDiffOn)
    (by rw [ckCoordinates_realLift]
        exact ((hs.comp (ckSpaceEquiv m).symm.contDiff).smul contDiff_const).contDiffOn)
    (fun r _ => by
      rw [(hasFDerivAt_ckCoordinates_realLift ((hs₀.differentiable (by simp)) _)).fderiv,
        ckCoordinates_realLift]
      simp [ckSpaceEquiv_symm_one_zero, hh])
  rw [preimage_univ] at h1
  exact ⟨h1.1, fun p => h1.2 p (mem_univ p)⟩

/-! ### The Euler operator (7) -/

/-- **`∂ₓ` of a real function is its gradient vector**: `∂ₓ(f 1) = ∑ᵢ (∂ᵢf) eᵢ`. -/
theorem smoothDirac_smul_one_eq_ι {n : ℕ} (f : EuclideanPoint n → ℝ) (x : EuclideanPoint n) :
    smoothDirac (fun y => f y • (1 : EuclideanCliffordAlgebra n)) x =
      CliffordAlgebra.ι (euclideanQuadraticForm n)
        (fun i => deriv (fun t => f (Function.update x i t)) (x i)) := by
  conv_rhs => rw [show (fun i => deriv (fun t => f (Function.update x i t)) (x i)) =
    ∑ i, deriv (fun t => f (Function.update x i t)) (x i) • standardBasisVector i from by
      funext j; simp [standardBasisVector, Finset.sum_apply, Pi.single_apply]]
  simp only [smoothDirac, smoothPartial_smul_one, map_sum, map_smul, smul_eq_mul, mul_smul_comm,
    mul_one]

/-- **The Euler operator** [BDDeSS12, (7), p. 4]: `−Scal(x ∂ₓ) f = ∑ᵢ xᵢ∂ᵢf` for real `f`. -/
theorem neg_cliffordScalarCoord_ι_mul_smoothDirac {n : ℕ} (f : EuclideanPoint n → ℝ)
    (x : EuclideanPoint n) :
    -cliffordScalarCoord n (CliffordAlgebra.ι (euclideanQuadraticForm n) x *
        smoothDirac (fun y => f y • (1 : EuclideanCliffordAlgebra n)) x) =
      ∑ i, x i * deriv (fun t => f (Function.update x i t)) (x i) := by
  rw [smoothDirac_smul_one_eq_ι, cliffordScalarCoord_ι_mul_ι, neg_neg]

/-- **[BDDeSS12, (7), p. 4]**: `E_{m+1} = −Scal(x ∂ₓ) = ∑_{i=0}^m xᵢ∂ᵢ = x₀∂₀ + E_m` on real functions
of `ℝ^{m+1}`. -/
theorem euler_eq_coord_zero_add {m : ℕ} (f : EuclideanPoint (m + 1) → ℝ) (x : EuclideanPoint (m + 1)) :
    -cliffordScalarCoord (m + 1) (CliffordAlgebra.ι (euclideanQuadraticForm (m + 1)) x *
        smoothDirac (fun y => f y • (1 : EuclideanCliffordAlgebra (m + 1))) x) =
      ∑ i, x i * deriv (fun t => f (Function.update x i t)) (x i) ∧
    ∑ i, x i * deriv (fun t => f (Function.update x i t)) (x i) =
      x 0 * deriv (fun t => f (Function.update x 0 t)) (x 0) +
        ∑ j : Fin m, x j.succ * deriv (fun t => f (Function.update x j.succ t)) (x j.succ) :=
  ⟨neg_cliffordScalarCoord_ι_mul_smoothDirac f x, Fin.sum_univ_succ _⟩

/-- **[BDDeSS12, Remark 1, p. 7]**, all of it, `m ≥ 1`: for `h₀` harmonic on `ℝ^{m+1}` with `∂₀h₀ = h`
and `H = h − e̅₀∂ₓh₀`: `H` is monogenic, `−e̅₀∂ₓh₀` is conjugate harmonic to `h` in the sense of
[BDS02], `H̄` is smooth with `D̄H̄ = 0`, `D̄h₀ = H` and `Dh₀ = H̄`. -/
theorem goursatPotential_spec (hm : 1 ≤ m) {h h₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh₀ : HarmonicOnNhd h₀ univ) (hh : ∀ y, fderiv ℝ h₀ y (EuclideanSpace.single 0 1) = h y)
    {H : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hH : ∀ p, H p = h ((ckSpaceEquiv m).symm p) • 1 -
      smoothCKSpatialDirac (fun p => h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) p) :
    SmoothCKMonogenicOnNhd H univ ∧
    (HarmonicOnNhd (ckCoordinates (fun p => -smoothCKSpatialDirac (fun p =>
        h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) p) ∘ ckSpaceEquiv m) univ ∧
      ∀ p, smoothCKTimeDerivative (fun p => -smoothCKSpatialDirac (fun p =>
          h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) p) p +
          smoothCKSpatialDirac (fun p => h ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) p =
            0 ∧
        smoothCKSpatialDirac (fun p => -smoothCKSpatialDirac (fun p =>
          h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) p) p +
          smoothCKTimeDerivative (fun p => h ((ckSpaceEquiv m).symm p) •
            (1 : EuclideanCliffordAlgebra m)) p = 0) ∧
    (ContDiff ℝ ∞ (ckCoordinates (fun p => cliffordConj (H p))) ∧
      ∀ p, smoothCKConjugateDirac (fun p => cliffordConj (H p)) p = 0) ∧
    smoothCKConjugateDirac (fun p => h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) = H ∧
    ∀ p, smoothCKDirac (fun p => h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) p =
      cliffordConj (H p) := by
  obtain rfl : H = _ := funext hH
  have hd := (contDiff_of_harmonicOnNhd_univ hm hh₀).differentiable (by simp)
  exact ⟨smoothCKMonogenicOnNhd_goursatPotential hm hh₀ hh, conjugateSystem_goursatPotential hm hh₀ hh,
    smoothCKConjugateDirac_conj_goursatPotential hm hh₀ hh, smoothCKConjugateDirac_realLift hd hh,
    smoothCKDirac_realLift hd hh⟩

end CliffordAnalysis

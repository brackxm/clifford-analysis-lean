/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.Quaternion
public import CliffordAnalysis.CKSmooth.Exponential
public import ClassicalAnalysis.Fourier.QuaternionicGabor

/-!
# The product kernel of the Clifford–Fourier transform of Bülow and Sommer, for `m = 1, 2`

The kernel `exp(−2πe₁u₁x₁) ⋯ exp(−2πe_m u_m x_m)` of the Clifford–Fourier transform in `ℝ_{0,m}`
([BHS13, (2.10), (2.12)], which traces it to [BDS82]) is [BDS82]'s `cliffordExpProduct x (List.finRange m) t`
at `t = −2πu`, `exp(θeⱼ) = cos θ + eⱼ sin θ`, and the transform `∫ f(x) ∏ⱼ exp(−2πeⱼuⱼxⱼ) dx` is
`kernelTransformRight (List.finRange m) f (−2πu)` (`Transform/FourierRight.lean`); `cliffordExpProduct_neg_two_pi`
writes the kernel in the form `∏ⱼ (cos(2πuⱼxⱼ) − eⱼ sin(2πuⱼxⱼ))`. For the two reductions
[BHS13] asserts:

* `euclideanComplexEquiv_cliffordExpProduct` — for `m = 1`, with `e₁` read as `i` (`ℝ_{0,1} ≅ ℂ`), the kernel
  is `e^{ix₁t₁}`, and `integral_euclideanComplexEquiv_mul_cliffordExpProduct` — the transform is then the
  classical Fourier transform;
* `cliffordQuaternionEquiv_cliffordExpProduct` — for `m = 2`, under `ℝ_{0,2} ≅ ℍ`, the kernel is
  `e^{ix₁t₁} e^{jx₂t₂}`, and `integral_cliffordQuaternionEquiv_mul_cliffordExpProduct` — on real signals the
  transform is Bülow and Sommer's quaternionic Fourier transform `quatFourier`, the real signal commuting
  with `e^{−2πiu₁x₁}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Complex CliffordAlgebra ClassicalAnalysis

namespace CliffordAnalysis

/-- **The kernel at `t = −2πu`** is `∏ⱼ exp(−2πeⱼuⱼxⱼ) = ∏ⱼ (cos(2πuⱼxⱼ) − eⱼ sin(2πuⱼxⱼ))`, the factors
in the order `j = 1, …, m`. -/
theorem cliffordExpProduct_neg_two_pi {m : ℕ} (x u : EuclideanPoint m) :
    cliffordExpProduct x (List.finRange m) (-(2 * π) • u) =
      (List.ofFn fun j : Fin m => Real.cos (2 * π * u j * x j) • (1 : EuclideanCliffordAlgebra m) -
        Real.sin (2 * π * u j * x j) • euclideanCliffordGenerator j).prod := by
  rw [cliffordExpProduct, List.ofFn_eq_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [cliffordExpFactor, euclideanCliffordGenerator, sub_eq_add_neg, ← neg_smul, ← Real.sin_neg,
    ← Real.cos_neg]
  congr 3 <;> simp <;> ring

/-- **For `m = 1` the kernel is `e^{ix₁t₁}`** under `ℝ_{0,1} ≅ ℂ`, `e₁ ↦ i`. -/
theorem euclideanComplexEquiv_cliffordExpProduct (x t : EuclideanPoint 1) :
    euclideanComplexEquiv (cliffordExpProduct x (List.finRange 1) t) = cexp ((x 0 * t 0 : ℝ) * I) := by
  rw [cliffordExpProduct, List.finRange_succ, List.finRange_zero]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, cliffordExpFactor,
    map_add, map_smul, map_one, euclideanComplexEquiv_ι]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [standardBasisVector, Complex.real_smul]

/-- **For `m = 1`, with `e₁` read as `i`, the transform is the classical Fourier transform**
`∫ e^{−2πiux} f(x) dx` of the `ℂ`-valued signal. -/
theorem integral_euclideanComplexEquiv_mul_cliffordExpProduct (f : ℝ → EuclideanCliffordAlgebra 1)
    (u : ℝ) :
    ∫ x : ℝ, euclideanComplexEquiv (f x * cliffordExpProduct (fun _ => x) (List.finRange 1)
        (fun _ => -(2 * π * u))) =
      ∫ x : ℝ, cexp (-(2 * π * u * x : ℝ) * I) * euclideanComplexEquiv (f x) := by
  congr 1; funext x
  rw [map_mul, euclideanComplexEquiv_cliffordExpProduct, mul_comm]
  congr 3; push_cast; ring

/-- **For `m = 2` the kernel is `e^{ix₁t₁} e^{jx₂t₂}`** under `ℝ_{0,2} ≅ ℍ`, `e₁ ↦ i`, `e₂ ↦ j`. -/
theorem cliffordQuaternionEquiv_cliffordExpProduct (x t : EuclideanPoint 2) :
    cliffordQuaternionEquiv (cliffordExpProduct x (List.finRange 2) t) =
      quatExpI (x 0 * t 0) * quatExpJ (x 1 * t 1) := by
  rw [cliffordExpProduct, List.finRange_succ, List.finRange_succ, List.finRange_zero]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_mul,
    cliffordExpFactor, map_add, map_smul, map_one, cliffordQuaternionEquiv_ι, quatExpI_eq, quatExpJ_eq]
  ext <;> simp [standardBasisVector]

/-- **For `m = 2`, on real signals, the transform is Bülow and Sommer's quaternionic Fourier
transform** `F^q[f](u) = ∫ e^{−2πiu₁x₁} f(x) e^{−2πju₂x₂} dx`. -/
theorem integral_cliffordQuaternionEquiv_mul_cliffordExpProduct (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ) :
    ∫ x : ℝ × ℝ, cliffordQuaternionEquiv (algebraMap ℝ _ (f x) *
        cliffordExpProduct ![x.1, x.2] (List.finRange 2) ![-(2 * π * u.1), -(2 * π * u.2)]) =
      quatFourier (fun x => (f x : Quaternion ℝ)) u := by
  unfold quatFourier
  congr 1; funext x
  rw [map_mul, AlgEquiv.commutes, cliffordQuaternionEquiv_cliffordExpProduct, ← mul_assoc,
    Quaternion.algebraMap_def, Quaternion.coe_commutes]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 3 <;> ring

end CliffordAnalysis

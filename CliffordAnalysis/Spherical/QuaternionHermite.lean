/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.CliffordHermiteTransform
public import CliffordAnalysis.Smooth.QuaternionCornerCoordinates
public import ClassicalAnalysis.Algebra.ComplexQuaternion

/-!
# The quaternionic Hermite polynomials

[BDeSSqh] rewrites the Clifford–Hermite transform of [BDeSS03] in `ℝ³` in quaternionic analysis:
`ℝ³` is embedded in the pure quaternions, `x = x e₁ + y e₂ + z e₁₂` with `e₁, e₂, e₁₂ = i, j, k`, and
the Dirac operator is `∂ = e₁∂_x + e₂∂_y + e₁₂∂_z`.  This file sets up the transport from the Clifford
library: the algebra map `φ = quaternionCornerHom : Cl_{0,3} → ℍ`, `eⱼ ↦ i, j, k`
(`Euclidean/QuaternionCorner.lean`), intertwines the conjugations, the integrals
and the Dirac operators, and the `ℍ`-Hermite polynomials are the images of the radial
Clifford–Hermite polynomials of `ℝ³`.  It also states the definitions of [BDeSSqh, §§3–5].

## Main definitions

* `pureQuaternionUnit` — `e₁, e₂, e₁₂`;
* `spaceQuaternionPartial`, `spaceQuaternionDirac` — `∂ⱼ` and `∂` on `ℍ`-valued functions on `ℝ³`;
* `quaternionHermite` — `H_n(x)`;
* `quaternionFourier`, `cliffordQuaternionCoordVecCLM` — the Fourier transform
  `F̂(u) = ∫ e^{−i⟨x,u⟩} F(x) dV(x)`, with values in the complex quaternions of
  `ClassicalAnalysis/Algebra/ComplexQuaternion.lean` (their conjugation `ī = −i` is `quaternionConjC`);
* `quaternionHermiteFunction`, `quaternionHermiteCoeff`, `quaternionHermiteFilter`,
  `quaternionHermitePattern` — `K_n^σ`, `L_n^σ(p)`, `D_n^σ`, `Q_n^σ` of [BDeSSqh, §4.2];
* `quaternionHermiteWavelet`, `quaternionHermiteWaveletFamily`, `quaternionHermiteCWT` — `ψ_n`,
  `ψ_n^{a,b}`, `F_n(a, b)` of [BDeSSqh, §5].

## Main results

* `quaternionCornerHom_cliffordConj`, `quaternionCornerHom_cliffordIntegral`,
  `quaternionCornerHom_smoothDirac`, `quaternionCornerHom_iterate_smoothDirac` — the transport;
* `quaternionCornerHom_cliffordHermiteRadial` — `φ(H_n) = H_n`;
* `quaternionHermite_eq_rodrigues` — **Rodrigues' formula** `H_n(x) = (−1)ⁿ e^{|x|²/2} ∂ⁿ e^{−|x|²/2}`;
* `cliffordQuaternionCoordVecCLM_cliffordC` — the transport of the complex coordinates.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real

namespace CliffordAnalysis

open ClassicalAnalysis

local notation "ι₃" => CliffordAlgebra.ι (euclideanQuadraticForm 3)

/-! ## `Cl_{0,3} → ℍ` -/

/-- The quaternionic units `e₁, e₂, e₁₂`, i.e. `i, j, k`: `pureQuaternionUnit j = u_j`. -/
def pureQuaternionUnit (j : Fin 3) : Quaternion ℝ := pureQuaternion (Pi.single j 1)

/-- The map intertwines the Clifford conjugation with the quaternion conjugation:
`φ(ā) = \overline{φ(a)}`. -/
theorem quaternionCornerHom_cliffordConj (a : EuclideanCliffordAlgebra 3) :
    quaternionCornerHom (cliffordConj a) = star (quaternionCornerHom a) := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r =>
      rw [cliffordConj_apply, CliffordAlgebra.involute.commutes, CliffordAlgebra.reverse.commutes,
        AlgHom.commutes]
      exact (Quaternion.star_coe r).symm
  | ι v => rw [cliffordConj_ι, map_neg, quaternionCornerHom_ι_eq_pureQuaternion, star_pureQuaternion]
  | mul a b ha hb => rw [cliffordConj_mul, map_mul, map_mul, hb, ha, star_mul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, star_add]

/-- An integrable Clifford-valued function has an integrable image in `ℍ`. -/
theorem Integrable.quaternionCornerHom {F : EuclideanPoint 3 → EuclideanCliffordAlgebra 3}
    (hF : Integrable fun x => euclideanCliffordCoordinateEquiv 3 (F x)) :
    Integrable fun x => quaternionCornerHom (F x) := by
  simpa only [← quaternionCornerHom_eq_coordInv] using quaternionCornerCoordInv.integrable_comp hF

/-- **The map commutes with the Clifford integral**: `φ(∫ F) = ∫ φ(F)` for `F` integrable. -/
theorem quaternionCornerHom_cliffordIntegral {F : EuclideanPoint 3 → EuclideanCliffordAlgebra 3}
    (hF : Integrable fun x => euclideanCliffordCoordinateEquiv 3 (F x)) :
    quaternionCornerHom (cliffordIntegral F) = ∫ x, quaternionCornerHom (F x) := by
  rw [cliffordIntegral, quaternionCornerHom_eq_coordInv, LinearEquiv.apply_symm_apply,
    ← quaternionCornerCoordInv.integral_comp_comm hF]
  simp only [← quaternionCornerHom_eq_coordInv]

/-! ## The quaternionic Dirac operator -/

/-- The partial derivative `∂ⱼ F` of an `ℍ`-valued function on `ℝ³`, along the coordinate line. -/
def spaceQuaternionPartial (j : Fin 3) (F : EuclideanPoint 3 → Quaternion ℝ) (x : EuclideanPoint 3) :
    Quaternion ℝ :=
  deriv (fun t : ℝ => F (Function.update x j t)) (x j)

/-- **The quaternionic Dirac operator** `∂ = e₁ ∂_x + e₂ ∂_y + e₁₂ ∂_z` on `ℍ`-valued functions on
`ℝ³`, acting from the left. -/
def spaceQuaternionDirac (F : EuclideanPoint 3 → Quaternion ℝ) (x : EuclideanPoint 3) : Quaternion ℝ :=
  ∑ j, pureQuaternionUnit j * spaceQuaternionPartial j F x

/-- The partial derivative is the Fréchet derivative along `eⱼ`, for `F` differentiable at `x`. -/
theorem spaceQuaternionPartial_eq_fderiv (j : Fin 3) {F : EuclideanPoint 3 → Quaternion ℝ}
    {x : EuclideanPoint 3} (hF : DifferentiableAt ℝ F x) :
    spaceQuaternionPartial j F x = fderiv ℝ F x (Pi.single j 1) := by
  have hupdate : HasDerivAt (Function.update x j) (Pi.single j 1) (x j) :=
    hasDerivAt_update x j (x j)
  have hg : HasFDerivAt F (fderiv ℝ F x) (Function.update x j (x j)) := by
    rw [Function.update_eq_self j x]
    exact hF.hasFDerivAt
  exact (hg.comp_hasDerivAt (x j) hupdate).deriv

/-- **The map intertwines the partial derivatives**, for `f` with differentiable coordinates at
`x`: `φ(∂ⱼ f(x)) = ∂ⱼ(φ ∘ f)(x)`. -/
theorem quaternionCornerHom_smoothPartial (j : Fin 3) {f : EuclideanPoint 3 → EuclideanCliffordAlgebra 3}
    {x : EuclideanPoint 3} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    quaternionCornerHom (smoothPartial j f x) = spaceQuaternionPartial j (fun y => quaternionCornerHom (f y)) x := by
  have hc : (fun y => quaternionCornerHom (f y)) = quaternionCornerCoordInv ∘ cliffordCoordinates f := by
    funext y; simp [cliffordCoordinates, quaternionCornerHom_eq_coordInv]
  have hd : HasFDerivAt (fun y => quaternionCornerHom (f y))
      (quaternionCornerCoordInv.comp (fderiv ℝ (cliffordCoordinates f) x)) x := by
    rw [hc]; exact quaternionCornerCoordInv.hasFDerivAt.comp x hf.hasFDerivAt
  rw [spaceQuaternionPartial_eq_fderiv j hd.differentiableAt, hd.fderiv, quaternionCornerHom_eq_coordInv]
  have h := cliffordCoordinates_smoothPartial_apply j f x hf
  rw [cliffordCoordinates_apply] at h
  rw [h]
  rfl

/-- **The map intertwines the Dirac operators**: `φ(∂f(x)) = ∂(φ ∘ f)(x)`. -/
theorem quaternionCornerHom_smoothDirac {f : EuclideanPoint 3 → EuclideanCliffordAlgebra 3}
    {x : EuclideanPoint 3} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    quaternionCornerHom (smoothDirac f x) = spaceQuaternionDirac (fun y => quaternionCornerHom (f y)) x := by
  simp only [smoothDirac, spaceQuaternionDirac, map_sum, smul_eq_mul, map_mul, quaternionCornerHom_ι_eq_pureQuaternion,
    quaternionCornerHom_smoothPartial _ hf, standardBasisVector, pureQuaternionUnit]

/-- `φ(∂ⁿ f) = ∂ⁿ(φ ∘ f)` for smooth `f`. -/
theorem quaternionCornerHom_iterate_smoothDirac {f : EuclideanPoint 3 → EuclideanCliffordAlgebra 3}
    (hf : CliffordSmooth f) (n : ℕ) (x : EuclideanPoint 3) :
    quaternionCornerHom (smoothDirac^[n] f x) =
      spaceQuaternionDirac^[n] (fun y => quaternionCornerHom (f y)) x := by
  induction n generalizing f x with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih hf.smoothDirac]
      exact congrArg (fun F => spaceQuaternionDirac^[n] F x) (funext fun y =>
        quaternionCornerHom_smoothDirac (hf.differentiable_cliffordCoordinates y))

/-! ## The `ℍ`-Hermite polynomials -/

/-- **The `ℍ`-Hermite polynomials** `H_n(x)`, `x = x e₁ + y e₂ + z e₁₂`: the radial
Clifford–Hermite polynomial of `ℝ³`, `hermiteRadial 3 n`, evaluated at the pure quaternion `x`. -/
def quaternionHermite (n : ℕ) (x : EuclideanPoint 3) : Quaternion ℝ :=
  Polynomial.aeval (pureQuaternion x) (hermiteRadial 3 n)

/-- `φ(H_n(x)) = H_n(x)`: the `ℍ`-Hermite polynomials are the images of the radial
Clifford–Hermite polynomials of `ℝ³`. -/
theorem quaternionCornerHom_cliffordHermiteRadial (n : ℕ) (x : EuclideanPoint 3) :
    quaternionCornerHom (cliffordHermiteRadial 3 0 n x) = quaternionHermite n x := by
  rw [cliffordHermiteRadial, ← Polynomial.aeval_algHom_apply, quaternionCornerHom_ι_eq_pureQuaternion]
  rfl

theorem quaternionCornerHom_smul_one (r : ℝ) :
    quaternionCornerHom (r • (1 : EuclideanCliffordAlgebra 3)) = r • (1 : Quaternion ℝ) := by
  rw [map_smul, map_one]

theorem cliffordSmooth_gaussian_smul_one (c : ℝ) :
    CliffordSmooth fun y : EuclideanPoint 3 =>
      Real.exp (-euclideanNormSq y / c) • (1 : EuclideanCliffordAlgebra 3) := by
  unfold CliffordSmooth
  simp only [map_smul]
  exact (contDiff_euclideanNormSq.neg.div_const c).exp.smul contDiff_const

/-- **Rodrigues' formula** [BDeSSqh, §4.1]: `H_n(x) = (−1)ⁿ e^{|x|²/2} ∂ⁿ e^{−|x|²/2}`. -/
theorem quaternionHermite_eq_rodrigues (n : ℕ) (x : EuclideanPoint 3) :
    quaternionHermite n x =
      ((-1) ^ n * Real.exp (euclideanNormSq x / 2)) •
        spaceQuaternionDirac^[n] (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : Quaternion ℝ)) x := by
  rw [← quaternionCornerHom_cliffordHermiteRadial, cliffordHermiteRadial_zero_eq_rodrigues, map_smul,
    quaternionCornerHom_iterate_smoothDirac (cliffordSmooth_gaussian_smul_one 2)]
  simp only [quaternionCornerHom_smul_one]

/-! ## Complex quaternions and the Fourier transform -/

/-- **The Fourier transform** of an `ℍ`-valued function on `ℝ³` [BDeSSqh, §3],
`F̂(u) = ∫ exp(−i⟨x, u⟩) F(x) dV(x)`, with values in the complex quaternions. -/
def quaternionFourier (F : EuclideanPoint 3 → Quaternion ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    Quaternion ℂ :=
  quaternionOfCoordC (∫ x : EuclideanSpace ℝ (Fin 3),
    Complex.exp (-(Complex.I * (inner ℝ x u : ℝ))) • quaternionCoordC (F (WithLp.ofLp x)))

/-- The map `φ` on the complex coordinates of `ℂ_3`. -/
def cliffordQuaternionCoordVecCLM : CliffordCoordVec 3 →L[ℂ] EuclideanSpace ℂ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => ∑ A, w A • quaternionCoordC (quaternionCornerHom (euclideanCliffordBasis 3 A))
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [Finset.smul_sum, smul_smul] }

theorem cliffordQuaternionCoordVecCLM_cliffordC (a : EuclideanCliffordAlgebra 3) :
    cliffordQuaternionCoordVecCLM (cliffordC 3 a) = quaternionCoordC (quaternionCornerHom a) := by
  have ha : a = ∑ A, euclideanCliffordCoordinateEquiv 3 a A • euclideanCliffordBasis 3 A := by
    conv_lhs => rw [← (euclideanCliffordBasis 3).sum_repr a]
    rfl
  show ∑ A, (cliffordC 3 a A) • quaternionCoordC (quaternionCornerHom (euclideanCliffordBasis 3 A)) = _
  conv_rhs => rw [ha]
  simp only [map_sum, map_smul, cliffordC_apply]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Complex.coe_smul]

/-! ## The `ℍ`-Hermite transform and the `ℍ`-Hermite wavelets: definitions -/

/-- **The orthogonal functions** `K_n^σ(x) = V^σ(x) H_n(√2 x/σ)` of [BDeSSqh, §4.2]. -/
def quaternionHermiteFunction (σ : ℝ) (n : ℕ) (x : EuclideanPoint 3) : Quaternion ℝ :=
  cliffordHermiteWindow σ x • quaternionHermite n ((√2 / σ) • x)

/-- **The `ℍ`-Hermite coefficients** of an `ℍ`-valued signal `L` [BDeSSqh, §4.2]:
`L_n^σ(p) = 2^{3/2}/(σ³ γ_n) ∫ L(x) H_n(√2(x − p)/σ) V^σ(x − p)² dV(x)`. -/
def quaternionHermiteCoeff (σ : ℝ) (L : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ) (p : EuclideanPoint 3) :
    Quaternion ℝ :=
  (2 ^ ((3 : ℝ) / 2) / (σ ^ 3 * cliffordHermiteTransformConst 3 n 0)) •
    ∫ x, cliffordHermiteWindow σ (x - p) ^ 2 • (L x * quaternionHermite n ((√2 / σ) • (x - p)))

/-- **The `ℍ`-Hermite filter functions** of [BDeSSqh, §4.2]:
`D_n^σ(x) = 2^{3/2}/(σ³ γ_n) H_n(−√2 x/σ) V^σ(−x)²`. -/
def quaternionHermiteFilter (σ : ℝ) (n : ℕ) (x : EuclideanPoint 3) : Quaternion ℝ :=
  (2 ^ ((3 : ℝ) / 2) / (σ ^ 3 * cliffordHermiteTransformConst 3 n 0) * cliffordHermiteWindow σ (-x) ^ 2) •
    quaternionHermite n (-((√2 / σ) • x))

/-- **The pattern functions** `Q_j^σ(x) = K̄_j^σ(x)/W^σ(x)` of [BDeSSqh, §4.2]. -/
def quaternionHermitePattern (σ : ℝ) (P : Set (EuclideanPoint 3)) (n : ℕ) (x : EuclideanPoint 3) :
    Quaternion ℝ :=
  (cliffordHermiteWeight σ P x)⁻¹ • star (quaternionHermiteFunction σ n x)

/-- **The `ℍ`-Hermite wavelets** `ψ_n(x) = exp(−|x|²/2) H_n(x)` of [BDeSSqh, §5.2]. -/
def quaternionHermiteWavelet (n : ℕ) (x : EuclideanPoint 3) : Quaternion ℝ :=
  Real.exp (-euclideanNormSq x / 2) • quaternionHermite n x

/-- **The wavelet family** `ψ_n^{a,b}(x) = a^{−3/2} ψ_n((x − b)/a)` of [BDeSSqh, §5.3]. -/
def quaternionHermiteWaveletFamily (n : ℕ) (a : ℝ) (b x : EuclideanPoint 3) : Quaternion ℝ :=
  (a ^ (-(3 : ℝ) / 2)) • quaternionHermiteWavelet n (a⁻¹ • (x - b))

/-- **The `ℍ`-Hermite continuous wavelet transform** (7) of [BDeSSqh, §5.3]:
`F_n(a, b) = ∫ ψ̄_n^{a,b}(x) F(x) dV(x)`. -/
def quaternionHermiteCWT (F : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ) (a : ℝ) (b : EuclideanPoint 3) :
    Quaternion ℝ :=
  ∫ x, star (quaternionHermiteWaveletFamily n a b x) * F x

end CliffordAnalysis

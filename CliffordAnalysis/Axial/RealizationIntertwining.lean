/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Axial.Realization
import CliffordAnalysis.CK.RieszSystem
import CliffordAnalysis.Axial.FueterSceLocal

/-!
# The realization intertwines the polynomial and the smooth CK operators

`Axial/Realization.lean` realizes a CK polynomial `f` as the function `ckRealize n f` of
`(x₀, x) ∈ ℝ × ℝⁿ` and checks the two computations of `∂₀ + D` and `Δ_{n+1}` against each other
on the axial monomials `x₀ᵃ xᵇ`.  This file proves the intertwining on every CK polynomial, and
reads the polynomial Fueter–Sce and Sommen theorems off the smooth ones.

* **Intertwining.**  `ckRealize n f` is `C^∞` (`ckRealize_ckSmooth`), and
  `∂₀`, `D`, `∂₀ + D`, `∂₀ − D` and `Δ_{n+1}` of the realization are the realizations of the
  polynomial operators (`smoothCKTimeDerivative_ckRealize`, `smoothCKSpatialDirac_ckRealize`,
  `smoothCKDirac_ckRealize`, `smoothCKConjugateDirac_ckRealize`, `smoothCKLaplacian_ckRealize`).
  The route is coordinatewise: the `e_S`-coordinate of `ckRealize n f` at `(x₀, x)` is the
  evaluation of the coordinate polynomial `ckCoord S f`
  (`euclideanCliffordCoordinateEquiv_ckRealize`),
  and along a coordinate line a real polynomial has the derivative of `MvPolynomial.pderiv`
  (`mvPolynomial_hasDerivAt_update`), the `n + 1`-variable form of
  `mvPolynomial_hasDerivAt_coordinate`.
* **Faithfulness.**  `ckRealize` is injective (`ckRealize_injective`): a real polynomial vanishing
  on `ℝ^{n+1}` is zero (`MvPolynomial.funext`), coordinate by coordinate.  Hence `ckRealize n f` is
  smooth monogenic exactly when `f` is CK-monogenic
  (`ckSmooth_and_smoothCKDirac_ckRealize_eq_zero_iff`, `smoothCKMonogenicOnNhd_univ_ckRealize_iff`).
* **Fueter–Sce and Sommen from the smooth theorems.**  `(x₀ + x)ᵏ` realizes to the axial function
  `aₖ(x₀, |x|²) + x bₖ(x₀, |x|²)` with polynomial coefficients from
  `(x₀ + x)ᵏ⁺¹ = (x₀ + x)(x₀ + x)ᵏ`
  and `x² = −|x|²` (`paravectorPowAxial`, `ckRealize_ckPosition_pow`); `(aₖ, bₖ)` satisfies the
  axial Cauchy–Riemann equations of `axial_cauchyRiemann` (`paravectorPowAxial_cauchyRiemann`), as
  the coefficients of the holomorphic `zᵏ` should.  Realizing, the smooth Fueter–Sce theorem
  `smoothCKDirac_smoothCKLaplacian_iterate_smoothAxial` and the injectivity give the polynomial one
  (`ckDirac_ckLaplacian_iterate_ckPosition_pow_of_smooth`), a proof independent of Sce's recursion
  on coefficient arrays in `CK/FueterSce.lean`; likewise Sommen's theorem
  (`ckDirac_ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_of_smooth`) from
  `smoothCKDirac_smoothCKLaplacian_iterate_smoothAxialMul_polynomial`.  The smooth closed forms
  give the realizations of the two polynomials (`ckRealize_ckLaplacian_iterate_ckPosition_pow`,
  `ckRealize_ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift`).
-/

open scoped BigOperators ContDiff

noncomputable section

namespace CliffordAnalysis

open MvPolynomial

variable {n : ℕ}

/-! ### Real polynomials along coordinate lines -/

/-- Along the `v`-th coordinate line, evaluation of a real polynomial in any set of variables has
the derivative obtained by evaluating the formal partial derivative. -/
theorem mvPolynomial_hasDerivAt_update {σ : Type*} [DecidableEq σ] (q : MvPolynomial σ ℝ)
    (v : σ) (y : σ → ℝ) :
    HasDerivAt (fun t : ℝ => MvPolynomial.eval (Function.update y v t) q)
      (MvPolynomial.eval y (MvPolynomial.pderiv v q)) (y v) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
      convert! (hasDerivAt_const (y v) a) using 1 <;> simp
  | add p q hp hq =>
      convert! hp.add hq using 1
      · funext t
        simp
      · simp
  | mul_X p w hp =>
      by_cases hwv : w = v
      · subst w
        convert! hp.mul (hasDerivAt_id (𝕜 := ℝ) (y v)) using 1
        · funext t
          simp
        · simp [add_comm, mul_comm]
      · convert! hp.mul (hasDerivAt_const (y v) (y w)) using 1
        · funext t
          simp [hwv]
        · simp [hwv, mul_comm]

/-- Moving `x₀` is updating the `none` variable. -/
theorem ckEvalPoint_update_none (t : ℝ) (p : ℝ × EuclideanPoint n) :
    ckEvalPoint (t, p.2) = Function.update (ckEvalPoint p) none t := by
  funext o
  cases o <;> simp [ckEvalPoint]

/-- Moving `xᵢ` is updating the `some i` variable. -/
theorem ckEvalPoint_update_some (i : Fin n) (t : ℝ) (p : ℝ × EuclideanPoint n) :
    ckEvalPoint (p.1, Function.update p.2 i t) = Function.update (ckEvalPoint p) (some i) t := by
  funext o
  cases o with
  | none => simp [ckEvalPoint]
  | some j => by_cases h : j = i <;> simp [ckEvalPoint, h]

/-! ### Coordinates of the realization -/

/-- **The `e_S`-coordinate of `ckRealize n f` at `(x₀, x)` is the value of the coordinate
polynomial `ckCoord S f` there.** -/
theorem euclideanCliffordCoordinateEquiv_ckRealize (f : CKPolynomial n) (p : ℝ × EuclideanPoint n)
    (S : Finset (Fin n)) :
    euclideanCliffordCoordinateEquiv n (ckRealize n f p) S =
      MvPolynomial.eval (ckEvalPoint p) (ckCoord S f) := by
  induction f using TensorProduct.inductionOn with
  | tmul c q =>
      rw [show c ⊗ₜ[ℝ] q = CKPolynomial.tmul c q from rfl, ckRealize_tmul, ckCoord_tmul,
        map_smul, Pi.smul_apply, smul_eq_mul, MvPolynomial.smul_eval, mul_comm]
      rfl
  | add f g hf hg => simp only [map_add, Pi.add_apply, hf, hg]

/-- The coordinate polynomials of a CK derivative are the derivatives of the coordinate
polynomials. -/
theorem ckCoord_ckPartialDerivative (S : Finset (Fin n)) (v : Option (Fin n)) (f : CKPolynomial n) :
    ckCoord S (ckPartialDerivative v f) = MvPolynomial.pderiv v (ckCoord S f) := by
  induction f using TensorProduct.inductionOn with
  | tmul c q =>
      rw [show c ⊗ₜ[ℝ] q = CKPolynomial.tmul c q from rfl, ckPartialDerivative_tmul, ckCoord_tmul,
        ckCoord_tmul, Derivation.map_smul]
  | add f g hf hg => simp only [map_add, hf, hg]

/-- A real polynomial in the CK variables is `C^∞` as a function of `(x₀, x)`. -/
theorem contDiff_eval_ckEvalPoint (q : MvPolynomial (Option (Fin n)) ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanPoint n => MvPolynomial.eval (ckEvalPoint p) q) := by
  induction q using MvPolynomial.induction_on with
  | C r => simpa using contDiff_const
  | add q r hq hr => simpa using hq.add hr
  | mul_X q o hq =>
      simp only [map_mul, eval_X]
      refine hq.mul ?_
      cases o with
      | none => exact contDiff_fst
      | some i => exact (contDiff_apply ℝ ℝ i).comp contDiff_snd

/-- **Realized CK polynomials are `C^∞`.** -/
theorem ckRealize_ckSmooth (f : CKPolynomial n) : CKSmooth (ckRealize n f) := by
  refine contDiff_pi' fun S => ?_
  have h : (fun p => ckCoordinates (ckRealize n f) p S) =
      fun p => MvPolynomial.eval (ckEvalPoint p) (ckCoord S f) := by
    funext p
    exact euclideanCliffordCoordinateEquiv_ckRealize f p S
  rw [h]
  exact contDiff_eval_ckEvalPoint _

/-- The realization carries the left Clifford action to left multiplication. -/
theorem ckRealize_clifford_smul (a : EuclideanCliffordAlgebra n) (f : CKPolynomial n)
    (p : ℝ × EuclideanPoint n) :
    ckRealize n (a • f) p = a * ckRealize n f p := by
  induction f using TensorProduct.inductionOn with
  | tmul c q =>
      rw [TensorProduct.smul_tmul', show (a • c) ⊗ₜ[ℝ] q = CKPolynomial.tmul (a • c) q from rfl,
        show c ⊗ₜ[ℝ] q = CKPolynomial.tmul c q from rfl, ckRealize_tmul, ckRealize_tmul,
        smul_eq_mul, mul_smul_comm]
  | add f g hf hg => simp only [smul_add, map_add, Pi.add_apply, hf, hg, mul_add]

/-! ### The intertwining -/

/-- `x₀ ↦ (e_S`-coordinate of `ckRealize n f (x₀, x))` has the derivative given by `∂₀ f`. -/
theorem ckRealize_hasDerivAt_time (f : CKPolynomial n) (p : ℝ × EuclideanPoint n)
    (S : Finset (Fin n)) :
    HasDerivAt (fun t : ℝ => euclideanCliffordCoordinateEquiv n (ckRealize n f (t, p.2)) S)
      (euclideanCliffordCoordinateEquiv n (ckRealize n (ckTimeDerivative f) p) S) p.1 := by
  simp only [euclideanCliffordCoordinateEquiv_ckRealize, ckTimeDerivative,
    ckCoord_ckPartialDerivative, ckEvalPoint_update_none]
  exact mvPolynomial_hasDerivAt_update (ckCoord S f) none (ckEvalPoint p)

/-- `xᵢ ↦ (e_S`-coordinate of `ckRealize n f (x₀, x))` has the derivative given by `∂ᵢ f`. -/
theorem ckRealize_hasDerivAt_spatial (f : CKPolynomial n) (i : Fin n) (p : ℝ × EuclideanPoint n)
    (S : Finset (Fin n)) :
    HasDerivAt
      (fun t : ℝ =>
        euclideanCliffordCoordinateEquiv n (ckRealize n f (p.1, Function.update p.2 i t)) S)
      (euclideanCliffordCoordinateEquiv n (ckRealize n (ckSpatialPartialDerivative i f) p) S)
      (p.2 i) := by
  simp only [euclideanCliffordCoordinateEquiv_ckRealize, ckSpatialPartialDerivative,
    ckCoord_ckPartialDerivative, ckEvalPoint_update_some]
  exact mvPolynomial_hasDerivAt_update (ckCoord S f) (some i) (ckEvalPoint p)

/-- **`∂₀` of the realization is the realization of `∂₀`.** -/
theorem smoothCKTimeDerivative_ckRealize (f : CKPolynomial n) :
    smoothCKTimeDerivative (ckRealize n f) = ckRealize n (ckTimeDerivative f) := by
  funext p
  apply (euclideanCliffordCoordinateEquiv n).injective
  simp only [smoothCKTimeDerivative, LinearEquiv.apply_symm_apply]
  funext S
  exact (ckRealize_hasDerivAt_time f p S).deriv

/-- On each slice `x₀ = t`, `∂ᵢ` of the realization is the realization of `∂ᵢ`. -/
theorem smoothPartial_ckRealize_slice (i : Fin n) (f : CKPolynomial n) (t : ℝ) :
    smoothPartial i (fun x => ckRealize n f (t, x)) =
      fun x => ckRealize n (ckSpatialPartialDerivative i f) (t, x) := by
  funext x
  apply (euclideanCliffordCoordinateEquiv n).injective
  simp only [smoothPartial, LinearEquiv.apply_symm_apply]
  funext S
  exact (ckRealize_hasDerivAt_spatial f i (t, x) S).deriv

/-- **`D` of the realization is the realization of `D`.** -/
theorem smoothCKSpatialDirac_ckRealize (f : CKPolynomial n) :
    smoothCKSpatialDirac (ckRealize n f) = ckRealize n (ckSpatialDirac f) := by
  funext p
  simp only [smoothCKSpatialDirac, smoothDirac, smoothPartial_ckRealize_slice,
    ckSpatialDirac_eq_sum, map_sum, Finset.sum_apply, ckRealize_clifford_smul, smul_eq_mul]

/-- **The realization intertwines the CK operators**: `(∂₀ + D) f♯ = ((∂₀ + D) f)♯`. -/
theorem smoothCKDirac_ckRealize (f : CKPolynomial n) :
    smoothCKDirac (ckRealize n f) = ckRealize n (ckDirac f) := by
  funext p
  simp only [smoothCKDirac, ckDirac, map_add, Pi.add_apply, smoothCKTimeDerivative_ckRealize,
    smoothCKSpatialDirac_ckRealize]

/-- `(∂₀ − D) f♯ = ((∂₀ − D) f)♯`. -/
theorem smoothCKConjugateDirac_ckRealize (f : CKPolynomial n) :
    smoothCKConjugateDirac (ckRealize n f) = ckRealize n (ckConjugateDirac f) := by
  funext p
  simp only [smoothCKConjugateDirac, ckConjugateDirac, map_sub, Pi.sub_apply,
    smoothCKTimeDerivative_ckRealize, smoothCKSpatialDirac_ckRealize]

/-- **`Δ_{n+1}` of the realization is the realization of `Δ_{n+1}`.** -/
theorem smoothCKLaplacian_ckRealize (f : CKPolynomial n) :
    smoothCKLaplacian (ckRealize n f) = ckRealize n (ckLaplacian f) := by
  funext p
  have hs : CliffordSmooth (fun x => ckRealize n f (p.1, x)) :=
    (ckRealize_ckSmooth f).comp (contDiff_const.prodMk contDiff_id)
  rw [smoothCKLaplacian, smoothLaplacian_eq_sum hs, smoothCKTimeDerivative_ckRealize,
    smoothCKTimeDerivative_ckRealize, ckLaplacian_eq_time_add_spatial, map_add, map_sum]
  simp only [smoothPartial_ckRealize_slice, Pi.add_apply, Finset.sum_apply]

/-- `Δ_{n+1}ʲ f♯ = (Δ_{n+1}ʲ f)♯`. -/
theorem smoothCKLaplacian_iterate_ckRealize (j : ℕ) (f : CKPolynomial n) :
    smoothCKLaplacian^[j] (ckRealize n f) = ckRealize n (ckLaplacian^[j] f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply', ih, smoothCKLaplacian_ckRealize,
        Function.iterate_succ_apply']

/-! ### Faithfulness -/

/-- **The realization is injective**: a CK polynomial is determined by its function on
`ℝ × ℝⁿ`. -/
theorem ckRealize_injective (n : ℕ) : Function.Injective (ckRealize n) := by
  intro f g h
  rw [← sub_eq_zero]
  refine eq_zero_of_ckCoord_eq_zero fun S => ?_
  rw [map_sub, sub_eq_zero]
  refine MvPolynomial.funext fun y => ?_
  have hy : ckEvalPoint (y none, fun i => y (some i)) = y := by
    funext o
    cases o <;> rfl
  rw [← hy, ← euclideanCliffordCoordinateEquiv_ckRealize,
    ← euclideanCliffordCoordinateEquiv_ckRealize,
    h]

/-- **Smooth monogenicity of the realization is CK-monogenicity.** -/
theorem ckSmooth_and_smoothCKDirac_ckRealize_eq_zero_iff (f : CKPolynomial n) :
    CKSmooth (ckRealize n f) ∧ smoothCKDirac (ckRealize n f) = 0 ↔ ckDirac f = 0 := by
  rw [smoothCKDirac_ckRealize, ← map_zero (ckRealize n), (ckRealize_injective n).eq_iff]
  exact and_iff_right (ckRealize_ckSmooth f)

/-- The same, with local monogenicity on all of `ℝ^{n+1}` and the CK-monogenic submodule. -/
theorem smoothCKMonogenicOnNhd_univ_ckRealize_iff (f : CKPolynomial n) :
    SmoothCKMonogenicOnNhd (ckRealize n f) Set.univ ↔ f ∈ ckMonogenicSubmodule n := by
  rw [smoothCKMonogenicOnNhd_univ, ckSmooth_and_smoothCKDirac_ckRealize_eq_zero_iff,
    mem_ckMonogenicSubmodule]

/-! ### The paravector powers as axial functions -/

/-- The coefficients `(aₖ, bₖ)` of `(x₀ + x)ᵏ = aₖ(x₀, |x|²) + x bₖ(x₀, |x|²)`: `(a₀, b₀) = (1, 0)`
and, from `(x₀ + x)(a + x b) = (x₀ a − s b) + x (a + x₀ b)`,
`(aₖ₊₁, bₖ₊₁) = (x₀ aₖ − s bₖ, aₖ + x₀ bₖ)`. -/
def paravectorPowAxial : ℕ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)
  | 0 => (fun _ => 1, fun _ => 0)
  | k + 1 => (fun q => q.1 * (paravectorPowAxial k).1 q - q.2 * (paravectorPowAxial k).2 q,
      fun q => (paravectorPowAxial k).1 q + q.1 * (paravectorPowAxial k).2 q)

/-- The realization of the paravector `x₀ + x`. -/
theorem ckRealize_ckPosition (p : ℝ × EuclideanPoint n) :
    ckRealize n (ckPosition n) p =
      p.1 • (1 : EuclideanCliffordAlgebra n) +
        CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 := by
  rw [ckPosition_eq_time_add_spatial, map_add, Pi.add_apply, ckRealize_ckSpatialPosition,
    CKPolynomial.timeCoordinate, CKPolynomial.ofMvPolynomial, ckRealize_tmul, eval_X]
  rfl

/-- **`(x₀ + x)ᵏ` is the axial function with coefficients `paravectorPowAxial k`.** -/
theorem ckRealize_ckPosition_pow (k : ℕ) :
    ckRealize n (ckPosition n ^ k) =
      smoothAxial n (paravectorPowAxial k).1 (paravectorPowAxial k).2 := by
  induction k with
  | zero =>
      funext p
      simp [smoothAxial, paravectorPowAxial]
  | succ k ih =>
      funext p
      rw [pow_succ', map_mul, Pi.mul_apply, ih, ckRealize_ckPosition]
      simp only [smoothAxial, paravectorPowAxial, add_mul, mul_add, one_mul, mul_one,
        smul_mul_assoc, mul_smul_comm, ι_mul_ι_self]
      module

/-- **`(aₖ, bₖ)` are smooth and satisfy the axial Cauchy–Riemann equations** of
`axial_cauchyRiemann`: `∂₀aₖ = bₖ + 2s ∂_s bₖ`, `∂₀bₖ = −2 ∂_s aₖ` — they are the coefficients of
the holomorphic `zᵏ`. -/
theorem paravectorPowAxial_cauchyRiemann (k : ℕ) :
    ContDiff ℝ ∞ (paravectorPowAxial k).1 ∧ ContDiff ℝ ∞ (paravectorPowAxial k).2 ∧
      (∀ q, axialTimeDeriv (paravectorPowAxial k).1 q =
        (paravectorPowAxial k).2 q + 2 * q.2 * axialRadialDeriv (paravectorPowAxial k).2 q) ∧
      ∀ q, axialTimeDeriv (paravectorPowAxial k).2 q =
        -(2 * axialRadialDeriv (paravectorPowAxial k).1 q) := by
  induction k with
  | zero =>
      refine ⟨contDiff_const, contDiff_const, fun q => ?_, fun q => ?_⟩ <;>
        simp [paravectorPowAxial, axialTimeDeriv, axialRadialDeriv]
  | succ k ih =>
      obtain ⟨ha, hb, h₀, h₁⟩ := ih
      set a := (paravectorPowAxial k).1
      set b := (paravectorPowAxial k).2
      have hsucc : paravectorPowAxial (k + 1) =
          (fun q => q.1 * a q - q.2 * b q, fun q => a q + q.1 * b q) := rfl
      have ha' : Differentiable ℝ a := ha.differentiable (by simp)
      have hb' : Differentiable ℝ b := hb.differentiable (by simp)
      have hA : ContDiff ℝ ∞ (fun q : ℝ × ℝ => q.1 * a q - q.2 * b q) :=
        (contDiff_fst.mul ha).sub (contDiff_snd.mul hb)
      have hB : ContDiff ℝ ∞ (fun q : ℝ × ℝ => a q + q.1 * b q) := ha.add (contDiff_fst.mul hb)
      have hA' := hA.differentiable (by simp)
      have hB' := hB.differentiable (by simp)
      have hTA : ∀ t s : ℝ, axialTimeDeriv (fun q : ℝ × ℝ => q.1 * a q - q.2 * b q) (t, s) =
          a (t, s) + t * axialTimeDeriv a (t, s) - s * axialTimeDeriv b (t, s) := fun t s =>
        axialTimeDeriv_eq_of_hasDerivAt (hA' _) (by
          convert ((hasDerivAt_id' t).mul (hasDerivAt_axialTimeDeriv (ha' (t, s)))).sub
            ((hasDerivAt_axialTimeDeriv (hb' (t, s))).const_mul s) using 1
          ring)
      have hRA : ∀ t s : ℝ, axialRadialDeriv (fun q : ℝ × ℝ => q.1 * a q - q.2 * b q) (t, s) =
          t * axialRadialDeriv a (t, s) - b (t, s) - s * axialRadialDeriv b (t, s) := fun t s =>
        axialRadialDeriv_eq_of_hasDerivAt (hA' _) (by
          convert ((hasDerivAt_axialRadialDeriv (ha' (t, s))).const_mul t).sub
            ((hasDerivAt_id' s).mul (hasDerivAt_axialRadialDeriv (hb' (t, s)))) using 1
          ring)
      have hTB : ∀ t s : ℝ, axialTimeDeriv (fun q : ℝ × ℝ => a q + q.1 * b q) (t, s) =
          axialTimeDeriv a (t, s) + b (t, s) + t * axialTimeDeriv b (t, s) := fun t s =>
        axialTimeDeriv_eq_of_hasDerivAt (hB' _) (by
          convert (hasDerivAt_axialTimeDeriv (ha' (t, s))).add
            ((hasDerivAt_id' t).mul (hasDerivAt_axialTimeDeriv (hb' (t, s)))) using 1
          ring)
      have hRB : ∀ t s : ℝ, axialRadialDeriv (fun q : ℝ × ℝ => a q + q.1 * b q) (t, s) =
          axialRadialDeriv a (t, s) + t * axialRadialDeriv b (t, s) := fun t s =>
        axialRadialDeriv_eq_of_hasDerivAt (hB' _)
          ((hasDerivAt_axialRadialDeriv (ha' (t, s))).add
            ((hasDerivAt_axialRadialDeriv (hb' (t, s))).const_mul t))
      rw [hsucc]
      refine ⟨hA, hB, fun ⟨t, s⟩ => ?_, fun ⟨t, s⟩ => ?_⟩
      · rw [hTA, hRB]
        linear_combination t * h₀ (t, s) - s * h₁ (t, s)
      · rw [hTB, hRA]
        linear_combination h₀ (t, s) + t * h₁ (t, s)

/-- Lifted boundary data realize to the `x₀`-independent realization of the spatial polynomial. -/
theorem ckRealize_ckBoundaryLift (P : CliffordPolynomial n) (p : ℝ × EuclideanPoint n) :
    ckRealize n (ckBoundaryLift P) p = cliffordPolynomialRealize n P p.2 := by
  induction P using TensorProduct.inductionOn with
  | tmul c q =>
      rw [show c ⊗ₜ[ℝ] q = CliffordPolynomial.tmul c q from rfl, ckBoundaryLift_tmul,
        ckRealize_tmul, cliffordPolynomialRealize_tmul, eval_rename]
      rfl
  | add P Q hP hQ => simp only [map_add, Pi.add_apply, hP, hQ]

/-- The realization of `(x₀ + x)ʲ Pₖ` is Sommen's axial function times `Pₖ`. -/
theorem ckRealize_ckPosition_pow_mul_boundaryLift (j : ℕ) (P : CliffordPolynomial n) :
    ckRealize n (ckPosition n ^ j * ckBoundaryLift P) =
      smoothAxialMul n (paravectorPowAxial j).1 (paravectorPowAxial j).2
        (cliffordPolynomialRealize n P) := by
  funext p
  rw [map_mul, Pi.mul_apply, ckRealize_ckPosition_pow, ckRealize_ckBoundaryLift]
  rfl

/-! ### Fueter–Sce and Sommen from the smooth theorems -/

/-- **The Fueter–Sce theorem on polynomials, from the smooth one**, for odd `n = 2m + 1`:
`Δ_{n+1}^{(n−1)/2} (x₀ + x)ᵏ` is monogenic.  The statement of
`ckDirac_ckLaplacian_iterate_ckPosition_pow`, proved by realizing and applying
`smoothCKDirac_smoothCKLaplacian_iterate_smoothAxial`. -/
theorem ckDirac_ckLaplacian_iterate_ckPosition_pow_of_smooth (m k : ℕ) :
    ckDirac (ckLaplacian^[m] (ckPosition (2 * m + 1) ^ k)) = 0 := by
  obtain ⟨ha, hb, h₀, h₁⟩ := paravectorPowAxial_cauchyRiemann k
  apply ckRealize_injective
  rw [map_zero, ← smoothCKDirac_ckRealize, ← smoothCKLaplacian_iterate_ckRealize,
    ckRealize_ckPosition_pow]
  exact smoothCKDirac_smoothCKLaplacian_iterate_smoothAxial m ha hb h₀ h₁

/-- **The realization of the Fueter–Sce polynomial**, from the smooth closed form:
`(Δ_{n+1}ᵐ (x₀ + x)ᵏ)♯ = 4ᵐ m! (∂_sᵐ aₖ(x₀, |x|²) + x ∂_sᵐ bₖ(x₀, |x|²))` for `n = 2m + 1`. -/
theorem ckRealize_ckLaplacian_iterate_ckPosition_pow (m k : ℕ) :
    ckRealize (2 * m + 1) (ckLaplacian^[m] (ckPosition (2 * m + 1) ^ k)) =
      smoothAxial (2 * m + 1)
        (fun q => 4 ^ m * m.factorial * axialRadialDeriv^[m] (paravectorPowAxial k).1 q)
        (fun q => 4 ^ m * m.factorial * axialRadialDeriv^[m] (paravectorPowAxial k).2 q) := by
  obtain ⟨ha, hb, h₀, h₁⟩ := paravectorPowAxial_cauchyRiemann k
  rw [← smoothCKLaplacian_iterate_ckRealize, ckRealize_ckPosition_pow]
  exact smoothCKLaplacian_iterate_smoothAxial_odd m ha hb h₀ h₁

/-- **Sommen's theorem on polynomials, from the smooth one**, for odd `n = 2m + 1` and `Pₖ`
homogeneous monogenic of degree `k`: `Δ_{n+1}^{k+(n−1)/2} [(x₀ + x)ʲ Pₖ]` is monogenic.  The
statement of `ckDirac_ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift`, proved by realizing
and applying `smoothCKDirac_smoothCKLaplacian_iterate_smoothAxialMul_polynomial`. -/
theorem ckDirac_ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_of_smooth (m : ℕ) {k : ℕ}
    {P : CliffordPolynomial (2 * m + 1)} (hP : P ∈ homogeneousCliffordSubmodule (2 * m + 1) k)
    (hmono : PolynomialMonogenic P) (j : ℕ) :
    ckDirac (ckLaplacian^[k + m] (ckPosition (2 * m + 1) ^ j * ckBoundaryLift P)) = 0 := by
  obtain ⟨ha, hb, h₀, h₁⟩ := paravectorPowAxial_cauchyRiemann j
  apply ckRealize_injective
  rw [map_zero, ← smoothCKDirac_ckRealize, ← smoothCKLaplacian_iterate_ckRealize,
    ckRealize_ckPosition_pow_mul_boundaryLift]
  exact smoothCKDirac_smoothCKLaplacian_iterate_smoothAxialMul_polynomial m ha hb h₀ h₁ hP hmono

/-- **The realization of Sommen's polynomial**, from the smooth closed form:
`(Δ_{n+1}^{k+m} [(x₀ + x)ʲ Pₖ])♯ = 4^{k+m} (k+m)! (∂_s^{k+m} aⱼ + x ∂_s^{k+m} bⱼ) Pₖ` for
`n = 2m + 1`. -/
theorem ckRealize_ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift (m : ℕ) {k : ℕ}
    {P : CliffordPolynomial (2 * m + 1)} (hP : P ∈ homogeneousCliffordSubmodule (2 * m + 1) k)
    (hmono : PolynomialMonogenic P) (j : ℕ) :
    ckRealize (2 * m + 1) (ckLaplacian^[k + m] (ckPosition (2 * m + 1) ^ j * ckBoundaryLift P)) =
      smoothAxialMul (2 * m + 1)
        (fun q =>
          4 ^ (k + m) * (k + m).factorial * axialRadialDeriv^[k + m] (paravectorPowAxial j).1 q)
        (fun q =>
          4 ^ (k + m) * (k + m).factorial * axialRadialDeriv^[k + m] (paravectorPowAxial j).2 q)
        (cliffordPolynomialRealize (2 * m + 1) P) := by
  obtain ⟨ha, hb, h₀, h₁⟩ := paravectorPowAxial_cauchyRiemann j
  rw [← smoothCKLaplacian_iterate_ckRealize, ckRealize_ckPosition_pow_mul_boundaryLift]
  exact smoothCKLaplacian_iterate_smoothAxialMul_odd m k ha hb h₀ h₁
    (polynomialMonogenic_realize_smoothMonogenic hmono)
    (smoothEuler_cliffordPolynomialRealize_of_mem_homogeneous hP)

end CliffordAnalysis

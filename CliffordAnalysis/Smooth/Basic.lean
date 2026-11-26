/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Euclidean.Basis
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Smooth Euclidean Clifford-valued functions

The Clifford algebra used by this project is deliberately algebraic and carries no
chosen analytic norm.  For smooth analysis we therefore transport through the finite
real basis `euclideanCliffordBasis` to the finite Pi-space
`Finset (Fin n) → ℝ`, which has its canonical normed-space structure.

Thus a Clifford-valued map is called smooth precisely when its coordinate map in this
basis is `C^∞`, and `C^k` precisely when that coordinate map is `C^k`.  No arbitrary norm is
introduced on the Clifford algebra itself.
-/

@[expose] public section

open scoped ContDiff

noncomputable section

namespace CliffordAnalysis

/-- Euclidean points in dimension `n`, written in coordinates. -/
abbrev EuclideanPoint (n : ℕ) := Fin n → ℝ

/-- Finite real coordinate space of the canonical Euclidean Clifford basis. -/
abbrev EuclideanCliffordCoordinates (n : ℕ) := Finset (Fin n) → ℝ

/-- The canonical real-linear coordinate equivalence for the Euclidean Clifford algebra. -/
def euclideanCliffordCoordinateEquiv (n : ℕ) :
    EuclideanCliffordAlgebra n ≃ₗ[ℝ] EuclideanCliffordCoordinates n :=
  (euclideanCliffordBasis n).repr ≪≫ₗ
    Finsupp.linearEquivFunOnFinite ℝ ℝ (Finset (Fin n))

/-- The coordinates of a basis element. -/
theorem euclideanCliffordCoordinateEquiv_basis_apply {n : ℕ} (S T : Finset (Fin n)) :
    euclideanCliffordCoordinateEquiv n (euclideanCliffordBasis n S) T =
      if S = T then 1 else 0 := by
  simp [euclideanCliffordCoordinateEquiv, Finsupp.single_apply]

/-- `a = ∑_A a_A e_A`. -/
theorem sum_coord_smul_euclideanCliffordMonomial {n : ℕ} (a : EuclideanCliffordAlgebra n) :
    ∑ A, euclideanCliffordCoordinateEquiv n a A • euclideanCliffordMonomial n A = a := by
  conv_rhs => rw [← (euclideanCliffordBasis n).sum_repr a]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [euclideanCliffordBasis_eq_monomial]
  rfl

/-- The vector `y ∈ ℝⁿ` as an element of the Clifford algebra, in coordinates, as a continuous
linear map. -/
def ckVectorCoordCLM (n : ℕ) : EuclideanPoint n →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap
    ((euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ
      CliffordAlgebra.ι (euclideanQuadraticForm n))

theorem ckVectorCoordCLM_apply {n : ℕ} (y : EuclideanPoint n) :
    ckVectorCoordCLM n y =
      euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) y) := rfl

/-- A Clifford-valued Euclidean function is smooth when its canonical finite coordinate
representation is smooth. -/
def CliffordSmooth {n : ℕ}
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) : Prop :=
  ContDiff ℝ ∞ (fun x => euclideanCliffordCoordinateEquiv n (f x))

/-- The vector variable `x ↦ x` is smooth. -/
theorem cliffordSmooth_ι {n : ℕ} :
    CliffordSmooth fun x : EuclideanPoint n => CliffordAlgebra.ι (euclideanQuadraticForm n) x :=
  (ckVectorCoordCLM n).contDiff

/-- A Clifford-valued Euclidean function is `C^k` when its canonical finite coordinate
representation is `C^k`.  This is `CliffordSmooth` at finite regularity: the classical
statements of Clairaut's theorem and of `D² = -Δ` are `C²` statements, and they are proved at
that regularity (`smoothPartial_comm_of_cliffordContDiff`, `smoothDirac_sq_of_cliffordContDiff`). -/
def CliffordContDiff {n : ℕ} (k : ℕ)
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) : Prop :=
  ContDiff ℝ k (fun x => euclideanCliffordCoordinateEquiv n (f x))

/-- The type of smooth Euclidean Clifford-valued functions, with smoothness understood
through the canonical finite Clifford basis. -/
def SmoothCliffordFunction (n : ℕ) :=
  {f : EuclideanPoint n → EuclideanCliffordAlgebra n // CliffordSmooth f}

/-- `∑ᵢ xᵢ²`, the squared Euclidean norm in coordinates.  `EuclideanPoint n` carries the sup norm,
so this is not `‖x‖ ^ 2`.  The one definition of `|x|²` on `EuclideanPoint n`: the smooth layer,
the axial calculus and the sphere all use it. -/
def euclideanNormSq {n : ℕ} (x : EuclideanPoint n) : ℝ :=
  ∑ i, x i ^ 2

/-- `|x|²` is smooth. -/
theorem contDiff_euclideanNormSq {n : ℕ} {k : WithTop ℕ∞} : ContDiff ℝ k (euclideanNormSq (n := n)) :=
  ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ => ℝ) i).pow 2

@[fun_prop]
theorem continuous_euclideanNormSq {n : ℕ} : Continuous (euclideanNormSq (n := n)) :=
  (contDiff_euclideanNormSq (k := 0)).continuous

theorem euclideanNormSq_nonneg {n : ℕ} (x : EuclideanPoint n) : 0 ≤ euclideanNormSq x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

/-- `|t y|² = t² |y|²`. -/
theorem euclideanNormSq_smul {n : ℕ} (t : ℝ) (y : EuclideanPoint n) :
    euclideanNormSq (t • y) = t ^ 2 * euclideanNormSq y := by
  simp only [euclideanNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

/-- `|−x|² = |x|²`. -/
theorem euclideanNormSq_neg {n : ℕ} (x : EuclideanPoint n) :
    euclideanNormSq (-x) = euclideanNormSq x := by
  simp [euclideanNormSq]

/-- `|u|² > 0` for `u ≠ 0`. -/
theorem euclideanNormSq_pos {n : ℕ} {u : EuclideanPoint n} (hu : u ≠ 0) : 0 < euclideanNormSq u := by
  refine lt_of_le_of_ne (euclideanNormSq_nonneg u) fun h => hu ?_
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (u j)).mp h.symm i
    (Finset.mem_univ i)
  simpa using this

/-- `|x/|x|²|² = 1/|x|²`. -/
theorem euclideanNormSq_normSq_inv_smul {n : ℕ} (x : EuclideanPoint n) :
    euclideanNormSq ((euclideanNormSq x)⁻¹ • x) = (euclideanNormSq x)⁻¹ := by
  rcases eq_or_ne (euclideanNormSq x) 0 with h0 | h0
  · rw [h0, inv_zero, zero_smul]; simp [euclideanNormSq]
  rw [euclideanNormSq_smul, inv_pow, sq, mul_inv, mul_assoc, inv_mul_cancel₀ h0, mul_one]

/-! ## The Euclidean norm -/

/-- The Euclidean norm `|x| = √(∑ᵢ xᵢ²)` of a coordinate point.  Not `‖x‖`, which on
`EuclideanPoint n = Fin n → ℝ` is the sup norm. -/
def euclideanNorm {n : ℕ} (x : EuclideanPoint n) : ℝ :=
  Real.sqrt (euclideanNormSq x)

/-- `|x|² = ∑ᵢ xᵢ²`. -/
theorem sq_euclideanNorm {n : ℕ} (x : EuclideanPoint n) : euclideanNorm x ^ 2 = euclideanNormSq x :=
  Real.sq_sqrt (euclideanNormSq_nonneg x)

theorem euclideanNorm_nonneg {n : ℕ} (x : EuclideanPoint n) : 0 ≤ euclideanNorm x :=
  Real.sqrt_nonneg _

/-- `(|z|²)^{−k/2} = |z|^{−k}`. -/
theorem euclideanNormSq_rpow_neg_natCast_div_two {n : ℕ} (z : EuclideanPoint n) (k : ℕ) :
    euclideanNormSq z ^ (-(k : ℝ) / 2) = (euclideanNorm z ^ k)⁻¹ := by
  rw [euclideanNorm, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul
    (euclideanNormSq_nonneg z), neg_div, Real.rpow_neg (euclideanNormSq_nonneg z)]
  ring_nf

/-- `|t y| = |t| |y|`. -/
theorem euclideanNorm_smul {n : ℕ} (t : ℝ) (y : EuclideanPoint n) :
    euclideanNorm (t • y) = |t| * euclideanNorm y := by
  rw [euclideanNorm, euclideanNormSq_smul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs,
    euclideanNorm]

/-- `|−x| = |x|`. -/
theorem euclideanNorm_neg {n : ℕ} (x : EuclideanPoint n) : euclideanNorm (-x) = euclideanNorm x := by
  rw [euclideanNorm, euclideanNormSq_neg, euclideanNorm]

/-- A coordinate is bounded by the norm: `|xᵢ| ≤ |x|`. -/
theorem abs_apply_le_euclideanNorm {n : ℕ} (x : EuclideanPoint n) (i : Fin n) :
    |x i| ≤ euclideanNorm x :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j))
    (Finset.mem_univ i))

/-- The sup norm of `ℝⁿ` is at most the Euclidean one. -/
theorem norm_le_euclideanNorm {n : ℕ} (x : EuclideanPoint n) : ‖x‖ ≤ euclideanNorm x :=
  (pi_norm_le_iff_of_nonneg (euclideanNorm_nonneg x)).2 fun i => by
    rw [Real.norm_eq_abs]
    exact abs_apply_le_euclideanNorm x i

/-- `x ≠ 0` has positive Euclidean norm. -/
theorem euclideanNorm_pos_of_ne_zero {n : ℕ} {x : EuclideanPoint n} (hx : x ≠ 0) :
    0 < euclideanNorm x :=
  Real.sqrt_pos.2 (euclideanNormSq_pos hx)

theorem euclideanNorm_ne_zero {n : ℕ} {x : EuclideanPoint n} (hx : x ≠ 0) : euclideanNorm x ≠ 0 :=
  (euclideanNorm_pos_of_ne_zero hx).ne'

/-- `|x|` is continuous. -/
@[fun_prop]
theorem continuous_euclideanNorm {n : ℕ} : Continuous (euclideanNorm (n := n)) :=
  continuous_euclideanNormSq.sqrt

/-- `|x|` is smooth off the origin. -/
theorem contDiffAt_euclideanNorm {n : ℕ} {x : EuclideanPoint n} (hx : x ≠ 0) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k euclideanNorm x :=
  contDiff_euclideanNormSq.contDiffAt.sqrt (euclideanNormSq_pos hx).ne'

/-- `|x|` is smooth on the complement of the origin. -/
theorem contDiffOn_euclideanNorm {n : ℕ} {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (euclideanNorm (n := n)) {x | x ≠ 0} :=
  fun _ hx => (contDiffAt_euclideanNorm hx).contDiffWithinAt

/-- The Euclidean quadratic form of `Cl_{0,n}` is `−|x|²`. -/
theorem euclideanQuadraticForm_apply {n : ℕ} (x : EuclideanPoint n) :
    euclideanQuadraticForm n x = -euclideanNormSq x :=
  euclideanQuadraticForm_eq_neg_sum x

/-- **`x² = −|x|²`** in `Cl_{0,n}`. -/
theorem ι_mul_ι_self {n : ℕ} (x : EuclideanPoint n) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) x * CliffordAlgebra.ι (euclideanQuadraticForm n) x =
      (-euclideanNormSq x) • (1 : EuclideanCliffordAlgebra n) := by
  rw [CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_apply, Algebra.algebraMap_eq_smul_one]

/-- **`x^{2i} = (−|x|²)ⁱ`** in `Cl_{0,n}`. -/
theorem ι_pow_two_mul_eq_algebraMap {n : ℕ} (x : EuclideanPoint n) (i : ℕ) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) x ^ (2 * i) =
      algebraMap ℝ (EuclideanCliffordAlgebra n) ((-euclideanNormSq x) ^ i) := by
  rw [pow_mul, sq, ι_mul_ι_self, ← Algebra.algebraMap_eq_smul_one, ← map_pow]

/-- `|x|²` along the `i`th coordinate line has derivative `2 xᵢ`. -/
theorem hasDerivAt_euclideanNormSq_update {n : ℕ} (x : EuclideanPoint n) (i : Fin n) :
    HasDerivAt (fun t : ℝ => euclideanNormSq (Function.update x i t)) (2 * x i) (x i) := by
  classical
  have hfun : (fun t : ℝ => euclideanNormSq (Function.update x i t)) =
      fun t => t ^ 2 + ∑ j ∈ Finset.univ \ {i}, x j ^ 2 := by
    funext t
    rw [euclideanNormSq]
    have hupd : (fun j => Function.update x i t j ^ 2) =
        Function.update (fun j => x j ^ 2) i (t ^ 2) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [show (∑ j, Function.update x i t j ^ 2) = ∑ j, Function.update (fun j => x j ^ 2) i
      (t ^ 2) j from congrArg (fun g => ∑ j, g j) hupd,
      Finset.sum_update_of_mem (Finset.mem_univ i)]
  rw [hfun]
  exact (HasDerivAt.add_const (∑ j ∈ Finset.univ \ {i}, x j ^ 2) (hasDerivAt_pow 2 (x i))).congr_deriv
    (by norm_num)

/-- The Gaussian `γ(x) = e^{−|x|²/2}`; with `x² = −|x|²` this is the source's `e^{x²/2}`.
Defined here, with `|x|²`, so that integration on `ℝⁿ` does not depend on the Clifford–Hermite
layer that introduced it (`Smooth/Rodrigues.lean`). -/
def gaussian {n : ℕ} (x : EuclideanPoint n) : ℝ :=
  Real.exp (-euclideanNormSq x / 2)

/-- The Gaussian is positive. -/
theorem gaussian_pos {n : ℕ} (x : EuclideanPoint n) : 0 < gaussian x := Real.exp_pos _

open Filter Topology Set in
theorem nhdsWithin_fst_pos_neBot {n : ℕ} (x : EuclideanPoint n) :
    (𝓝[{p : ℝ × EuclideanPoint n | 0 < p.1}] (0, x)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  have : {p : ℝ × EuclideanPoint n | 0 < p.1} = Ioi 0 ×ˢ univ := by ext; simp
  rw [this, closure_prod_eq, closure_Ioi, closure_univ]
  exact ⟨Set.mem_Ici.2 le_rfl, mem_univ _⟩

open Filter Topology Set in
theorem nhdsWithin_fst_neg_neBot {n : ℕ} (x : EuclideanPoint n) :
    (𝓝[{p : ℝ × EuclideanPoint n | p.1 < 0}] (0, x)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  have : {p : ℝ × EuclideanPoint n | p.1 < 0} = Iio 0 ×ˢ univ := by ext; simp
  rw [this, closure_prod_eq, closure_Iio, closure_univ]
  exact ⟨Set.mem_Iic.2 le_rfl, mem_univ _⟩

end CliffordAnalysis

namespace Mathlib.Meta.Positivity

open Lean Qq CliffordAnalysis

/-- Extension for the `positivity` tactic: the Euclidean norm `|x|` is nonnegative. -/
@[positivity euclideanNorm _]
meta def evalEuclideanNorm : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@euclideanNorm $n $x) =>
    assertInstancesCommute
    pure (.nonnegative q(euclideanNorm_nonneg $x))
  | _, _, _ => throwError "not euclideanNorm"

end Mathlib.Meta.Positivity

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CKBiregularBounded
public import CliffordAnalysis.Polyaxial.SeparatelyMonogenicTaylor
public import CliffordAnalysis.Harmonic.Polyaxial.BlockFueterExpansion

/-!
# Taylor series of locally bounded biregular functions

[BP86, §4]: a biregular function `f : ℝ^{n+1} × ℝ^{n+1} → Cl_{0,n}` bounded on the compact subsets
of a bi-ball `B(0, R₁) × B(0, R₂)` has the normally convergent Taylor series
`f = ∑_{r,s} P_{r,s} f`, the terms biregular in `ℝ^{n+1} × ℝ^{n+1}` and homogeneous of degree
`(r, s)`, and the expansion is unique (`exists_biTaylor_biBall`); grouped by total degree,
`f = ∑_t T_t f` (`exists_biTaylor_total_biBall`); in a ball `|x|² + |y|² < R²` both expansions
converge normally (`exists_biTaylor_ball_total`).

The argument reads biregularity as separate monogenicity for two actions of `Cl_{0,n+1}` and takes
the series from the two-block Taylor theorem (`hasSum_sepTaylorTerm_euclideanBall`). On
`W = Cl_{0,n} × Cl_{0,n}` (in coordinates, `BiCoord n`) let `T(a, b) = (−b̂, â)`, `â` the main
involution, and for a paravector `p(v) = v₀ + ∑ vᵢ₊₁ eᵢ` let `L_p`, `R_p` multiply both components on
the left, on the right. Since `T L_c = L_ĉ T`, `T² = −1` and `p̂ p = p p̂ = |v|²`, the maps
`eⱼ ↦ T L_{p(eⱼ)}` and `eⱼ ↦ T R_{p(eⱼ)}` square to `−|v|²` and extend to algebra maps
`biLeftAction`, `biRightAction` of `Cl_{0,n+1}` (`p(e₀) = 1`, `p(eᵢ₊₁) = eᵢ`). The block Dirac
operators through them are `T` applied to the CK operators on each component
(`actDirac_biLeftAction`, `actDirac_biRightAction`), and `T` is injective: `f` is biregular iff
`(f, 0)` is separately monogenic (`isSeparatelyMonogenicPairOn_biSep`,
`isCKBiregular_univ_of_isSeparatelyMonogenicPairOn`). The local bound gives the continuity the
Taylor theorem asks (`continuousOn_of_isCKBiregular_of_locallyBounded`); the terms do not depend on
the bi-ball (`sepTaylorTerm_biSep_eq`), so on an open set covered by bi-balls the series converges
normally on compact subsets, by Heine–Borel (`exists_summable_biTerm_le`), as in the proof of
[BP86, Proposition 4.2]. Uniqueness is the coefficient argument of
`eq_zero_of_hasSum_bihomogeneous`, for positive scalings
(`eq_zero_of_hasSum_bihomogeneous_pos`).

The blocks have dimension `n + 1 ≥ 2`: `1 ≤ n`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## `Cl_{0,n+1}` acting on pairs of coordinates of `Cl_{0,n}` -/

/-- The space `W = Cl_{0,n} × Cl_{0,n}`, in coordinates. -/
abbrev BiCoord (n : ℕ) := EuclideanCliffordCoordinates n × EuclideanCliffordCoordinates n

/-- `a ↦ (x ↦ a x)` in coordinates. -/
def leftCoordLin (n : ℕ) : EuclideanCliffordAlgebra n →ₗ[ℝ] Module.End ℝ (EuclideanCliffordCoordinates n) where
  toFun a := ((𝔈 n).toLinearMap ∘ₗ LinearMap.mulLeft ℝ a) ∘ₗ (𝔈 n).symm.toLinearMap
  map_add' a b := by ext v; simp [add_mul]
  map_smul' c a := by ext v; simp

/-- `a ↦ (x ↦ x a)` in coordinates. -/
def rightCoordLin (n : ℕ) : EuclideanCliffordAlgebra n →ₗ[ℝ] Module.End ℝ (EuclideanCliffordCoordinates n) where
  toFun a := ((𝔈 n).toLinearMap ∘ₗ LinearMap.mulRight ℝ a) ∘ₗ (𝔈 n).symm.toLinearMap
  map_add' a b := by ext v; simp [mul_add]
  map_smul' c a := by ext v; simp

/-- The main involution in coordinates. -/
def involuteCoord (n : ℕ) : Module.End ℝ (EuclideanCliffordCoordinates n) :=
  ((𝔈 n).toLinearMap ∘ₗ (CliffordAlgebra.involute (Q := euclideanQuadraticForm n)).toLinearMap) ∘ₗ
    (𝔈 n).symm.toLinearMap

theorem leftCoordLin_apply (a b : EuclideanCliffordAlgebra n) :
    leftCoordLin n a (𝔈 n b) = 𝔈 n (a * b) := by
  simp [leftCoordLin]

theorem rightCoordLin_apply (a b : EuclideanCliffordAlgebra n) :
    rightCoordLin n a (𝔈 n b) = 𝔈 n (b * a) := by
  simp [rightCoordLin]

theorem involuteCoord_apply (b : EuclideanCliffordAlgebra n) :
    involuteCoord n (𝔈 n b) = 𝔈 n (CliffordAlgebra.involute b) := by
  simp [involuteCoord]

/-- `T(a, b) = (−b̂, â)`. -/
def biTwist (n : ℕ) : Module.End ℝ (BiCoord n) :=
  LinearMap.prod (-(involuteCoord n ∘ₗ LinearMap.snd ℝ _ _)) (involuteCoord n ∘ₗ LinearMap.fst ℝ _ _)

/-- `L_a` on both components. -/
def biLeft (n : ℕ) : EuclideanCliffordAlgebra n →ₗ[ℝ] Module.End ℝ (BiCoord n) where
  toFun a := LinearMap.prodMap (leftCoordLin n a) (leftCoordLin n a)
  map_add' a b := by ext v <;> simp
  map_smul' c a := by ext v <;> simp

/-- `R_a` on both components. -/
def biRight (n : ℕ) : EuclideanCliffordAlgebra n →ₗ[ℝ] Module.End ℝ (BiCoord n) where
  toFun a := LinearMap.prodMap (rightCoordLin n a) (rightCoordLin n a)
  map_add' a b := by ext v <;> simp
  map_smul' c a := by ext v <;> simp

theorem biTwist_apply (a b : EuclideanCliffordAlgebra n) :
    biTwist n (𝔈 n a, 𝔈 n b) =
      (𝔈 n (-CliffordAlgebra.involute b), 𝔈 n (CliffordAlgebra.involute a)) := by
  simp [biTwist, involuteCoord_apply]

theorem biLeft_apply (c a b : EuclideanCliffordAlgebra n) :
    biLeft n c (𝔈 n a, 𝔈 n b) = (𝔈 n (c * a), 𝔈 n (c * b)) := by
  simp [biLeft, leftCoordLin_apply]

theorem biRight_apply (c a b : EuclideanCliffordAlgebra n) :
    biRight n c (𝔈 n a, 𝔈 n b) = (𝔈 n (a * c), 𝔈 n (b * c)) := by
  simp [biRight, rightCoordLin_apply]

/-- Every pair of coordinates is `(𝔈 a, 𝔈 b)`. -/
theorem biCoord_eq (w : BiCoord n) : w = (𝔈 n ((𝔈 n).symm w.1), 𝔈 n ((𝔈 n).symm w.2)) := by
  simp

theorem biTwist_mul_biTwist : biTwist n * biTwist n = -1 := by
  refine LinearMap.ext fun w => ?_
  rw [biCoord_eq w]
  simp only [Module.End.mul_apply, biTwist_apply, LinearMap.neg_apply, Module.End.one_apply]
  ext <;> simp [CliffordAlgebra.involute_involute]

theorem biTwist_mul_biLeft (c : EuclideanCliffordAlgebra n) :
    biTwist n * biLeft n c = biLeft n (CliffordAlgebra.involute c) * biTwist n := by
  refine LinearMap.ext fun w => ?_
  rw [biCoord_eq w]
  simp only [Module.End.mul_apply, biTwist_apply, biLeft_apply]
  simp [map_mul]

theorem biTwist_mul_biRight (c : EuclideanCliffordAlgebra n) :
    biTwist n * biRight n c = biRight n (CliffordAlgebra.involute c) * biTwist n := by
  refine LinearMap.ext fun w => ?_
  rw [biCoord_eq w]
  simp only [Module.End.mul_apply, biTwist_apply, biRight_apply]
  simp [map_mul]

theorem biLeft_mul (a b : EuclideanCliffordAlgebra n) :
    biLeft n a * biLeft n b = biLeft n (a * b) := by
  refine LinearMap.ext fun w => ?_
  rw [biCoord_eq w]
  simp only [Module.End.mul_apply, biLeft_apply, mul_assoc]

theorem biRight_mul (a b : EuclideanCliffordAlgebra n) :
    biRight n a * biRight n b = biRight n (b * a) := by
  refine LinearMap.ext fun w => ?_
  rw [biCoord_eq w]
  simp only [Module.End.mul_apply, biRight_apply, mul_assoc]

theorem biLeft_algebraMap (r : ℝ) : biLeft n (algebraMap ℝ _ r) = r • 1 := by
  refine LinearMap.ext fun w => ?_
  rw [biCoord_eq w]
  simp only [biLeft_apply, Algebra.algebraMap_eq_smul_one, one_mul, map_smul,
    LinearMap.smul_apply, Module.End.one_apply, Prod.smul_mk]

theorem biRight_algebraMap (r : ℝ) : biRight n (algebraMap ℝ _ r) = r • 1 := by
  refine LinearMap.ext fun w => ?_
  rw [biCoord_eq w]
  simp only [biRight_apply, Algebra.algebraMap_eq_smul_one, mul_one, map_smul,
    LinearMap.smul_apply, Module.End.one_apply, Prod.smul_mk]

theorem involute_ckParavectorPoint (v : EuclideanPoint (n + 1)) :
    CliffordAlgebra.involute (ckParavectorPoint v) = ckParavectorConjLinear n v := by
  rw [ckParavectorPoint, ckParavectorConjLinear_apply, map_add, CliffordAlgebra.involute_ι,
    AlgHom.commutes, sub_eq_add_neg]

/-- `v ↦ v₀ + ∑ vᵢ₊₁ eᵢ` as a linear map. -/
def biParavectorLin (n : ℕ) : EuclideanPoint (n + 1) →ₗ[ℝ] EuclideanCliffordAlgebra n :=
  (Algebra.linearMap ℝ (EuclideanCliffordAlgebra n)).comp (LinearMap.proj 0) +
    (CliffordAlgebra.ι (euclideanQuadraticForm n)).comp (LinearMap.funLeft ℝ ℝ Fin.succ)

theorem biParavectorLin_apply (v : EuclideanPoint (n + 1)) :
    biParavectorLin n v = ckParavectorPoint v :=
  rfl

/-- The left generators `v ↦ T L_{v₀ + ∑ vᵢ₊₁ eᵢ}`. -/
def biLeftGen (n : ℕ) : EuclideanPoint (n + 1) →ₗ[ℝ] Module.End ℝ (BiCoord n) :=
  LinearMap.mulLeft ℝ (biTwist n) ∘ₗ biLeft n ∘ₗ biParavectorLin n

/-- The right generators `v ↦ T R_{v₀ + ∑ vᵢ₊₁ eᵢ}`. -/
def biRightGen (n : ℕ) : EuclideanPoint (n + 1) →ₗ[ℝ] Module.End ℝ (BiCoord n) :=
  LinearMap.mulLeft ℝ (biTwist n) ∘ₗ biRight n ∘ₗ biParavectorLin n

theorem euclideanQuadraticForm_eq_neg_euclideanNormSq (v : EuclideanPoint (n + 1)) :
    euclideanQuadraticForm (n + 1) v = -euclideanNormSq v := by
  rw [euclideanQuadraticForm_eq_neg_sum, euclideanNormSq]

private theorem biPoint_mul_conj (x : EuclideanPoint (n + 1)) :
    ckParavectorPoint x * ckParavectorConjLinear n x = algebraMap ℝ _ (euclideanNormSq x) := by
  have h := ckParavector_mul_conj ((x 0, Fin.tail x) : ℝ × EuclideanPoint n)
  rw [ckSqNorm_eq_euclideanNormSq, ckVectorPoint_apply, Fin.cons_self_tail] at h
  rw [ckParavectorConjLinear_apply]
  exact h

private theorem biConj_mul_point (x : EuclideanPoint (n + 1)) :
    ckParavectorConjLinear n x * ckParavectorPoint x = algebraMap ℝ _ (euclideanNormSq x) := by
  have h := ckParavectorConj_mul ((x 0, Fin.tail x) : ℝ × EuclideanPoint n)
  rw [ckSqNorm_eq_euclideanNormSq, ckVectorPoint_apply, Fin.cons_self_tail] at h
  rw [ckParavectorConjLinear_apply]
  exact h

theorem biLeftGen_mul_self (v : EuclideanPoint (n + 1)) :
    biLeftGen n v * biLeftGen n v = algebraMap ℝ _ (euclideanQuadraticForm (n + 1) v) := by
  simp only [biLeftGen, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
    biParavectorLin_apply]
  rw [mul_assoc, ← mul_assoc (biLeft n _), ← mul_assoc, ← mul_assoc, biTwist_mul_biLeft,
    mul_assoc, mul_assoc, ← mul_assoc (biTwist n), biTwist_mul_biTwist, involute_ckParavectorPoint]
  rw [show biLeft n (ckParavectorConjLinear n v) * (-1 * biLeft n (ckParavectorPoint v)) =
      -(biLeft n (ckParavectorConjLinear n v) * biLeft n (ckParavectorPoint v)) by exact LinearMap.ext fun w => by simp,
    biLeft_mul, biConj_mul_point, biLeft_algebraMap,
    euclideanQuadraticForm_eq_neg_euclideanNormSq, Algebra.algebraMap_eq_smul_one, neg_smul]

theorem biRightGen_mul_self (v : EuclideanPoint (n + 1)) :
    biRightGen n v * biRightGen n v = algebraMap ℝ _ (euclideanQuadraticForm (n + 1) v) := by
  simp only [biRightGen, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
    biParavectorLin_apply]
  rw [mul_assoc, ← mul_assoc (biRight n _), ← mul_assoc, ← mul_assoc, biTwist_mul_biRight,
    mul_assoc, mul_assoc, ← mul_assoc (biTwist n), biTwist_mul_biTwist, involute_ckParavectorPoint]
  rw [show biRight n (ckParavectorConjLinear n v) * (-1 * biRight n (ckParavectorPoint v)) =
      -(biRight n (ckParavectorConjLinear n v) * biRight n (ckParavectorPoint v)) by exact LinearMap.ext fun w => by simp,
    biRight_mul, biPoint_mul_conj, biRight_algebraMap,
    euclideanQuadraticForm_eq_neg_euclideanNormSq, Algebra.algebraMap_eq_smul_one, neg_smul]

/-- **`Cl_{0,n+1}` acting on the left variable**: `eⱼ ↦ T L_{p(eⱼ)}`, `p(e₀) = 1`, `p(eᵢ₊₁) = eᵢ`. -/
def biLeftAction (n : ℕ) : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ (BiCoord n) :=
  CliffordAlgebra.lift _ ⟨biLeftGen n, biLeftGen_mul_self⟩

/-- **`Cl_{0,n+1}` acting on the right variable**: `eⱼ ↦ T R_{p(eⱼ)}`. -/
def biRightAction (n : ℕ) : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ (BiCoord n) :=
  CliffordAlgebra.lift _ ⟨biRightGen n, biRightGen_mul_self⟩

theorem biLeftAction_ι (v : EuclideanPoint (n + 1)) :
    biLeftAction n (CliffordAlgebra.ι _ v) = biTwist n * biLeft n (ckParavectorPoint v) := by
  simp [biLeftAction, biLeftGen, biParavectorLin_apply]

theorem biRightAction_ι (v : EuclideanPoint (n + 1)) :
    biRightAction n (CliffordAlgebra.ι _ v) = biTwist n * biRight n (ckParavectorPoint v) := by
  simp [biRightAction, biRightGen, biParavectorLin_apply]

theorem biTwist_injective : Function.Injective (biTwist n) := by
  intro v w h
  have h' := congrArg (biTwist n) h
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, biTwist_mul_biTwist] at h'
  simpa using h'

/-- The coordinates of the pair of partial derivatives. -/
theorem coordPartial_biPair {g h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint (n + 1)} (hg : DifferentiableAt ℝ (fun y => 𝔈 n (g y)) x)
    (hh : DifferentiableAt ℝ (fun y => 𝔈 n (h y)) x) (j : Fin (n + 1)) :
    coordPartial j (fun y => (𝔈 n (g y), 𝔈 n (h y))) x =
      (𝔈 n (ckPartial j g x), 𝔈 n (ckPartial j h x)) := by
  rw [coordPartial_eq_fderiv (hg.prodMk hh), hg.fderiv_prodMk hh, coords_ckPartial,
    coords_ckPartial]
  rfl

/-- **The left Dirac operator through `biLeftAction`**: `∂_x (𝔈 g, 𝔈 h) = T(𝔈 D g, 𝔈 D h)`. -/
theorem actDirac_biLeftAction {g h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint (n + 1)} (hg : DifferentiableAt ℝ (fun y => 𝔈 n (g y)) x)
    (hh : DifferentiableAt ℝ (fun y => 𝔈 n (h y)) x) :
    actDirac (biLeftAction n) (fun y => (𝔈 n (g y), 𝔈 n (h y))) x =
      biTwist n (𝔈 n (ckPointDirac g x), 𝔈 n (ckPointDirac h x)) := by
  simp only [actDirac, coordPartial_biPair hg hh, biLeftAction_ι, Module.End.mul_apply,
    biLeft_apply, ← map_sum]
  congr 1
  simp only [Fin.sum_univ_succ, ckParavectorPoint_standardBasisVector_zero,
    ckParavectorPoint_standardBasisVector_succ, one_mul, ckPointDirac]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum, map_sum]

/-- **The right Dirac operator through `biRightAction`**: `∂_y (𝔈 g, 𝔈 h) = T(𝔈 g D, 𝔈 h D)`. -/
theorem actDirac_biRightAction {g h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint (n + 1)} (hg : DifferentiableAt ℝ (fun y => 𝔈 n (g y)) x)
    (hh : DifferentiableAt ℝ (fun y => 𝔈 n (h y)) x) :
    actDirac (biRightAction n) (fun y => (𝔈 n (g y), 𝔈 n (h y))) x =
      biTwist n (𝔈 n (ckPointRightDirac g x), 𝔈 n (ckPointRightDirac h x)) := by
  simp only [actDirac, coordPartial_biPair hg hh, biRightAction_ι, Module.End.mul_apply,
    biRight_apply, ← map_sum]
  congr 1
  simp only [Fin.sum_univ_succ, ckParavectorPoint_standardBasisVector_zero,
    ckParavectorPoint_standardBasisVector_succ, mul_one, ckPointRightDirac]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum, map_sum]

/-! ## Biregular functions as separately monogenic pairs -/

theorem ckPointDirac_const_zero (x : EuclideanPoint (n + 1)) :
    ckPointDirac (fun _ => (0 : EuclideanCliffordAlgebra n)) x = 0 := by
  simp [ckPointDirac, ckPartial]

theorem ckPointRightDirac_const_zero (x : EuclideanPoint (n + 1)) :
    ckPointRightDirac (fun _ => (0 : EuclideanCliffordAlgebra n)) x = 0 := by
  simp [ckPointRightDirac, ckPartial]

/-- `f ↦ (𝔈 f, 𝔈 0)`, valued in `W = Cl_{0,n} × Cl_{0,n}` in coordinates. -/
def biSep (f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) : BiCoord n :=
  (𝔈 n (f z), 𝔈 n 0)

/-- **A biregular function is separately monogenic** for `biLeftAction`, `biRightAction`. -/
theorem isSeparatelyMonogenicPairOn_biSep
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) :
    IsSeparatelyMonogenicPairOn (biLeftAction n) (biRightAction n) (biSep f) Ω := by
  refine ⟨fun y => (hf.1 y).prodMk contDiffOn_const,
    fun x => (hf.2.1 x).prodMk contDiffOn_const, fun z hz => ?_, fun z hz => ?_⟩
  · have hd : DifferentiableAt ℝ (fun x => 𝔈 n (f (x, z.2))) z.1 :=
      ((hf.1 z.2).differentiableOn one_ne_zero).differentiableAt
        ((isOpen_slice_left hΩ z.2).mem_nhds (by simpa using hz))
    have h := actDirac_biLeftAction hd
      (differentiableAt_const (𝔈 n 0) : DifferentiableAt ℝ
        (fun _ : EuclideanPoint (n + 1) => 𝔈 n ((fun _ => (0 : EuclideanCliffordAlgebra n)) z.1))
        z.1)
    rw [hf.2.2.1 z hz, ckPointDirac_const_zero] at h
    rw [map_zero, Prod.mk_zero_zero, map_zero] at h
    simpa [biSep] using h
  · have hd : DifferentiableAt ℝ (fun y => 𝔈 n (f (z.1, y))) z.2 :=
      ((hf.2.1 z.1).differentiableOn one_ne_zero).differentiableAt
        ((isOpen_slice_right hΩ z.1).mem_nhds (by simpa using hz))
    have h := actDirac_biRightAction hd
      (differentiableAt_const (𝔈 n 0) : DifferentiableAt ℝ
        (fun _ : EuclideanPoint (n + 1) => 𝔈 n ((fun _ => (0 : EuclideanCliffordAlgebra n)) z.2))
        z.2)
    rw [hf.2.2.2 z hz, ckPointRightDirac_const_zero] at h
    rw [map_zero, Prod.mk_zero_zero, map_zero] at h
    simpa [biSep] using h

/-- **The first component of a separately monogenic pair is biregular.** -/
theorem isCKBiregular_univ_of_isSeparatelyMonogenicPairOn
    {F : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → BiCoord n}
    (hF : IsSeparatelyMonogenicPairOn (biLeftAction n) (biRightAction n) F univ) :
    IsCKBiregular univ fun z => (𝔈 n).symm (F z).1 := by
  have hF' : ∀ z, F z = (𝔈 n ((𝔈 n).symm (F z).1), 𝔈 n ((𝔈 n).symm (F z).2)) :=
    fun z => biCoord_eq _
  have hx : ∀ y, ContDiff ℝ 1 fun x => F (x, y) := fun y =>
    contDiffOn_univ.1 (by simpa using hF.1 y)
  have hy : ∀ x, ContDiff ℝ 1 fun y => F (x, y) := fun x =>
    contDiffOn_univ.1 (by simpa using hF.2.1 x)
  refine ⟨fun y => ?_, fun x => ?_, fun z _ => ?_, fun z _ => ?_⟩
  · simpa using ((hx y).fst).contDiffOn (s := univ)
  · simpa using ((hy x).fst).contDiffOn (s := univ)
  · have h1 : DifferentiableAt ℝ (fun x => 𝔈 n ((𝔈 n).symm (F (x, z.2)).1)) z.1 := by
      simpa using ((hx z.2).differentiable one_ne_zero z.1).fst
    have h2 : DifferentiableAt ℝ (fun x => 𝔈 n ((𝔈 n).symm (F (x, z.2)).2)) z.1 := by
      simpa using ((hx z.2).differentiable one_ne_zero z.1).snd
    have h := actDirac_biLeftAction h1 h2
    rw [← funext fun x => hF' (x, z.2), hF.2.2.1 z trivial] at h
    have h0 := congrArg Prod.fst (biTwist_injective (h.symm.trans (map_zero _).symm))
    simpa using h0
  · have h1 : DifferentiableAt ℝ (fun y => 𝔈 n ((𝔈 n).symm (F (z.1, y)).1)) z.2 := by
      simpa using ((hy z.1).differentiable one_ne_zero z.2).fst
    have h2 : DifferentiableAt ℝ (fun y => 𝔈 n ((𝔈 n).symm (F (z.1, y)).2)) z.2 := by
      simpa using ((hy z.1).differentiable one_ne_zero z.2).snd
    have h := actDirac_biRightAction h1 h2
    rw [← funext fun y => hF' (z.1, y), hF.2.2.2 z trivial] at h
    have h0 := congrArg Prod.fst (biTwist_injective (h.symm.trans (map_zero _).symm))
    simpa using h0

/-! ## The terms of the Taylor series -/

/-- **The terms `P_{r,s} f`**: the first component of the separately monogenic Taylor terms of
`(𝔈 f, 0)` on the spheres of radii `r₁`, `r₂`. -/
def biTerm (r₁ r₂ : ℝ)
    (f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (p : ℕ × ℕ) (z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) :
    EuclideanCliffordAlgebra n :=
  (𝔈 n).symm (sepTaylorTerm (biLeftAction n) (biRightAction n) r₁ r₂ (biSep f) p.1 p.2 z).1

theorem biTerm_smul (r₁ r₂ : ℝ)
    (f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (p : ℕ × ℕ) (t₁ t₂ : ℝ) (z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) :
    biTerm r₁ r₂ f p (t₁ • z.1, t₂ • z.2) = (t₁ ^ p.1 * t₂ ^ p.2) • biTerm r₁ r₂ f p z := by
  simp only [biTerm, sepTaylorTerm_smul, Prod.smul_fst, map_smul]

theorem biTerm_smul_fst (r₁ r₂ : ℝ)
    (f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (p : ℕ × ℕ) (t : ℝ) (x y : EuclideanPoint (n + 1)) :
    biTerm r₁ r₂ f p (t • x, y) = t ^ p.1 • biTerm r₁ r₂ f p (x, y) := by
  have h := biTerm_smul r₁ r₂ f p t 1 (x, y)
  rwa [one_smul, one_pow, mul_one] at h

theorem biTerm_smul_snd (r₁ r₂ : ℝ)
    (f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (p : ℕ × ℕ) (t : ℝ) (x y : EuclideanPoint (n + 1)) :
    biTerm r₁ r₂ f p (x, t • y) = t ^ p.2 • biTerm r₁ r₂ f p (x, y) := by
  have h := biTerm_smul r₁ r₂ f p 1 t (x, y)
  rwa [one_smul, one_pow, one_mul] at h

section Expansion

variable {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
  {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}

theorem continuousOn_biSep (hc : ContinuousOn (fun z => 𝔈 n (f z)) Ω) :
    ContinuousOn (biSep f) Ω :=
  hc.prodMk continuousOn_const

theorem isSeparatelyMonogenicPairOn_mono {a b : ℕ} {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {ρ₁ : EuclideanCliffordAlgebra a →ₐ[ℝ] Module.End ℝ W}
    {ρ₂ : EuclideanCliffordAlgebra b →ₐ[ℝ] Module.End ℝ W}
    {F : EuclideanPoint a × EuclideanPoint b → W} {Ω Ω' : Set (EuclideanPoint a × EuclideanPoint b)}
    (hF : IsSeparatelyMonogenicPairOn ρ₁ ρ₂ F Ω) (h : Ω' ⊆ Ω) :
    IsSeparatelyMonogenicPairOn ρ₁ ρ₂ F Ω' :=
  ⟨fun y => (hF.1 y).mono fun _ hx => h hx, fun x => (hF.2.1 x).mono fun _ hy => h hy,
    fun z hz => hF.2.2.1 z (h hz), fun z hz => hF.2.2.2 z (h hz)⟩

/-- **The terms do not depend on the bi-ball**: two bi-balls in `Ω` give the same terms. -/
theorem sepTaylorTerm_biSep_eq (hn : 1 ≤ n) (hΩ : IsOpen Ω) (hf : IsCKBiregular Ω f)
    (hc : ContinuousOn (fun z => 𝔈 n (f z)) Ω) {ρ₁ ρ₂ ρ₁' ρ₂' r₁ r₂ r₁' r₂' : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hr₁' : 0 < r₁') (hr₂' : 0 < r₂') (h₁ : r₁ < ρ₁) (h₂ : r₂ < ρ₂)
    (h₁' : r₁' < ρ₁') (h₂' : r₂' < ρ₂')
    (hD : euclideanBall 0 ρ₁ ×ˢ euclideanBall 0 ρ₂ ⊆ Ω)
    (hD' : euclideanBall 0 ρ₁' ×ˢ euclideanBall 0 ρ₂' ⊆ Ω) (k l : ℕ) :
    sepTaylorTerm (biLeftAction n) (biRightAction n) r₁ r₂ (biSep f) k l =
      sepTaylorTerm (biLeftAction n) (biRightAction n) r₁' r₂' (biSep f) k l := by
  have hS := isSeparatelyMonogenicPairOn_biSep hΩ hf
  have hC := continuousOn_biSep hc
  set ε := min (min r₁ r₂) (min r₁' r₂')
  have hε : 0 < ε := lt_min (lt_min hr₁ hr₂) (lt_min hr₁' hr₂')
  have e1 := sepTaylorTerm_radius_eq (by omega) (by omega) (biLeftAction n) (biRightAction n) hε hε
    ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
    h₁ h₂ (isSeparatelyMonogenicPairOn_mono hS hD) (hC.mono hD) k l
  have e2 := sepTaylorTerm_radius_eq (by omega) (by omega) (biLeftAction n) (biRightAction n) hε hε
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    h₁' h₂' (isSeparatelyMonogenicPairOn_mono hS hD') (hC.mono hD') k l
  exact e1.symm.trans e2

/-- **The terms are biregular** in `ℝ^{n+1} × ℝ^{n+1}`. -/
theorem isCKBiregular_biTerm (hn : 1 ≤ n) (hΩ : IsOpen Ω) (hf : IsCKBiregular Ω f)
    (hc : ContinuousOn (fun z => 𝔈 n (f z)) Ω) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hcΩ : euclideanBall 0 c₁ ×ˢ euclideanBall 0 c₂ ⊆ Ω) (p : ℕ × ℕ) :
    IsCKBiregular univ (biTerm (c₁ / 2) (c₂ / 2) f p) := by
  have hsub := (euclideanClosedBall_prod_subset (a := n) (b := n) (half_lt_self hc₁)
    (half_lt_self hc₂)).trans hcΩ
  exact isCKBiregular_univ_of_isSeparatelyMonogenicPairOn
    (isSeparatelyMonogenicPairOn_sepTaylorTerm (by omega) (by omega) _ _ (half_pos hc₁)
      (half_pos hc₂) hΩ hsub (isSeparatelyMonogenicPairOn_biSep hΩ hf)
      ((continuousOn_biSep hc).mono hsub) p.1 p.2)

/-- **The normal bound** on `B̄(0, s₁) × B̄(0, s₂)` inside a bi-ball of `Ω`. -/
theorem exists_norm_biTerm_le (hn : 1 ≤ n) (hΩ : IsOpen Ω) (hf : IsCKBiregular Ω f)
    (hc : ContinuousOn (fun z => 𝔈 n (f z)) Ω) {c₁ c₂ ρ₁ ρ₂ s₁ s₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hcΩ : euclideanBall 0 c₁ ×ˢ euclideanBall 0 c₂ ⊆ Ω)
    (hD : euclideanBall 0 ρ₁ ×ˢ euclideanBall 0 ρ₂ ⊆ Ω) (hs₁ : 0 ≤ s₁) (hs₁ρ : s₁ < ρ₁)
    (hs₂ : 0 ≤ s₂) (hs₂ρ : s₂ < ρ₂) :
    ∃ C a b : ℝ, 0 ≤ C ∧ 0 ≤ a ∧ a < 1 ∧ 0 ≤ b ∧ b < 1 ∧
      ∀ (p : ℕ × ℕ) (z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)),
        euclideanNorm z.1 ≤ s₁ → euclideanNorm z.2 ≤ s₂ →
          ‖𝔈 n (biTerm (c₁ / 2) (c₂ / 2) f p z)‖ ≤ C * a ^ p.1 * b ^ p.2 := by
  have hR₁ : s₁ < (s₁ + ρ₁) / 2 := by linarith
  have hR₂ : s₂ < (s₂ + ρ₂) / 2 := by linarith
  have hsub := (euclideanClosedBall_prod_subset (a := n) (b := n)
    (show (s₁ + ρ₁) / 2 < ρ₁ by linarith) (show (s₂ + ρ₂) / 2 < ρ₂ by linarith)).trans hD
  obtain ⟨C, a, b, hC, ha0, ha1, hb0, hb1, hT⟩ := exists_norm_sepTaylorTerm_le (by omega)
    (by omega) (biLeftAction n) (biRightAction n) ((continuousOn_biSep hc).mono hsub) hs₁ hR₁ hs₂ hR₂
  refine ⟨C, a, b, hC, ha0, ha1, hb0, hb1, fun p z hz₁ hz₂ => ?_⟩
  rw [biTerm, LinearEquiv.apply_symm_apply, sepTaylorTerm_biSep_eq hn hΩ hf hc (half_pos hc₁)
    (half_pos hc₂) (by linarith) (by linarith) (half_lt_self hc₁) (half_lt_self hc₂)
    (show (s₁ + ρ₁) / 2 < ρ₁ by linarith) (show (s₂ + ρ₂) / 2 < ρ₂ by linarith) hcΩ hD]
  exact (norm_fst_le _).trans (hT p.1 p.2 z hz₁ hz₂)

/-- **The series sums to `f`** in every bi-ball of `Ω`. -/
theorem hasSum_biTerm (hn : 1 ≤ n) (hΩ : IsOpen Ω) (hf : IsCKBiregular Ω f)
    (hc : ContinuousOn (fun z => 𝔈 n (f z)) Ω) {c₁ c₂ ρ₁ ρ₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hcΩ : euclideanBall 0 c₁ ×ˢ euclideanBall 0 c₂ ⊆ Ω)
    (hD : euclideanBall 0 ρ₁ ×ˢ euclideanBall 0 ρ₂ ⊆ Ω)
    {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} (hz₁ : euclideanNorm z.1 < ρ₁)
    (hz₂ : euclideanNorm z.2 < ρ₂) :
    HasSum (fun p => 𝔈 n (biTerm (c₁ / 2) (c₂ / 2) f p z)) (𝔈 n (f z)) := by
  have h0₁ := euclideanNorm_nonneg z.1
  have h0₂ := euclideanNorm_nonneg z.2
  set R₁ := (euclideanNorm z.1 + ρ₁) / 2
  set R₂ := (euclideanNorm z.2 + ρ₂) / 2
  have hsub := (euclideanClosedBall_prod_subset (a := n) (b := n)
    (show R₁ < ρ₁ by simp only [R₁]; linarith) (show R₂ < ρ₂ by simp only [R₂]; linarith)).trans hD
  have h := hasSum_sepTaylorTerm (by omega) (by omega) (biLeftAction n) (biRightAction n)
    (x₁ := z.1) (x₂ := z.2)
    (show euclideanNorm (z.1 - 0) < R₁ by rw [sub_zero]; simp only [R₁]; linarith)
    (show euclideanNorm (z.2 - 0) < R₂ by rw [sub_zero]; simp only [R₂]; linarith) hΩ hsub
    (isSeparatelyMonogenicPairOn_biSep hΩ hf) ((continuousOn_biSep hc).mono hsub)
  have h' := (ContinuousLinearMap.fst ℝ (EuclideanCliffordCoordinates n)
    (EuclideanCliffordCoordinates n)).hasSum h
  simp only [Prod.mk.eta, ContinuousLinearMap.coe_fst', biSep] at h'
  convert h' using 2 with p
  rw [biTerm, LinearEquiv.apply_symm_apply, sepTaylorTerm_biSep_eq hn hΩ hf hc (half_pos hc₁)
    (half_pos hc₂) (by simp only [R₁]; linarith) (by simp only [R₂]; linarith) (half_lt_self hc₁)
    (half_lt_self hc₂) (show R₁ < ρ₁ by simp only [R₁]; linarith)
    (show R₂ < ρ₂ by simp only [R₂]; linarith) hcΩ hD]

/-- **Normal convergence on the compact subsets of `Ω`**, when every point of `Ω` lies in a bi-ball
of `Ω`. -/
theorem exists_summable_biTerm_le (hn : 1 ≤ n) (hΩ : IsOpen Ω) (hf : IsCKBiregular Ω f)
    (hc : ContinuousOn (fun z => 𝔈 n (f z)) Ω) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hcΩ : euclideanBall 0 c₁ ×ˢ euclideanBall 0 c₂ ⊆ Ω)
    (hcov : ∀ z ∈ Ω, ∃ ρ₁ ρ₂ : ℝ, euclideanNorm z.1 < ρ₁ ∧ euclideanNorm z.2 < ρ₂ ∧
      euclideanBall 0 ρ₁ ×ˢ euclideanBall 0 ρ₂ ⊆ Ω)
    {K : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hKΩ : K ⊆ Ω) (hK : IsCompact K) :
    ∃ M : ℕ × ℕ → ℝ, Summable M ∧ ∀ p, ∀ z ∈ K, ‖𝔈 n (biTerm (c₁ / 2) (c₂ / 2) f p z)‖ ≤ M p := by
  have hloc : ∀ z ∈ Ω, ∃ U ∈ 𝓝 z, ∃ M : ℕ × ℕ → ℝ, Summable M ∧ (∀ p, 0 ≤ M p) ∧
      ∀ p, ∀ w ∈ U, ‖𝔈 n (biTerm (c₁ / 2) (c₂ / 2) f p w)‖ ≤ M p := by
    intro z hz
    obtain ⟨ρ₁, ρ₂, h₁, h₂, hD⟩ := hcov z hz
    have h0₁ := euclideanNorm_nonneg z.1
    have h0₂ := euclideanNorm_nonneg z.2
    obtain ⟨C, a, b, hC, ha0, ha1, hb0, hb1, hT⟩ := exists_norm_biTerm_le hn hΩ hf hc hc₁ hc₂ hcΩ hD
      (s₁ := (euclideanNorm z.1 + ρ₁) / 2) (s₂ := (euclideanNorm z.2 + ρ₂) / 2) (by linarith)
      (by linarith) (by linarith) (by linarith)
    refine ⟨{w | euclideanNorm w.1 < (euclideanNorm z.1 + ρ₁) / 2 ∧
      euclideanNorm w.2 < (euclideanNorm z.2 + ρ₂) / 2}, ?_, fun p => C * a ^ p.1 * b ^ p.2, ?_,
      fun p => by positivity, fun p w hw => hT p w hw.1.le hw.2.le⟩
    · refine IsOpen.mem_nhds ?_ ⟨by linarith, by linarith⟩
      exact (isOpen_lt (continuous_euclideanNorm.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_euclideanNorm.comp continuous_snd) continuous_const)
    · have h := ((summable_geometric_of_lt_one ha0 ha1).mul_of_nonneg
        (summable_geometric_of_lt_one hb0 hb1) (fun _ => by positivity)
        (fun _ => by positivity)).mul_left C
      exact h.congr fun p => by ring
  choose U hU M hMs hM0 hMb using fun z (hz : z ∈ K) => hloc z (hKΩ hz)
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' U hU
  refine ⟨fun p => ∑ x ∈ t, M x x.2 p, summable_sum fun x _ => hMs x x.2, fun p z hz => ?_⟩
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (ht hz)
  exact (hMb x x.2 p z hzx).trans
    (Finset.single_le_sum (f := fun x : K => M x x.2 p) (fun x _ => hM0 x x.2 p) hx)

/-- **The Taylor series of a locally bounded biregular function** on an open `Ω` containing the
bi-ball `B(0, c₁) × B(0, c₂)` and covered by bi-balls: the terms `P_{r,s} f` are biregular in
`ℝ^{n+1} × ℝ^{n+1}`, homogeneous of degree `(r, s)`, and their series converges normally to `f` on
the compact subsets of `Ω`. -/
theorem biTaylor_expansion (hn : 1 ≤ n) (hΩ : IsOpen Ω) (hf : IsCKBiregular Ω f)
    (hb : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ p ∈ K, ‖𝔈 n (f p)‖ ≤ C) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hcΩ : euclideanBall 0 c₁ ×ˢ euclideanBall 0 c₂ ⊆ Ω)
    (hcov : ∀ z ∈ Ω, ∃ ρ₁ ρ₂ : ℝ, euclideanNorm z.1 < ρ₁ ∧ euclideanNorm z.2 < ρ₂ ∧
      euclideanBall 0 ρ₁ ×ˢ euclideanBall 0 ρ₂ ⊆ Ω) :
    (∀ p, IsCKBiregular univ (biTerm (c₁ / 2) (c₂ / 2) f p)) ∧
      (∀ K ⊆ Ω, IsCompact K → ∃ M : ℕ × ℕ → ℝ, Summable M ∧
        ∀ p, ∀ z ∈ K, ‖𝔈 n (biTerm (c₁ / 2) (c₂ / 2) f p z)‖ ≤ M p) ∧
      ∀ z ∈ Ω, HasSum (fun p => 𝔈 n (biTerm (c₁ / 2) (c₂ / 2) f p z)) (𝔈 n (f z)) := by
  have hc := continuousOn_of_isCKBiregular_of_locallyBounded hΩ hf hb
  refine ⟨isCKBiregular_biTerm hn hΩ hf hc hc₁ hc₂ hcΩ, fun K hKΩ hK =>
    exists_summable_biTerm_le hn hΩ hf hc hc₁ hc₂ hcΩ hcov hKΩ hK, fun z hz => ?_⟩
  obtain ⟨ρ₁, ρ₂, h₁, h₂, hD⟩ := hcov z hz
  exact hasSum_biTerm hn hΩ hf hc hc₁ hc₂ hcΩ hD h₁ h₂

end Expansion

/-! ## Uniqueness, grouping by total degree -/

/-- **Uniqueness of bihomogeneous expansions**, homogeneity asked only for positive scalings: the
argument of `eq_zero_of_hasSum_bihomogeneous`. -/
theorem eq_zero_of_hasSum_bihomogeneous_pos {E₁ E₂ V : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {P : ℕ → ℕ → E₁ × E₂ → V}
    (hP : ∀ k l (t₁ t₂ : ℝ), 0 < t₁ → 0 < t₂ → ∀ x : E₁ × E₂,
      P k l (t₁ • x.1, t₂ • x.2) = (t₁ ^ k * t₂ ^ l) • P k l x)
    (h : ∀ x : E₁ × E₂, ∃ ε > 0, ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ ε → 0 < t₂ → t₂ ≤ ε →
      HasSum (fun p : ℕ × ℕ => P p.1 p.2 (t₁ • x.1, t₂ • x.2)) 0) :
    ∀ k l x, P k l x = 0 := by
  intro k l x
  obtain ⟨ε, hε, hx⟩ := h x
  set c : ℕ → ℕ → V := fun k l => P k l (ε • x.1, ε • x.2)
  have hc : ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ ≤ 1 → 0 < s₂ → s₂ ≤ 1 →
      HasSum (fun p : ℕ × ℕ => (s₁ ^ p.1 * s₂ ^ p.2) • c p.1 p.2) 0 := by
    intro s₁ s₂ hs₁ hs₁1 hs₂ hs₂1
    have := hx (s₁ * ε) (s₂ * ε) (by positivity) (by nlinarith) (by positivity) (by nlinarith)
    convert this using 2 with p
    have h' := hP p.1 p.2 s₁ s₂ hs₁ hs₂ (ε • x.1, ε • x.2)
    simp only [smul_smul] at h'
    rw [h']
  obtain ⟨B, hB⟩ : ∃ B, ∀ k l, ‖c k l‖ ≤ B := by
    have h1 := (hc 1 1 one_pos le_rfl one_pos le_rfl).summable
    simp only [one_pow, mul_one, one_smul] at h1
    obtain ⟨B, hB⟩ := (h1.tendsto_cofinite_zero.norm).bddAbove_range_of_cofinite
    exact ⟨B, fun k l => hB ⟨(k, l), rfl⟩⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
  have hA : ∀ s₂ : ℝ, 0 < s₂ → s₂ < 1 → ∀ k, HasSum (fun l => s₂ ^ l • c k l) 0 := by
    intro s₂ hs₂ hs₂1 k
    have hsum : ∀ k, Summable fun l => s₂ ^ l • c k l := fun k =>
      .of_norm_bounded ((summable_geometric_of_lt_one hs₂.le hs₂1).mul_left B) fun l => by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
        exact mul_le_mul_of_nonneg_right (hB k l) (by positivity)
    have hfib : ∀ s₁ : ℝ, 0 < s₁ → s₁ < 1 →
        HasSum (fun k => s₁ ^ k • ∑' l, s₂ ^ l • c k l) 0 := by
      intro s₁ hs₁ hs₁1
      refine (hc s₁ s₂ hs₁ hs₁1.le hs₂ hs₂1.le).prod_fiberwise fun k => ?_
      simp only [mul_smul]
      exact (hsum k).hasSum.const_smul _ |>.congr_fun fun l => rfl
    have hbd : ∀ k, ‖∑' l, s₂ ^ l • c k l‖ ≤ B * (1 - s₂)⁻¹ * 1 ^ k := fun k => by
      rw [one_pow, mul_one]
      refine (norm_tsum_le_tsum_norm ?_).trans ?_
      · exact .of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
          exact mul_le_mul_of_nonneg_right (hB k l) (by positivity))
          ((summable_geometric_of_lt_one hs₂.le hs₂1).mul_left B)
      · rw [← tsum_geometric_of_lt_one hs₂.le hs₂1, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun l => ?_) ?_ ?_
        · rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
          exact mul_le_mul_of_nonneg_right (hB k l) (by positivity)
        · exact .of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
            exact mul_le_mul_of_nonneg_right (hB k l) (by positivity))
            ((summable_geometric_of_lt_one hs₂.le hs₂1).mul_left B)
        · exact (summable_geometric_of_lt_one hs₂.le hs₂1).mul_left B
    have hz := eq_of_hasSum_pow_smul (k := 0) (b := (0 : V)) one_pos zero_le_one hbd
      fun R hR hR1 => by simpa using hfib R hR hR1
    have hk := hz k
    simp only [ite_self] at hk
    rw [← hk]
    exact (hsum k).hasSum
  have hcl : c k l = 0 := by
    have hz := eq_of_hasSum_pow_smul (k := 0) (b := (0 : V)) (C := B) (r := 1) one_pos zero_le_one
      (fun l => by rw [one_pow, mul_one]; exact hB k l) fun R hR hR1 => by simpa using hA R hR hR1 k
    simpa using hz l
  have h' := hP k l ε ε hε hε x
  rw [show c k l = P k l (ε • x.1, ε • x.2) from rfl] at hcl
  rw [hcl] at h'
  exact (smul_eq_zero.1 h'.symm).resolve_left (by positivity)

/-- A double series grouped by total degree: `∑_{(r,s)} g = ∑_t ∑_{r+s=t} g`. -/
theorem hasSum_sum_antidiagonal {V : Type*} [NormedAddCommGroup V] {g : ℕ × ℕ → V} {a : V}
    (h : HasSum g a) : HasSum (fun t => ∑ p ∈ Finset.antidiagonal t, g p) a :=
  (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2 h).sigma fun t =>
    Finset.hasSum (Finset.antidiagonal t) g

/-- **Finite sums of biregular functions** in `ℝ^{n+1} × ℝ^{n+1}` are biregular. -/
theorem isCKBiregular_univ_sum {ι : Type*} (s : Finset ι)
    {F : ι → EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ∀ i ∈ s, IsCKBiregular univ (F i)) :
    IsCKBiregular univ fun z => ∑ i ∈ s, F i z := by
  have hx : ∀ i ∈ s, ∀ y, ContDiff ℝ 1 fun x => 𝔈 n (F i (x, y)) := fun i hi y =>
    contDiffOn_univ.1 (by simpa using (hF i hi).1 y)
  have hy : ∀ i ∈ s, ∀ x, ContDiff ℝ 1 fun y => 𝔈 n (F i (x, y)) := fun i hi x =>
    contDiffOn_univ.1 (by simpa using (hF i hi).2.1 x)
  have hsx : ∀ y, ContDiff ℝ 1 fun x => 𝔈 n (∑ i ∈ s, F i (x, y)) := fun y => by
    simp only [map_sum]; exact ContDiff.sum fun i hi => hx i hi y
  have hsy : ∀ x, ContDiff ℝ 1 fun y => 𝔈 n (∑ i ∈ s, F i (x, y)) := fun x => by
    simp only [map_sum]; exact ContDiff.sum fun i hi => hy i hi x
  refine ⟨fun y => (hsx y).contDiffOn, fun x => (hsy x).contDiffOn, fun z _ => ?_, fun z _ => ?_⟩
  · have hpart : ∀ j, ckPartial j (fun x => ∑ i ∈ s, F i (x, z.2)) z.1 =
        ∑ i ∈ s, ckPartial j (fun x => F i (x, z.2)) z.1 := fun j => by
      apply (𝔈 n).injective
      simp only [coords_ckPartial, map_sum]
      rw [fderiv_fun_sum fun i hi => (hx i hi z.2).differentiable one_ne_zero z.1]
      simp
    simp only [ckPointDirac, hpart, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i hi => (hF i hi).2.2.1 z trivial
  · have hpart : ∀ j, ckPartial j (fun y => ∑ i ∈ s, F i (z.1, y)) z.2 =
        ∑ i ∈ s, ckPartial j (fun y => F i (z.1, y)) z.2 := fun j => by
      apply (𝔈 n).injective
      simp only [coords_ckPartial, map_sum]
      rw [fderiv_fun_sum fun i hi => (hy i hi z.1).differentiable one_ne_zero z.2]
      simp
    simp only [ckPointRightDirac, hpart, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i hi => (hF i hi).2.2.2 z trivial

theorem euclideanNormSq_lt_sq_iff {x : EuclideanPoint (n + 1)} {R : ℝ} :
    euclideanNormSq x < R ^ 2 ↔ euclideanNorm x < |R| := by
  rw [euclideanNorm, ← Real.sqrt_sq_eq_abs]
  exact (Real.sqrt_lt_sqrt_iff (Finset.sum_nonneg fun i _ => sq_nonneg (x i))).symm

theorem mem_euclideanBall_zero_iff {x : EuclideanPoint (n + 1)} {R : ℝ} :
    x ∈ euclideanBall 0 R ↔ euclideanNorm x < R := by
  simp [euclideanBall]

theorem isCKBiregular_univ_zero :
    IsCKBiregular univ fun _ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
      (0 : EuclideanCliffordAlgebra n) := by
  simpa using isCKBiregular_univ_sum (∅ : Finset ℕ)
    (F := fun _ _ => (0 : EuclideanCliffordAlgebra n)) (by simp)

/-! ## The Taylor series in a bi-ball and in a ball -/

/-- The bi-ball `|x|² < R₁², |y|² < R₂²` is `B(0, |R₁|) × B(0, |R₂|)`. -/
theorem setOf_euclideanNormSq_lt_eq {R₁ R₂ : ℝ} :
    {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
        euclideanNormSq z.1 < R₁ ^ 2 ∧ euclideanNormSq z.2 < R₂ ^ 2} =
      euclideanBall 0 |R₁| ×ˢ euclideanBall 0 |R₂| := by
  ext z
  simp only [mem_ofPred_eq, mem_prod, mem_euclideanBall_zero_iff, euclideanNormSq_lt_sq_iff]

/-- **The Taylor series of a locally bounded biregular function in a bi-ball**: there are terms
`P_{r,s} f`, biregular in `ℝ^{n+1} × ℝ^{n+1}` and homogeneous of degree `(r, s)`, whose series
converges normally to `f` on the compact subsets of the bi-ball; any bihomogeneous family summing to
`f` there is this one. -/
theorem exists_biTaylor_biBall (hn : 1 ≤ n) {R₁ R₂ : ℝ}
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular {z | euclideanNormSq z.1 < R₁ ^ 2 ∧ euclideanNormSq z.2 < R₂ ^ 2} f)
    (hb : ∀ K ⊆ {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
        euclideanNormSq z.1 < R₁ ^ 2 ∧ euclideanNormSq z.2 < R₂ ^ 2}, IsCompact K →
      ∃ C : ℝ, ∀ p ∈ K, ‖𝔈 n (f p)‖ ≤ C) :
    ∃ P : ℕ × ℕ → EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      (∀ p, IsCKBiregular univ (P p)) ∧
      (∀ p x y, ∀ t : ℝ, 0 < t →
        P p (t • x, y) = t ^ p.1 • P p (x, y) ∧ P p (x, t • y) = t ^ p.2 • P p (x, y)) ∧
      (∀ K ⊆ {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
          euclideanNormSq z.1 < R₁ ^ 2 ∧ euclideanNormSq z.2 < R₂ ^ 2}, IsCompact K →
        ∃ M : ℕ × ℕ → ℝ, Summable M ∧ ∀ p, ∀ z ∈ K, ‖𝔈 n (P p z)‖ ≤ M p) ∧
      (∀ z ∈ {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
          euclideanNormSq z.1 < R₁ ^ 2 ∧ euclideanNormSq z.2 < R₂ ^ 2},
        HasSum (fun p => 𝔈 n (P p z)) (𝔈 n (f z))) ∧
      ∀ P' : ℕ × ℕ → EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
        (∀ p x y, ∀ t : ℝ, 0 < t →
          P' p (t • x, y) = t ^ p.1 • P' p (x, y) ∧ P' p (x, t • y) = t ^ p.2 • P' p (x, y)) →
        (∀ z ∈ {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
            euclideanNormSq z.1 < R₁ ^ 2 ∧ euclideanNormSq z.2 < R₂ ^ 2},
          HasSum (fun p => 𝔈 n (P' p z)) (𝔈 n (f z))) →
        ∀ p, EqOn (P' p) (P p)
          {z | euclideanNormSq z.1 < R₁ ^ 2 ∧ euclideanNormSq z.2 < R₂ ^ 2} := by
  rw [setOf_euclideanNormSq_lt_eq] at hf hb ⊢
  by_cases hpos : 0 < |R₁| ∧ 0 < |R₂|
  · obtain ⟨h₁, h₂⟩ := hpos
    have hΩ := (isOpen_euclideanBall (0 : EuclideanPoint (n + 1)) |R₁|).prod
      (isOpen_euclideanBall (0 : EuclideanPoint (n + 1)) |R₂|)
    obtain ⟨hreg, hbd, hsum⟩ := biTaylor_expansion hn hΩ hf hb h₁ h₂ subset_rfl
      fun z hz => ⟨|R₁|, |R₂|, mem_euclideanBall_zero_iff.1 hz.1,
        mem_euclideanBall_zero_iff.1 hz.2, subset_rfl⟩
    refine ⟨biTerm (|R₁| / 2) (|R₂| / 2) f, hreg,
      fun p x y t _ => ⟨biTerm_smul_fst _ _ f p t x y, biTerm_smul_snd _ _ f p t x y⟩, hbd, hsum,
      fun P' hP' hP's p z _ => ?_⟩
    have hhom : ∀ (k l : ℕ) (t₁ t₂ : ℝ), 0 < t₁ → 0 < t₂ →
        ∀ x : EuclideanPoint (n + 1) × EuclideanPoint (n + 1),
          𝔈 n (P' (k, l) (t₁ • x.1, t₂ • x.2)) -
              𝔈 n (biTerm (|R₁| / 2) (|R₂| / 2) f (k, l) (t₁ • x.1, t₂ • x.2)) =
            (t₁ ^ k * t₂ ^ l) • (𝔈 n (P' (k, l) x) -
              𝔈 n (biTerm (|R₁| / 2) (|R₂| / 2) f (k, l) x)) := by
      intro k l t₁ t₂ ht₁ ht₂ x
      rw [(hP' (k, l) x.1 (t₂ • x.2) t₁ ht₁).1, (hP' (k, l) x.1 x.2 t₂ ht₂).2,
        biTerm_smul, smul_smul, map_smul, map_smul, smul_sub]
    have hray : ∀ x : EuclideanPoint (n + 1) × EuclideanPoint (n + 1), ∃ ε > 0,
        ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ ε → 0 < t₂ → t₂ ≤ ε →
          HasSum (fun q : ℕ × ℕ => 𝔈 n (P' (q.1, q.2) (t₁ • x.1, t₂ • x.2)) -
            𝔈 n (biTerm (|R₁| / 2) (|R₂| / 2) f (q.1, q.2) (t₁ • x.1, t₂ • x.2))) 0 := by
      intro x
      obtain ⟨ε, hε, hεx⟩ := exists_smul_mem_euclideanBall_prod h₁ h₂ x
      refine ⟨ε, hε, fun t₁ t₂ ht₁ ht₁ε ht₂ ht₂ε => ?_⟩
      have hm : (t₁ • x.1, t₂ • x.2) ∈ euclideanBall (0 : EuclideanPoint (n + 1)) |R₁| ×ˢ
          euclideanBall (0 : EuclideanPoint (n + 1)) |R₂| := hεx t₁ t₂ ht₁ ht₁ε ht₂ ht₂ε
      have h := (hP's _ hm).sub (hsum _ hm)
      rw [sub_self] at h
      exact h
    have hzero := eq_zero_of_hasSum_bihomogeneous_pos
      (P := fun k l z => 𝔈 n (P' (k, l) z) - 𝔈 n (biTerm (|R₁| / 2) (|R₂| / 2) f (k, l) z))
      hhom hray p.1 p.2 z
    exact (𝔈 n).injective (sub_eq_zero.1 hzero)
  · have hempty : euclideanBall (0 : EuclideanPoint (n + 1)) |R₁| ×ˢ
        euclideanBall (0 : EuclideanPoint (n + 1)) |R₂| = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => hpos ⟨?_, ?_⟩
      · exact (euclideanNorm_nonneg z.1).trans_lt (mem_euclideanBall_zero_iff.1 hz.1)
      · exact (euclideanNorm_nonneg z.2).trans_lt (mem_euclideanBall_zero_iff.1 hz.2)
    rw [hempty]
    refine ⟨fun _ _ => 0, fun _ => isCKBiregular_univ_zero, fun p x y t _ => by simp,
      fun K _ _ => ⟨0, summable_zero, fun p z _ => by simp⟩, fun z hz => hz.elim,
      fun _ _ _ p z hz => hz.elim⟩

/-- **Grouping by total degree**: from bihomogeneous biregular terms `P_{r,s}` summing normally to
`f` on the compact subsets of `Ω`, the terms `T_t = ∑_{r+s=t} P_{r,s}`, biregular and homogeneous of
degree `t`, sum normally to `f` there; any family homogeneous of degree `t` summing to `f` on `Ω`
agrees with it on `Ω` when `Ω` is star-shaped in the sense `c z ∈ Ω` for `z ∈ Ω`, `0 < c ≤ 1`. -/
theorem exists_biTaylor_total {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {P : ℕ × ℕ → EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hreg : ∀ p, IsCKBiregular univ (P p))
    (hP : ∀ p x y, ∀ t : ℝ, 0 < t →
      P p (t • x, y) = t ^ p.1 • P p (x, y) ∧ P p (x, t • y) = t ^ p.2 • P p (x, y))
    (hbd : ∀ K ⊆ Ω, IsCompact K → ∃ M : ℕ × ℕ → ℝ, Summable M ∧ ∀ p, ∀ z ∈ K, ‖𝔈 n (P p z)‖ ≤ M p)
    (hsum : ∀ z ∈ Ω, HasSum (fun p => 𝔈 n (P p z)) (𝔈 n (f z))) :
    ∃ T : ℕ → EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      (∀ t, IsCKBiregular univ (T t)) ∧
      (∀ t z, ∀ c : ℝ, 0 < c → T t (c • z) = c ^ t • T t z) ∧
      (∀ K ⊆ Ω, IsCompact K → ∃ M : ℕ → ℝ, Summable M ∧ ∀ t, ∀ z ∈ K, ‖𝔈 n (T t z)‖ ≤ M t) ∧
      (∀ z ∈ Ω, HasSum (fun t => 𝔈 n (T t z)) (𝔈 n (f z))) ∧
      ((∀ z ∈ Ω, ∀ c : ℝ, 0 < c → c ≤ 1 → c • z ∈ Ω) →
        ∀ T' : ℕ → EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
          (∀ t z, ∀ c : ℝ, 0 < c → T' t (c • z) = c ^ t • T' t z) →
          (∀ z ∈ Ω, HasSum (fun t => 𝔈 n (T' t z)) (𝔈 n (f z))) →
          ∀ t, EqOn (T' t) (T t) Ω) := by
  have hT : ∀ t z, ∀ c : ℝ, 0 < c → (∑ p ∈ Finset.antidiagonal t, P p (c • z)) =
      c ^ t • ∑ p ∈ Finset.antidiagonal t, P p z := fun t z c hc => by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [Prod.smul_def, (hP p z.1 (c • z.2) c hc).1, (hP p z.1 z.2 c hc).2, smul_smul, ← pow_add,
      hp]
  have hsum' : ∀ z ∈ Ω, HasSum (fun t => 𝔈 n (∑ p ∈ Finset.antidiagonal t, P p z)) (𝔈 n (f z)) :=
    fun z hz => by simpa only [map_sum] using hasSum_sum_antidiagonal (hsum z hz)
  refine ⟨fun t z => ∑ p ∈ Finset.antidiagonal t, P p z,
    fun t => isCKBiregular_univ_sum _ fun p _ => hreg p, hT, fun K hKΩ hK => ?_, hsum',
    fun hstar T' hT' hT's t z hz => ?_⟩
  · obtain ⟨M, hM, hMb⟩ := hbd K hKΩ hK
    refine ⟨fun t => ∑ p ∈ Finset.antidiagonal t, M p,
      (hasSum_sum_antidiagonal hM.hasSum).summable, fun t z hz => ?_⟩
    rw [map_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => hMb p z hz)
  · -- uniqueness along the ray `c z`, `0 < c ≤ 1`
    set Q : ℕ → EuclideanCliffordCoordinates n := fun t =>
        𝔈 n (T' t z) - 𝔈 n (∑ p ∈ Finset.antidiagonal t, P p z)
    have hQ : ∀ c : ℝ, 0 < c → c ≤ 1 → HasSum (fun t => c ^ t • Q t) 0 := fun c hc hc1 => by
      have h := (hT's _ (hstar z hz c hc hc1)).sub (hsum' _ (hstar z hz c hc hc1))
      rw [sub_self] at h
      convert h using 2 with t
      simp only [Q, hT' t z c hc, hT t z c hc, map_smul, smul_sub]
    obtain ⟨B, hB⟩ : ∃ B, ∀ t, ‖Q t‖ ≤ B := by
      have h1 := (hQ 1 one_pos le_rfl).summable
      simp only [one_pow, one_smul] at h1
      obtain ⟨B, hB⟩ := (h1.tendsto_cofinite_zero.norm).bddAbove_range_of_cofinite
      exact ⟨B, fun t => hB ⟨t, rfl⟩⟩
    have hz0 := eq_of_hasSum_pow_smul (k := 0) (b := (0 : EuclideanCliffordCoordinates n))
      (C := B) (r := 1) one_pos zero_le_one (fun t => by rw [one_pow, mul_one]; exact hB t)
      fun c hc hc1 => by simpa using hQ c hc hc1.le
    have hq := hz0 t
    simp only [ite_self, Q, sub_eq_zero] at hq
    exact (𝔈 n).injective hq

/-- **The Taylor series of a locally bounded biregular function in a ball** `|x|² + |y|² < R²` of
`ℝ^{2n+2}`: both expansions `f = ∑_{r,s} P_{r,s} f = ∑_t T_t f` converge normally on the compact
subsets of the ball. Every point of the ball lies in a bi-ball `B(0, |x| + ε) × B(0, |y| + ε)` of
the ball, and the terms do not depend on the bi-ball (`sepTaylorTerm_biSep_eq`). -/
theorem exists_biTaylor_ball (hn : 1 ≤ n) {R : ℝ}
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular {z | euclideanNormSq z.1 + euclideanNormSq z.2 < R ^ 2} f)
    (hb : ∀ K ⊆ {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
        euclideanNormSq z.1 + euclideanNormSq z.2 < R ^ 2}, IsCompact K →
      ∃ C : ℝ, ∀ p ∈ K, ‖𝔈 n (f p)‖ ≤ C) :
    ∃ P : ℕ × ℕ → EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      (∀ p, IsCKBiregular univ (P p)) ∧
      (∀ p x y, ∀ t : ℝ, 0 < t →
        P p (t • x, y) = t ^ p.1 • P p (x, y) ∧ P p (x, t • y) = t ^ p.2 • P p (x, y)) ∧
      (∀ K ⊆ {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
          euclideanNormSq z.1 + euclideanNormSq z.2 < R ^ 2}, IsCompact K →
        ∃ M : ℕ × ℕ → ℝ, Summable M ∧ ∀ p, ∀ z ∈ K, ‖𝔈 n (P p z)‖ ≤ M p) ∧
      ∀ z ∈ {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
          euclideanNormSq z.1 + euclideanNormSq z.2 < R ^ 2},
        HasSum (fun p => 𝔈 n (P p z)) (𝔈 n (f z)) := by
  set Ω := {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
    euclideanNormSq z.1 + euclideanNormSq z.2 < R ^ 2}
  have hR2 : R ^ 2 = |R| ^ 2 := (sq_abs R).symm
  by_cases hR : 0 < |R|
  · have hΩ : IsOpen Ω := isOpen_lt (((contDiff_euclideanNormSq (k := 0)).continuous.comp continuous_fst).add
      ((contDiff_euclideanNormSq (k := 0)).continuous.comp continuous_snd)) continuous_const
    have hc : 0 < |R| / 2 := half_pos hR
    have hcΩ : euclideanBall 0 (|R| / 2) ×ˢ euclideanBall 0 (|R| / 2) ⊆ Ω := by
      intro w hw
      have h1 := euclideanNormSq_lt_sq_iff.2 (by
        rw [abs_of_pos hc]; exact mem_euclideanBall_zero_iff.1 hw.1)
      have h2 := euclideanNormSq_lt_sq_iff.2 (by
        rw [abs_of_pos hc]; exact mem_euclideanBall_zero_iff.1 hw.2)
      show euclideanNormSq w.1 + euclideanNormSq w.2 < R ^ 2
      nlinarith
    have hcov : ∀ z ∈ Ω, ∃ ρ₁ ρ₂ : ℝ, euclideanNorm z.1 < ρ₁ ∧ euclideanNorm z.2 < ρ₂ ∧
        euclideanBall 0 ρ₁ ×ˢ euclideanBall 0 ρ₂ ⊆ Ω := by
      intro z hz
      set a := euclideanNorm z.1
      set b := euclideanNorm z.2
      have ha := euclideanNorm_nonneg z.1
      have hb' := euclideanNorm_nonneg z.2
      have hz' : euclideanNormSq z.1 + euclideanNormSq z.2 < R ^ 2 := hz
      have hlt : (a + 0) ^ 2 + (b + 0) ^ 2 < R ^ 2 := by
        simpa only [add_zero, a, b, sq_euclideanNorm] using hz'
      have hcont : Continuous fun δ : ℝ => (a + δ) ^ 2 + (b + δ) ^ 2 := by fun_prop
      have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (a + δ) ^ 2 + (b + δ) ^ 2 < R ^ 2 :=
        nhdsWithin_le_nhds ((hcont.tendsto 0).eventually (gt_mem_nhds hlt))
      obtain ⟨δ, hδ, hδ0⟩ := (hev.and
        (self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioi 0)).exists
      refine ⟨a + δ, b + δ, by linarith [mem_Ioi.1 hδ0], by linarith [mem_Ioi.1 hδ0],
        fun w hw => ?_⟩
      have hw1 := mem_euclideanBall_zero_iff.1 hw.1
      have hw2 := mem_euclideanBall_zero_iff.1 hw.2
      have h1 := euclideanNorm_nonneg w.1
      have h2 := euclideanNorm_nonneg w.2
      show euclideanNormSq w.1 + euclideanNormSq w.2 < R ^ 2
      rw [← sq_euclideanNorm, ← sq_euclideanNorm]
      have : euclideanNorm w.1 ^ 2 < (a + δ) ^ 2 := by nlinarith
      have : euclideanNorm w.2 ^ 2 < (b + δ) ^ 2 := by nlinarith
      linarith
    obtain ⟨hreg, hbd, hsum⟩ := biTaylor_expansion hn hΩ hf hb hc hc hcΩ hcov
    exact ⟨biTerm (|R| / 2 / 2) (|R| / 2 / 2) f, hreg,
      fun p x y t _ => ⟨biTerm_smul_fst _ _ f p t x y, biTerm_smul_snd _ _ f p t x y⟩, hbd, hsum⟩
  · have hempty : Ω = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      have hz' : euclideanNormSq z.1 + euclideanNormSq z.2 < R ^ 2 := hz
      have h0 : |R| = 0 := le_antisymm (not_lt.1 hR) (abs_nonneg R)
      rw [hR2, h0] at hz'
      linarith [euclideanNormSq_nonneg z.1, euclideanNormSq_nonneg z.2]
    rw [hempty]
    exact ⟨fun _ _ => 0, fun _ => isCKBiregular_univ_zero, fun p x y t _ => by simp,
      fun K _ _ => ⟨0, summable_zero, fun p z _ => by simp⟩, fun z hz => hz.elim⟩

/-- **The Taylor series by total degree in a bi-ball**: `f = ∑_t T_t f`, `T_t f = ∑_{r+s=t} P_{r,s} f`
biregular and homogeneous of degree `t` in `(x, y)`, normally convergent on the compact subsets of
the bi-ball, and unique. -/
theorem exists_biTaylor_total_biBall (hn : 1 ≤ n) {R₁ R₂ : ℝ}
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular {z | euclideanNormSq z.1 < R₁ ^ 2 ∧ euclideanNormSq z.2 < R₂ ^ 2} f)
    (hb : ∀ K ⊆ {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
        euclideanNormSq z.1 < R₁ ^ 2 ∧ euclideanNormSq z.2 < R₂ ^ 2}, IsCompact K →
      ∃ C : ℝ, ∀ p ∈ K, ‖𝔈 n (f p)‖ ≤ C) :
    ∃ T : ℕ → EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      (∀ t, IsCKBiregular univ (T t)) ∧
      (∀ t z, ∀ c : ℝ, 0 < c → T t (c • z) = c ^ t • T t z) ∧
      (∀ K ⊆ {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
          euclideanNormSq z.1 < R₁ ^ 2 ∧ euclideanNormSq z.2 < R₂ ^ 2}, IsCompact K →
        ∃ M : ℕ → ℝ, Summable M ∧ ∀ t, ∀ z ∈ K, ‖𝔈 n (T t z)‖ ≤ M t) ∧
      (∀ z ∈ {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
          euclideanNormSq z.1 < R₁ ^ 2 ∧ euclideanNormSq z.2 < R₂ ^ 2},
        HasSum (fun t => 𝔈 n (T t z)) (𝔈 n (f z))) ∧
      ∀ T' : ℕ → EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
        (∀ t z, ∀ c : ℝ, 0 < c → T' t (c • z) = c ^ t • T' t z) →
        (∀ z ∈ {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
            euclideanNormSq z.1 < R₁ ^ 2 ∧ euclideanNormSq z.2 < R₂ ^ 2},
          HasSum (fun t => 𝔈 n (T' t z)) (𝔈 n (f z))) →
        ∀ t, EqOn (T' t) (T t)
          {z | euclideanNormSq z.1 < R₁ ^ 2 ∧ euclideanNormSq z.2 < R₂ ^ 2} := by
  obtain ⟨P, hreg, hP, hbd, hsum, -⟩ := exists_biTaylor_biBall hn hf hb
  obtain ⟨T, hTreg, hT, hTbd, hTsum, huniq⟩ := exists_biTaylor_total hreg hP hbd hsum
  refine ⟨T, hTreg, hT, hTbd, hTsum, huniq fun z hz c hc hc1 => ?_⟩
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  obtain ⟨h₁, h₂⟩ := hz
  refine ⟨?_, ?_⟩
  · show euclideanNormSq (c • z.1) < R₁ ^ 2
    rw [euclideanNormSq_smul]
    nlinarith [euclideanNormSq_nonneg z.1]
  · show euclideanNormSq (c • z.2) < R₂ ^ 2
    rw [euclideanNormSq_smul]
    nlinarith [euclideanNormSq_nonneg z.2]

/-- **Both Taylor expansions in a ball** of `ℝ^{2n+2}`: `f = ∑_{r,s} P_{r,s} f = ∑_t T_t f`, both
normally convergent on the compact subsets of the ball. -/
theorem exists_biTaylor_ball_total (hn : 1 ≤ n) {R : ℝ}
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular {z | euclideanNormSq z.1 + euclideanNormSq z.2 < R ^ 2} f)
    (hb : ∀ K ⊆ {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
        euclideanNormSq z.1 + euclideanNormSq z.2 < R ^ 2}, IsCompact K →
      ∃ C : ℝ, ∀ p ∈ K, ‖𝔈 n (f p)‖ ≤ C) :
    ∃ P : ℕ × ℕ → EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      (∀ p, IsCKBiregular univ (P p)) ∧
      (∀ p x y, ∀ t : ℝ, 0 < t →
        P p (t • x, y) = t ^ p.1 • P p (x, y) ∧ P p (x, t • y) = t ^ p.2 • P p (x, y)) ∧
      (∀ K ⊆ {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
          euclideanNormSq z.1 + euclideanNormSq z.2 < R ^ 2}, IsCompact K →
        ∃ M : ℕ × ℕ → ℝ, Summable M ∧ ∀ p, ∀ z ∈ K, ‖𝔈 n (P p z)‖ ≤ M p) ∧
      (∀ z ∈ {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
          euclideanNormSq z.1 + euclideanNormSq z.2 < R ^ 2},
        HasSum (fun p => 𝔈 n (P p z)) (𝔈 n (f z))) ∧
      (∀ K ⊆ {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
          euclideanNormSq z.1 + euclideanNormSq z.2 < R ^ 2}, IsCompact K →
        ∃ M : ℕ → ℝ, Summable M ∧
          ∀ t, ∀ z ∈ K, ‖𝔈 n (∑ p ∈ Finset.antidiagonal t, P p z)‖ ≤ M t) ∧
      ∀ z ∈ {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
          euclideanNormSq z.1 + euclideanNormSq z.2 < R ^ 2},
        HasSum (fun t => 𝔈 n (∑ p ∈ Finset.antidiagonal t, P p z)) (𝔈 n (f z)) := by
  obtain ⟨P, hreg, hP, hbd, hsum⟩ := exists_biTaylor_ball hn hf hb
  refine ⟨P, hreg, hP, hbd, hsum, fun K hKΩ hK => ?_, fun z hz => ?_⟩
  · obtain ⟨M, hM, hMb⟩ := hbd K hKΩ hK
    refine ⟨fun t => ∑ p ∈ Finset.antidiagonal t, M p,
      (hasSum_sum_antidiagonal hM.hasSum).summable, fun t z hz => ?_⟩
    rw [map_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => hMb p z hz)
  · simpa only [map_sum] using hasSum_sum_antidiagonal (hsum z hz)

end CliffordAnalysis

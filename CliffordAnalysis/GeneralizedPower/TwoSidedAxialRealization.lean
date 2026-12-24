/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.TwoSidedAxialCK
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# The polynomials (17) are of the form (6)

[PSS17b, Corollary 1, p. 10]: the CK extension of each polynomial of (17)
(`twoSidedAxialPolynomials m`) is `A Pₖ,ₗ + B x Pₖ,ₗ + B Pₖ,ₗ x + D x Pₖ,ₗ x` with `A`, `B`, `D`
polynomials in `(x₀, r)` (`twoSidedAxialMul m A B B D Pₖ,ₗ`):
`exists_ckRealize_ckExtension_eq_twoSidedAxialMul`.

## The argument

By (11)–(14) (`polynomialDirac_radiusPower_of_mem_hodgeDeRham`, …) the span `S` of the blocks
`|x|^{2i} P`, `|x|^{2i}(x P + P x)`, `|x|^{2i} x P x` is mapped into itself by `∂ₓ²` (the `x P` and
`P x` parts of `∂ₓ²(|x|^{2i}(x P + P x))` come with the same coefficient `−2i(2i + 2d + m)`), and
each polynomial `g` of (17) has `g, ∂ₓ g ∈ S` (for the first family this is the value of `αₙ,ₗ`).
So every `∂ₓʲ g` lies in `S`, and `CK[g] = ∑ⱼ (−x₀)ʲ/j! ∂ₓʲ g` (`ckExtension_eq_sum`) is of the
form (6) with `C = B`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝔯" => polynomialRadiusPower

/-! ### Realization -/

private theorem realize_radiusSq (F : CliffordPolynomial m) (y : EuclideanPoint m) :
    cliffordPolynomialRealize m (polynomialRadiusSq F) y =
      euclideanNormSq y • cliffordPolynomialRealize m F y := by
  rw [polynomialRadiusSq_apply, map_neg, Pi.neg_apply, cliffordPolynomialRealize_polynomialPosition,
    smoothPosition, cliffordPolynomialRealize_polynomialPosition, smoothPosition, ← mul_assoc,
    ι_mul_ι_self, smul_mul_assoc, one_mul, neg_smul, neg_neg]

private theorem realize_radiusPower (i : ℕ) (F : CliffordPolynomial m) (y : EuclideanPoint m) :
    cliffordPolynomialRealize m (𝔯 i F) y =
      euclideanNormSq y ^ i • cliffordPolynomialRealize m F y := by
  induction i with
  | zero => simp
  | succ i ih => rw [polynomialRadiusPower_succ, realize_radiusSq, ih, smul_smul, pow_succ']

private theorem realize_position (F : CliffordPolynomial m) (y : EuclideanPoint m) :
    cliffordPolynomialRealize m (polynomialPosition F) y = ιₘ y * cliffordPolynomialRealize m F y := by
  rw [cliffordPolynomialRealize_polynomialPosition]
  rfl

private theorem realize_rightPosition (F : CliffordPolynomial m) (y : EuclideanPoint m) :
    cliffordPolynomialRealize m (polynomialRightPosition F) y =
      cliffordPolynomialRealize m F y * ιₘ y := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
    change cliffordPolynomialRealize m (polynomialRightPosition (CliffordPolynomial.tmul a p)) y =
      cliffordPolynomialRealize m (CliffordPolynomial.tmul a p) y * ιₘ y
    rw [polynomialRightPosition_eq_sum, map_sum, Finset.sum_apply, cliffordPolynomialRealize_tmul,
      ι_eq_sum_smul_generator y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [polynomialCoordinateMultiplication_tmul, polynomialRightMul_tmul,
      cliffordPolynomialRealize_tmul, MvPolynomial.eval_mul, MvPolynomial.eval_X,
      euclideanCliffordGenerator, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]
  | add F G hF hG =>
    have e : polynomialRightPosition (F + G) =
        polynomialRightPosition F + polynomialRightPosition G :=
      map_add (polynomialRightPositionLinearMap (n := m)) F G
    rw [e, map_add, Pi.add_apply, hF, hG, map_add, Pi.add_apply, add_mul]

private theorem ckRealize_ckScalarPolynomialMul (q : MvPolynomial (Option (Fin m)) ℝ)
    (F : CKPolynomial m) (p : ℝ × EuclideanPoint m) :
    ckRealize m (ckScalarPolynomialMul q F) p =
      MvPolynomial.eval (ckEvalPoint p) q • ckRealize m F p := by
  induction F using TensorProduct.inductionOn with
  | tmul a r =>
    change ckRealize m (ckScalarPolynomialMul q (CKPolynomial.tmul a r)) p =
      _ • ckRealize m (CKPolynomial.tmul a r) p
    rw [ckScalarPolynomialMul_tmul, ckRealize_tmul, ckRealize_tmul, MvPolynomial.eval_mul,
      mul_smul]
  | add F G hF hG => rw [map_add, map_add, Pi.add_apply, hF, hG, map_add, Pi.add_apply, smul_add]

/-- `CK[g](x₀, x) = ∑ⱼ cⱼ x₀ʲ (∂ₓʲ g)(x)`. -/
private theorem ckRealize_ckExtension_eq_sum (g : CliffordPolynomial m) (p : ℝ × EuclideanPoint m) :
    ckRealize m (ckExtension g) p =
      ∑ j ∈ range (polynomialDiracNilpotenceIndex g + 1),
        (ckSeriesCoefficient j * p.1 ^ j) •
          cliffordPolynomialRealize m (polynomialDiracIterate j g) p.2 := by
  rw [ckExtension_eq_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ckSeriesTerm, ckRealize_ckScalarPolynomialMul, ckRealize_ckBoundaryLift, ckSeriesScalar,
    MvPolynomial.eval_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X]
  rfl

/-! ### The block span -/

section Blocks

variable {s d : ℕ} {P : CliffordPolynomial m}

/-- The span of `|x|^{2i} P`, `|x|^{2i}(x P + P x)`, `|x|^{2i} x P x`. -/
private def blockSpan (P : CliffordPolynomial m) : Submodule ℝ (CliffordPolynomial m) :=
  Submodule.span ℝ (Set.range (fun i => 𝔯 i P) ∪
    Set.range (fun i => 𝔯 i (polynomialPosition P + polynomialRightPosition P)) ∪
    Set.range (fun i => 𝔯 i (polynomialPosition (polynomialRightPosition P))))

private theorem genP_mem (i : ℕ) : 𝔯 i P ∈ blockSpan P :=
  Submodule.subset_span (Or.inl (Or.inl ⟨i, rfl⟩))

private theorem genS_mem (i : ℕ) :
    𝔯 i (polynomialPosition P + polynomialRightPosition P) ∈ blockSpan P :=
  Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))

private theorem genD_mem (i : ℕ) :
    𝔯 i (polynomialPosition (polynomialRightPosition P)) ∈ blockSpan P :=
  Submodule.subset_span (Or.inr ⟨i, rfl⟩)

private theorem dirac_add (F G : CliffordPolynomial m) :
    polynomialDirac (F + G) = polynomialDirac F + polynomialDirac G := by
  simpa only [polynomialDiracLinearMap_apply] using map_add (polynomialDiracLinearMap (n := m)) F G

private theorem dirac_sub (F G : CliffordPolynomial m) :
    polynomialDirac (F - G) = polynomialDirac F - polynomialDirac G := by
  simpa only [polynomialDiracLinearMap_apply] using map_sub (polynomialDiracLinearMap (n := m)) F G

private theorem dirac_smul (c : ℝ) (F : CliffordPolynomial m) :
    polynomialDirac (c • F) = c • polynomialDirac F := by
  simpa only [polynomialDiracLinearMap_apply] using map_smul (polynomialDiracLinearMap (n := m)) c F

private theorem dirac_neg (F : CliffordPolynomial m) :
    polynomialDirac (-F) = -polynomialDirac F := by
  simpa only [polynomialDiracLinearMap_apply] using map_neg (polynomialDiracLinearMap (n := m)) F

private theorem radiusPower_add' (p : ℕ) (F G : CliffordPolynomial m) :
    𝔯 p (F + G) = 𝔯 p F + 𝔯 p G := by
  simpa only [polynomialRadiusPowerLinearMap_apply] using
    map_add (polynomialRadiusPowerLinearMap (n := m) p) F G

private theorem diracS (hh : P ∈ hodgeDeRhamSubmodule m s d) (i : ℕ) :
    polynomialDirac (𝔯 i (polynomialPosition P + polynomialRightPosition P)) =
      -((2 * (i : ℝ) + 2 * d + m) • 𝔯 i P) +
        ((2 * (i : ℝ)) • 𝔯 (i - 1) (polynomialPosition (polynomialRightPosition P)) +
          twoSidedMu m s • 𝔯 i P) := by
  rw [radiusPower_add', dirac_add, polynomialDirac_radiusPower_position_of_mem_hodgeDeRham i hh,
    polynomialDirac_radiusPower_rightPosition_of_mem_hodgeDeRham i hh]

/-- `∂ₓ²` maps the block span into itself. -/
private theorem dirac_dirac_mem (hh : P ∈ hodgeDeRhamSubmodule m s d) {F : CliffordPolynomial m}
    (hF : F ∈ blockSpan P) : polynomialDirac (polynomialDirac F) ∈ blockSpan P := by
  let L : CliffordPolynomial m →ₗ[ℝ] CliffordPolynomial m :=
    polynomialDiracLinearMap.comp polynomialDiracLinearMap
  have hL : ∀ F, L F = polynomialDirac (polynomialDirac F) := fun F => by
    simp only [L, LinearMap.comp_apply, polynomialDiracLinearMap_apply]
  suffices h : blockSpan P ≤ (blockSpan P).comap L from hL F ▸ h hF
  refine Submodule.span_le.2 ?_
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) <;> simp only [SetLike.mem_coe, Submodule.mem_comap,
    hL]
  · rw [polynomialDirac_radiusPower_of_mem_hodgeDeRham i hh, dirac_smul,
      polynomialDirac_radiusPower_position_of_mem_hodgeDeRham _ hh]
    exact Submodule.smul_mem _ _ (neg_mem (Submodule.smul_mem _ _ (genP_mem _)))
  · rw [diracS hh i, dirac_add, dirac_add, dirac_neg, dirac_smul, dirac_smul, dirac_smul,
      polynomialDirac_radiusPower_of_mem_hodgeDeRham i hh,
      polynomialDirac_radiusPower_position_rightPosition_of_mem_hodgeDeRham _ hh]
    rcases i with _ | i
    · simp
    · have e : polynomialRadiusPower i (polynomialPosition P + polynomialRightPosition P) =
          𝔯 i (polynomialPosition P) + 𝔯 i (polynomialRightPosition P) := radiusPower_add' _ _ _
      have key := genS_mem (P := P) i
      rw [e] at key
      simp only [Nat.add_sub_cancel]
      convert Submodule.smul_mem _ (-(2 * ((i + 1 : ℕ) : ℝ)) * (2 * ((i + 1 : ℕ) : ℝ) + 2 * d + m))
        key using 1
      push_cast
      module
  · rw [polynomialDirac_radiusPower_position_rightPosition_of_mem_hodgeDeRham i hh, dirac_sub,
      dirac_neg, dirac_smul, dirac_smul,
      polynomialDirac_radiusPower_rightPosition_of_mem_hodgeDeRham i hh,
      polynomialDirac_radiusPower_position_of_mem_hodgeDeRham i hh]
    exact sub_mem (neg_mem (Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _ (genD_mem _))
      (Submodule.smul_mem _ _ (genP_mem _))))) (Submodule.smul_mem _ _ (neg_mem
      (Submodule.smul_mem _ _ (genP_mem _))))

private theorem dirac_iterate_mem (hh : P ∈ hodgeDeRhamSubmodule m s d) {g : CliffordPolynomial m}
    (hg : g ∈ blockSpan P) (hg' : polynomialDirac g ∈ blockSpan P) (j : ℕ) :
    polynomialDiracIterate j g ∈ blockSpan P := by
  have key : ∀ j, polynomialDiracIterate j g ∈ blockSpan P ∧
      polynomialDiracIterate (j + 1) g ∈ blockSpan P := by
    intro j
    induction j with
    | zero => exact ⟨hg, hg'⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have e : polynomialDiracIterate (j + 1 + 1) g =
          polynomialDirac (polynomialDirac (polynomialDiracIterate j g)) := rfl
      rw [e]
      exact dirac_dirac_mem hh ih.1
  exact (key j).1

/-- Elements of the block span realize to `α(|x|²) P + β(|x|²)(x P + P x) + δ(|x|²) x P x`. -/
private theorem realize_of_mem_blockSpan {F : CliffordPolynomial m} (hF : F ∈ blockSpan P) :
    ∃ α β δ : Polynomial ℝ, ∀ y, cliffordPolynomialRealize m F y =
      Polynomial.aeval (euclideanNormSq y) α • cliffordPolynomialRealize m P y +
        Polynomial.aeval (euclideanNormSq y) β •
          (ιₘ y * cliffordPolynomialRealize m P y + cliffordPolynomialRealize m P y * ιₘ y) +
        Polynomial.aeval (euclideanNormSq y) δ •
          (ιₘ y * cliffordPolynomialRealize m P y * ιₘ y) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    rcases hF with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · refine ⟨Polynomial.X ^ i, 0, 0, fun y => ?_⟩
      rw [realize_radiusPower]
      simp
    · refine ⟨0, Polynomial.X ^ i, 0, fun y => ?_⟩
      rw [realize_radiusPower, map_add, Pi.add_apply, realize_position, realize_rightPosition]
      simp
    · refine ⟨0, 0, Polynomial.X ^ i, fun y => ?_⟩
      rw [realize_radiusPower, realize_position, realize_rightPosition, mul_assoc]
      simp
  | zero => exact ⟨0, 0, 0, fun y => by simp⟩
  | add F G _ _ hF hG =>
    obtain ⟨a₁, b₁, c₁, h₁⟩ := hF
    obtain ⟨a₂, b₂, c₂, h₂⟩ := hG
    refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, fun y => ?_⟩
    rw [map_add, Pi.add_apply, h₁, h₂]
    simp only [map_add, add_smul]
    abel
  | smul c F _ hF =>
    obtain ⟨a, b, e, h⟩ := hF
    refine ⟨Polynomial.C c * a, Polynomial.C c * b, Polynomial.C c * e, fun y => ?_⟩
    rw [map_smul, Pi.smul_apply, h]
    simp only [map_mul, Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, smul_add,
      smul_smul]

/-- The polynomials (17) and their Dirac derivatives lie in the block span. -/
private theorem mem_blockSpan_of_family {l : ℕ} (hP : P ∈ homogeneousMonogenicSubmodule m d)
    (hl : polyGradeProj m l P = P) {g : CliffordPolynomial m}
    (hg : g = P ∨ (∃ n, 1 ≤ n ∧ g = twoSidedAxialEven m d l n P) ∨
      ∃ n, g = twoSidedAxialOdd m n P) :
    g ∈ blockSpan P ∧ polynomialDirac g ∈ blockSpan P := by
  have hh := mem_hodgeDeRhamSubmodule_iff_monogenic_grade.2 ⟨hP, hl⟩
  rcases hg with rfl | ⟨n, hn, rfl⟩ | ⟨n, rfl⟩
  · refine ⟨genP_mem 0, ?_⟩
    rw [((mem_homogeneousMonogenicSubmodule g).1 hP).2]
    exact zero_mem _
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
    rw [twoSidedAxialEven, polynomialRadiusSq_iterate, polynomialRadiusSq_iterate,
      Nat.add_sub_cancel]
    refine ⟨add_mem (Submodule.smul_mem _ _ (genP_mem _)) (genD_mem _), ?_⟩
    rw [dirac_add, dirac_smul, polynomialDirac_radiusPower_of_mem_hodgeDeRham _ hh,
      polynomialDirac_radiusPower_position_rightPosition_of_mem_hodgeDeRham _ hh,
      Nat.add_sub_cancel]
    have key := genS_mem (P := P) q
    rw [radiusPower_add'] at key
    convert Submodule.smul_mem _ (-(2 * (q : ℝ) + 2 * d + m + 2)) key using 1
    have hq : (2 * ((q + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have e : (-((2 * d + 2 * (q + 1 : ℕ) + m : ℝ) - twoSidedMu m l) / (2 * ((q + 1 : ℕ) : ℝ))) *
        (2 * ((q + 1 : ℕ) : ℝ)) = -((2 * d + 2 * (q + 1 : ℕ) + m : ℝ) - twoSidedMu m l) :=
      div_mul_cancel₀ _ hq
    push_cast at e ⊢
    linear_combination (norm := module) e • 𝔯 q (polynomialPosition P)
  · rw [twoSidedAxialOdd, polynomialRadiusSq_iterate]
    refine ⟨genS_mem n, ?_⟩
    rw [diracS hh n]
    exact add_mem (neg_mem (Submodule.smul_mem _ _ (genP_mem _)))
      (add_mem (Submodule.smul_mem _ _ (genD_mem _)) (Submodule.smul_mem _ _ (genP_mem _)))

end Blocks

/-! ### Corollary 1: the form (6) -/

/-- **[PSS17b, Corollary 1, p. 10]**: the CK extension of each polynomial (17), built from a
homogeneous monogenic `ℓ`-vector valued `Pₖ,ₗ` of degree `d`, is of the form (6) with `C = B`:
`CK[g] = A Pₖ,ₗ + B x Pₖ,ₗ + B Pₖ,ₗ x + D x Pₖ,ₗ x` with `A`, `B`, `D` smooth (polynomials in
`t₀` and `t₁²`) functions of `(x₀, r)`. -/
theorem exists_ckRealize_ckExtension_eq_twoSidedAxialMul {d l : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m d) (hl : polyGradeProj m l P = P)
    {g : CliffordPolynomial m}
    (hg : g = P ∨ (∃ n, 1 ≤ n ∧ g = twoSidedAxialEven m d l n P) ∨
      ∃ n, g = twoSidedAxialOdd m n P) :
    ∃ A B D : (Fin 2 → ℝ) → ℝ, ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ D ∧
      ckRealize m (ckExtension g) = twoSidedAxialMul m A B B D (cliffordPolynomialRealize m P) := by
  have hh := mem_hodgeDeRhamSubmodule_iff_monogenic_grade.2 ⟨hP, hl⟩
  obtain ⟨hg₀, hg₁⟩ := mem_blockSpan_of_family hP hl hg
  have hj := fun j => realize_of_mem_blockSpan (dirac_iterate_mem hh hg₀ hg₁ j)
  choose α β δ hαβδ using hj
  obtain ⟨N, hN⟩ : ∃ N, N = polynomialDiracNilpotenceIndex g := ⟨_, rfl⟩
  let coef : (ℕ → Polynomial ℝ) → (Fin 2 → ℝ) → ℝ := fun γ t =>
    ∑ j ∈ range (N + 1), ckSeriesCoefficient j * t 0 ^ j * Polynomial.aeval (t 1 ^ 2) (γ j)
  have hcd : ∀ γ, ContDiff ℝ ∞ (coef γ) := fun γ =>
    ContDiff.sum fun j _ => (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (0 : Fin 2)).pow j)).mul
      ((Polynomial.contDiff_aeval (γ j) _).comp ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (1 : Fin 2)).pow 2))
  refine ⟨coef α, coef β, coef δ, hcd α, hcd β, hcd δ, ?_⟩
  funext p
  obtain ⟨x₀, x⟩ := p
  have h0 : (radialPlanePoint x₀ (Real.sqrt (euclideanNormSq x))) 0 = x₀ := by
    simp [radialPlanePoint]
  have h1 : (radialPlanePoint x₀ (Real.sqrt (euclideanNormSq x))) 1 ^ 2 = euclideanNormSq x := by
    simp [radialPlanePoint, Real.sq_sqrt (euclideanNormSq_nonneg x)]
  rw [ckRealize_ckExtension_eq_sum, ← hN, twoSidedAxialMul]
  simp only [coef, h0, h1, Finset.sum_smul, hαβδ, smul_add, smul_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_assoc]
  module

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Smooth.MultivectorDirac
public import CliffordAnalysis.Smooth.TwoSided
public import CliffordAnalysis.Algebra.CliffordLipschitz

/-!
# Two-sided monogenic functions grade by grade

[PSS17b, Proposition 2 and Remark 1, p. 5] (the paper's reference [1]): with the multivector decomposition
`F = ∑ₗ [F]ₗ` (`gradeProj`), `F` is two-sided monogenic, `∂ₓF = 0 = F∂ₓ`, if and only if every
`[F]ₗ` is left monogenic (`smoothDirac_eq_zero_and_smoothRightDirac_eq_zero_iff`, pointwise, `F`
differentiable; `smoothTwoSidedMonogenicOnNhd_iff_gradeProj`); and on a connected open set the
scalar part `[F]₀` and the pseudoscalar part `[F]_m` of a two-sided monogenic function are constant
(`exists_eqOn_const_gradeProj_zero`, `exists_eqOn_const_gradeProj_top`).

## The argument

For an `l`-vector function `Fₗ`, `∂ₓFₗ = ∂⁻Fₗ + ∂⁺Fₗ` (grades `l − 1`, `l + 1`) and
`Fₗ∂ₓ = (−1)^{l+1}∂⁻Fₗ + (−1)ˡ∂⁺Fₗ` (`Smooth/MultivectorDirac.lean`). The sum and the difference of
`∂ₓF = ∑ₗ ∂ₓFₗ = 0` and `F∂ₓ = ∑ₗ Fₗ∂ₓ = 0` are `∑_{l odd} 2∂⁻Fₗ + ∑_{l even} 2∂⁺Fₗ = 0` and
`∑_{l even} 2∂⁻Fₗ + ∑_{l odd} 2∂⁺Fₗ = 0`, sums of terms of pairwise distinct grades
(`eq_zero_of_sum_eq_zero_of_injOn_grade`); so every `∂^±Fₗ` vanishes. In grade `0`, `∂ₓ[F]₀ = 0` is
`∑ⱼ (∂ⱼ[F]₀) eⱼ = 0`; in grade `m` the same after multiplying by the pseudoscalar.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-- **Terms of pairwise distinct grades are independent**: if `∑_{l ∈ s} aₗ = 0` with `aₗ` a
`g(l)`-vector and `g` injective on `s`, every `aₗ` vanishes. -/
theorem eq_zero_of_sum_eq_zero_of_injOn_grade {s : Finset ℕ} {a : ℕ → EuclideanCliffordAlgebra m}
    {g : ℕ → ℕ} (hg : Set.InjOn g s) (ha : ∀ l ∈ s, a l ∈ euclideanGrade m (g l))
    (h : ∑ l ∈ s, a l = 0) : ∀ l ∈ s, a l = 0 := by
  intro l₀ hl₀
  have h' := congrArg (gradeProj m (g l₀)) h
  rw [map_sum, map_zero, Finset.sum_eq_single l₀ (fun l hl hne => gradeProj_of_mem_of_ne (ha l hl)
    (fun he => hne (hg hl hl₀ he))) (fun h => absurd hl₀ h), gradeProj_of_mem (ha l₀ hl₀)] at h'
  exact h'

/-- The right Dirac operator of `L ∘ F` at a point where `F` is differentiable. -/
private theorem smoothRightDirac_comp_linearMap_apply
    (L : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m)
    {F : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hF : DifferentiableAt ℝ (cliffordCoordinates F) x) :
    smoothRightDirac (fun y => L (F y)) x = ∑ j, L (smoothPartial j F x) * ιₘ (standardBasisVector j) := by
  simp only [smoothRightDirac, smoothPartial_comp_linearMap_apply _ L hF]

/-- `∂ₓF = ∑ₗ ∂ₓ[F]ₗ`. -/
private theorem smoothDirac_eq_sum_gradeProj {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hF : DifferentiableAt ℝ (cliffordCoordinates F) x) :
    smoothDirac F x = ∑ l ∈ Finset.range (m + 1), smoothDirac (fun y => gradeProj m l (F y)) x := by
  simp only [smoothDirac_comp_linearMap_apply _ hF]
  rw [Finset.sum_comm]
  simp only [smoothDirac, smul_eq_mul, ← Finset.mul_sum, sum_gradeProj]

/-- `F∂ₓ = ∑ₗ [F]ₗ∂ₓ`. -/
private theorem smoothRightDirac_eq_sum_gradeProj {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hF : DifferentiableAt ℝ (cliffordCoordinates F) x) :
    smoothRightDirac F x =
      ∑ l ∈ Finset.range (m + 1), smoothRightDirac (fun y => gradeProj m l (F y)) x := by
  simp only [smoothRightDirac_comp_linearMap_apply _ hF]
  rw [Finset.sum_comm]
  simp only [smoothRightDirac, ← Finset.sum_mul, sum_gradeProj]

/-- The right Dirac operator of an `l`-vector function through `∂⁻`, `∂⁺`. -/
private theorem smoothRightDirac_eq_of_grade {G : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {l : ℕ} (hG : ∀ y, G y ∈ euclideanGrade m l) (x : EuclideanPoint m) :
    smoothRightDirac G x =
      ((-1 : ℝ) ^ (l + 1)) • smoothDiracInner G x + ((-1 : ℝ) ^ l) • smoothDiracOuter G x := by
  rw [← smoothRightDiracInner_add_smoothRightDiracOuter, smoothDiracInner_eq_smoothRightDiracInner hG,
    smoothDiracOuter_eq_smoothRightDiracOuter hG, smul_smul, smul_smul, ← pow_add, ← pow_add,
    ← two_mul, ← two_mul, pow_mul, pow_mul, neg_one_sq, one_pow, one_pow, one_smul, one_smul]

/-- The grade bookkeeping of Proposition 2: if `aₗ` is an `(l − 1)`-vector `bₗ` an
`(l + 1)`-vector, `∑ₗ (aₗ + bₗ) = 0` and `∑ₗ ((−1)^{l+1}aₗ + (−1)ˡbₗ) = 0`, then all vanish. -/
private theorem eq_zero_of_inner_outer {s : ℕ} {a b : ℕ → EuclideanCliffordAlgebra m}
    (ha : ∀ l, a l ∈ euclideanGrade m (l - 1)) (hb : ∀ l, b l ∈ euclideanGrade m (l + 1))
    (hL : ∑ l ∈ Finset.range s, (a l + b l) = 0)
    (hR : ∑ l ∈ Finset.range s, (((-1 : ℝ) ^ (l + 1)) • a l + ((-1 : ℝ) ^ l) • b l) = 0) :
    ∀ l ∈ Finset.range s, a l = 0 ∧ b l = 0 := by
  have hP : ∑ l ∈ Finset.range s, (if Even l then (2 : ℝ) • b l else (2 : ℝ) • a l) = 0 := by
    rw [← add_zero (0 : EuclideanCliffordAlgebra m)]
    nth_rw 1 [← hL]; rw [← hR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases Nat.even_or_odd l with hl | hl
    · simp only [hl, ↓reduceIte]; rw [hl.neg_one_pow, (hl.add_one).neg_one_pow]; module
    · simp only [Nat.not_even_iff_odd.2 hl, ↓reduceIte]; rw [hl.neg_one_pow, (hl.add_one).neg_one_pow]; module
  have hM : ∑ l ∈ Finset.range s, (if Even l then (2 : ℝ) • a l else (2 : ℝ) • b l) = 0 := by
    rw [← sub_zero (0 : EuclideanCliffordAlgebra m)]
    nth_rw 1 [← hL]; rw [← hR, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases Nat.even_or_odd l with hl | hl
    · simp only [hl, ↓reduceIte]; rw [hl.neg_one_pow, (hl.add_one).neg_one_pow]; module
    · simp only [Nat.not_even_iff_odd.2 hl, ↓reduceIte]; rw [hl.neg_one_pow, (hl.add_one).neg_one_pow]; module
  have hgP : Set.InjOn (fun l => if Even l then l + 1 else l - 1) (Finset.range s : Set ℕ) := by
    intro x _ y _ hxy
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' x <;> obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' y <;>
      simp at hxy <;> omega
  have hgM : Set.InjOn (fun l => if Even l then l - 1 else l + 1) (Finset.range s : Set ℕ) := by
    intro x _ y _ hxy
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' x <;> obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' y <;>
      simp at hxy <;> omega
  have hP' := eq_zero_of_sum_eq_zero_of_injOn_grade hgP (fun l _ => by
    by_cases hl : Even l
    · simp only [hl, ↓reduceIte]; exact Submodule.smul_mem _ _ (hb l)
    · simp only [hl, ↓reduceIte]; exact Submodule.smul_mem _ _ (ha l)) hP
  have hM' := eq_zero_of_sum_eq_zero_of_injOn_grade hgM (fun l _ => by
    by_cases hl : Even l
    · simp only [hl, ↓reduceIte]; exact Submodule.smul_mem _ _ (ha l)
    · simp only [hl, ↓reduceIte]; exact Submodule.smul_mem _ _ (hb l)) hM
  have two : (2 : ℝ) ≠ 0 := two_ne_zero
  intro l hl
  have h1 := hP' l hl
  have h2 := hM' l hl
  by_cases he : Even l
  · simp only [he, ↓reduceIte] at h1 h2
    exact ⟨(smul_eq_zero.1 h2).resolve_left two, (smul_eq_zero.1 h1).resolve_left two⟩
  · simp only [he, ↓reduceIte] at h1 h2
    exact ⟨(smul_eq_zero.1 h1).resolve_left two, (smul_eq_zero.1 h2).resolve_left two⟩

private theorem gradeProj_eq_zero_of_lt {l : ℕ} (hl : m < l) (a : EuclideanCliffordAlgebra m) :
    gradeProj m l a = 0 := by
  apply (euclideanCliffordCoordinateEquiv m).injective
  funext A
  rw [coord_gradeProj, map_zero]
  have := A.card_le_univ
  simp only [Fintype.card_fin] at this
  split_ifs with h
  · omega
  · rfl

/-- **[PSS17b, Proposition 2], p. 5**, pointwise: for `F` differentiable at `x`,
`∂ₓF(x) = 0 = F∂ₓ(x)` if and only if `∂ₓ[F]ₗ(x) = 0` for every `l`. -/
theorem smoothDirac_eq_zero_and_smoothRightDirac_eq_zero_iff
    {F : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hF : DifferentiableAt ℝ (cliffordCoordinates F) x) :
    (smoothDirac F x = 0 ∧ smoothRightDirac F x = 0) ↔
      ∀ l, smoothDirac (fun y => gradeProj m l (F y)) x = 0 := by
  have hG : ∀ l y, gradeProj m l (F y) ∈ euclideanGrade m l := fun l y => gradeProj_mem l (F y)
  constructor
  · rintro ⟨hL, hR⟩
    rw [smoothDirac_eq_sum_gradeProj hF] at hL
    rw [smoothRightDirac_eq_sum_gradeProj hF] at hR
    simp only [← smoothDiracInner_add_smoothDiracOuter] at hL
    simp only [smoothRightDirac_eq_of_grade (hG _)] at hR
    have key := eq_zero_of_inner_outer (fun l => smoothDiracInner_mem_euclideanGrade (hG l) x)
      (fun l => smoothDiracOuter_mem_euclideanGrade (hG l) x)
      hL hR
    intro l
    by_cases hl : l < m + 1
    · obtain ⟨h1, h2⟩ := key l (Finset.mem_range.2 hl)
      rw [← smoothDiracInner_add_smoothDiracOuter, h1, h2, add_zero]
    · have h0 : (fun y => gradeProj m l (F y)) = fun _ => 0 :=
        funext fun y => gradeProj_eq_zero_of_lt (by omega) (F y)
      rw [h0]
      simp [smoothDirac, smoothPartial_const]
  · intro h
    refine ⟨?_, ?_⟩
    · rw [smoothDirac_eq_sum_gradeProj hF]
      exact Finset.sum_eq_zero fun l _ => h l
    · rw [smoothRightDirac_eq_sum_gradeProj hF]
      exact Finset.sum_eq_zero fun l _ =>
        ((smoothDirac_eq_zero_iff_smoothRightDirac_eq_zero (hG l) x).1).1 (h l)

private theorem cliffordSmoothAt_gradeProj {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hF : CliffordSmoothAt F x) (l : ℕ) :
    CliffordSmoothAt (fun y => gradeProj m l (F y)) x := by
  unfold CliffordSmoothAt at hF ⊢
  rw [cliffordCoordinates_comp_linearMap]
  exact (cliffordCoordinateMap (gradeProj m l)).contDiff.contDiffAt.comp x hF

/-- **[PSS17b, Proposition 2], p. 5**: `F` is two-sided monogenic in `Ω` if and only if each
`[F]ₗ` is left monogenic in `Ω`. -/
theorem smoothTwoSidedMonogenicOnNhd_iff_gradeProj
    {F : EuclideanPoint m → EuclideanCliffordAlgebra m} {Ω : Set (EuclideanPoint m)}
    (hF : ∀ x ∈ Ω, CliffordSmoothAt F x) :
    SmoothTwoSidedMonogenicOnNhd F Ω ↔
      ∀ l, SmoothMonogenicOnNhd (fun y => gradeProj m l (F y)) Ω := by
  have hd : ∀ x ∈ Ω, DifferentiableAt ℝ (cliffordCoordinates F) x := fun x hx =>
    (hF x hx).differentiableAt (by simp)
  constructor
  · intro h l x hx
    exact ⟨cliffordSmoothAt_gradeProj (hF x hx) l,
      (smoothDirac_eq_zero_and_smoothRightDirac_eq_zero_iff (hd x hx)).1 ⟨(h x hx).1.2, (h x hx).2⟩ l⟩
  · intro h x hx
    have := (smoothDirac_eq_zero_and_smoothRightDirac_eq_zero_iff (hd x hx)).2
      fun l => (h l x hx).2
    exact ⟨⟨hF x hx, this.1⟩, this.2⟩

/-- A function smooth on a connected open set whose coordinate derivatives vanish there is
constant there. -/
private theorem exists_eqOn_const_of_smoothPartial {Ω : Set (EuclideanPoint m)} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : ∀ x ∈ Ω, CliffordSmoothAt f x) (h : ∀ i, ∀ x ∈ Ω, smoothPartial i f x = 0) :
    ∃ c : EuclideanCliffordAlgebra m, ∀ x ∈ Ω, f x = c := by
  have hd : DifferentiableOn ℝ (cliffordCoordinates f) Ω := fun x hx =>
    ((hf x hx).differentiableAt (by simp)).differentiableWithinAt
  have hz : Set.EqOn (fderiv ℝ (cliffordCoordinates f)) 0 Ω := by
    intro z hz
    have hdz := hd.differentiableAt (hΩo.mem_nhds hz)
    ext1 v
    have hv : v = ∑ i, v i • standardBasisVector i := by
      funext j
      simp [standardBasisVector, Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, ← cliffordCoordinates_smoothPartial_apply i f z hdz, cliffordCoordinates_apply,
      h i z hz, map_zero, smul_zero]
  obtain ⟨a, ha⟩ := hΩo.exists_is_const_of_fderiv_eq_zero hΩc hd hz
  refine ⟨(euclideanCliffordCoordinateEquiv m).symm a, fun x hx => ?_⟩
  rw [← ha x hx, cliffordCoordinates_apply, LinearEquiv.symm_apply_apply]

/-- A scalar valued function with `∂ₓG(x) = 0` has vanishing partial derivatives at `x`:
`∂ₓG = ∑ⱼ (∂ⱼG) eⱼ`. -/
private theorem smoothPartial_eq_zero_of_grade_zero {G : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hG : ∀ y, G y ∈ euclideanGrade m 0) {x : EuclideanPoint m} (h : smoothDirac G x = 0) (i : Fin m) :
    smoothPartial i G x = 0 := by
  have hc : ∀ j, ∃ c : ℝ, smoothPartial j G x = c • (1 : EuclideanCliffordAlgebra m) := fun j => by
    have := smoothPartial_mem_euclideanGrade hG j x
    rw [euclideanGrade_zero, Submodule.mem_span_singleton] at this
    obtain ⟨c, hc⟩ := this
    exact ⟨c, hc.symm⟩
  choose c hc using hc
  have hv : ιₘ (∑ j, c j • standardBasisVector j) = 0 := by
    rw [← h]
    simp only [smoothDirac, smul_eq_mul, hc, map_sum, map_smul, mul_smul_comm, mul_one]
  have hv0 := cliffordι_injective (euclideanQuadraticForm m) (hv.trans (map_zero _).symm)
  have hci : c i = 0 := by
    have := congrFun hv0 i
    simpa [standardBasisVector, Finset.sum_apply, Pi.single_apply] using this
  rw [hc i, hci, zero_smul]

/-- **[PSS17b, Remark 1], p. 5**: the scalar part `[F]₀` of a two-sided monogenic function in a
connected open set is constant. -/
theorem exists_eqOn_const_gradeProj_zero {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hΩo : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hF : SmoothTwoSidedMonogenicOnNhd F Ω) :
    ∃ c : EuclideanCliffordAlgebra m, ∀ x ∈ Ω, gradeProj m 0 (F x) = c := by
  have hG := (smoothTwoSidedMonogenicOnNhd_iff_gradeProj fun x hx => (hF x hx).1.1).1 hF 0
  exact exists_eqOn_const_of_smoothPartial hΩo hΩc (fun x hx => (hG x hx).1)
    fun i x hx => smoothPartial_eq_zero_of_grade_zero (fun y => gradeProj_mem 0 _) (hG x hx).2 i

/-- **[PSS17b, Remark 1], p. 5**: the pseudoscalar part `[F]_m` of a two-sided monogenic function
in a connected open set is constant. -/
theorem exists_eqOn_const_gradeProj_top {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hΩo : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hF : SmoothTwoSidedMonogenicOnNhd F Ω) :
    ∃ c : EuclideanCliffordAlgebra m, ∀ x ∈ Ω, gradeProj m m (F x) = c := by
  have hG := (smoothTwoSidedMonogenicOnNhd_iff_gradeProj fun x hx => (hF x hx).1.1).1 hF m
  cases m with
  | zero => exact exists_eqOn_const_gradeProj_zero hΩo hΩc hF
  | succ k =>
    -- `[F]_m e_M` is scalar valued and monogenic
    have hS : ∀ x ∈ Ω, CliffordSmoothAt (fun y => gradeProj (k + 1) (k + 1) (F y) * pseudoscalar k) x :=
      fun x hx => by
        have h := (hG x hx).1
        unfold CliffordSmoothAt at h ⊢
        rw [show (fun y => gradeProj (k + 1) (k + 1) (F y) * pseudoscalar k) =
          fun y => LinearMap.mulRight ℝ (pseudoscalar k) (gradeProj (k + 1) (k + 1) (F y)) from rfl,
          cliffordCoordinates_comp_linearMap]
        exact (cliffordCoordinateMap _).contDiff.contDiffAt.comp x h
    have hgr : ∀ y, gradeProj (k + 1) (k + 1) (F y) * pseudoscalar k ∈ euclideanGrade (k + 1) 0 :=
      fun y => by simpa using mul_pseudoscalar_mem_euclideanGrade (gradeProj_mem (k + 1) (F y))
    obtain ⟨c, hc⟩ := exists_eqOn_const_of_smoothPartial hΩo hΩc hS fun i x hx =>
      smoothPartial_eq_zero_of_grade_zero hgr (by
        rw [smoothDirac_mul_const_apply (((hG x hx).1).differentiableAt (by simp)), (hG x hx).2,
          zero_mul]) i
    refine ⟨euclideanMonomialSign (Finset.univ : Finset (Fin (k + 1))) Finset.univ • (c * pseudoscalar k),
      fun x hx => ?_⟩
    have h1 := congrArg (· * pseudoscalar k) (hc x hx)
    simp only [mul_assoc, pseudoscalar_mul_self, mul_smul_comm, mul_one] at h1
    rw [← h1, smul_smul, euclideanMonomialSign_mul_self, one_smul]

end CliffordAnalysis

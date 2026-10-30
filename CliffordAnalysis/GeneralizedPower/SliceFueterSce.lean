/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.SliceMonogenic
public import CliffordAnalysis.Axial.FueterSceHolomorphic
public import CliffordAnalysis.CKSmooth.AxialUniquenessClifford

/-!
# The Fueter–Sce map on slice monogenic functions

[DDG23, p. 9]: "combining Theorems 2.6 and 3.3 yields the mapping property `τₘ : SM(Ω) → AM(Ω)`".
For odd `n = 2m + 1`, `τₙ = Δᵐ`, and for `f` slice monogenic on the axially symmetric slice domain
`Ω_D` (`GeneralizedPower/SliceMonogenic.lean`):

* `smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_of_isSliceMonogenicOn` — `Δᵐ f` is monogenic
  on `Ω_D`;
* `eqOn_smoothCKLaplacian_iterate_of_isSliceMonogenicOn` — `Δᵐ f = ∑_A (a_A + x b_A) e_A` there,
  axial with Clifford-valued coefficients.

The proof writes `f = ∑_A S_C[F_A] e_A` (Theorem 2.6), reads `S_C[F_A]` as the axial function
`a(x₀, |x|²) + x b(x₀, |x|²)` of `Axial/FueterSceHolomorphic.lean` (`sliceExtension_eq_smoothAxial`,
on `Ω_D = {x₀ + x : x₀ ± i|x| ∈ D}`, `axialSliceDomain_eq_axialDomain`), and applies Fueter–Sce for
intrinsic holomorphic functions to each `F_A`. On the way, `Δ (∑ᵢ Gᵢ cᵢ) = ∑ᵢ (Δ Gᵢ) cᵢ` on an open
set where the `Gᵢ` are smooth (`smoothCKLaplacian_sum_mul_const`), from mathlib's
`ContDiffAt.laplacian_add` and `ContDiffAt.laplacian_CLM_comp_left`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate Filter Topology Set
open scoped ContDiff
open Laplacian

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## The Laplacian of a sum of functions times constants -/

theorem laplacian_finset_sum {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (s : Finset ι)
    {g : ι → E → F} {x : E} (hg : ∀ i ∈ s, ContDiffAt ℝ 2 (g i) x) :
    Δ (fun y => ∑ i ∈ s, g i y) x = ∑ i ∈ s, Δ (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [InnerProductSpace.laplacian_const]
  | insert i s hi ih =>
    have hgi := hg i (Finset.mem_insert_self i s)
    have hgs : ∀ j ∈ s, ContDiffAt ℝ 2 (g j) x := fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hsum : ContDiffAt ℝ 2 (fun y => ∑ j ∈ s, g j y) x := ContDiffAt.sum hgs
    simp only [Finset.sum_insert hi]
    rw [show (fun y => g i y + ∑ j ∈ s, g j y) = g i + fun y => ∑ j ∈ s, g j y from rfl,
      hgi.laplacian_add hsum, ih hgs]

/-- `ckCoordinates (∂₀ G)` is smooth on an open set where `ckCoordinates G` is. -/
theorem contDiffOn_ckCoordinates_smoothCKTimeDerivative
    {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {U : Set (ℝ × EuclideanPoint n)}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ (ckCoordinates G) U) :
    ContDiffOn ℝ ∞ (ckCoordinates (smoothCKTimeDerivative G)) U := by
  have h : ContDiffOn ℝ ∞ (fun q => fderiv ℝ (ckCoordinates G) q ((1 : ℝ), (0 : EuclideanPoint n)))
      U := (hG.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  refine h.congr fun q hq => ?_
  exact euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative
    ((hG.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))

/-- `∂₀ (∑ᵢ Gᵢ cᵢ) = ∑ᵢ (∂₀ Gᵢ) cᵢ` near a point of an open set where the `Gᵢ` are smooth. -/
theorem smoothCKTimeDerivative_sum_mul_const_eventuallyEq {ι : Type*} (s : Finset ι)
    {G : ι → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (c : ι → EuclideanCliffordAlgebra n)
    {U : Set (ℝ × EuclideanPoint n)} (hU : IsOpen U)
    (hG : ∀ i ∈ s, ContDiffOn ℝ ∞ (ckCoordinates (G i)) U) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ U) :
    smoothCKTimeDerivative (fun q => ∑ i ∈ s, G i q * c i) =ᶠ[𝓝 p]
      fun q => ∑ i ∈ s, smoothCKTimeDerivative (G i) q * c i := by
  filter_upwards [hU.mem_nhds hp] with q hq
  exact smoothCKTimeDerivative_sum_mul_const s c fun i hi =>
    ((hG i hi).contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)

/-- The spatial Laplacian of a sum of functions times constants. -/
theorem smoothLaplacian_sum_mul_const {ι : Type*} (s : Finset ι)
    {g : ι → EuclideanPoint n → EuclideanCliffordAlgebra n} (c : ι → EuclideanCliffordAlgebra n)
    {x : EuclideanPoint n}
    (hg : ∀ i ∈ s, ContDiffAt ℝ 2 (cliffordCoordinatesL2 (g i)) ((euclideanSpaceEquiv n).symm x)) :
    smoothLaplacian (fun y => ∑ i ∈ s, g i y * c i) x = ∑ i ∈ s, smoothLaplacian (g i) x * c i := by
  set R : ι → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
    fun i => cliffordCoordinateMulRight (c i)
  have hcoord : cliffordCoordinatesL2 (fun y => ∑ i ∈ s, g i y * c i) =
      fun y => ∑ i ∈ s, R i (cliffordCoordinatesL2 (g i) y) := by
    funext y
    simp [R, cliffordCoordinateMulRight_apply, cliffordCoordinatesL2, cliffordCoordinates, map_sum]
  apply (𝔈).injective
  rw [smoothLaplacian, LinearEquiv.apply_symm_apply, hcoord,
    laplacian_finset_sum (g := fun i y => R i (cliffordCoordinatesL2 (g i) y)) s
      fun i hi => (R i).contDiff.contDiffAt.comp _ (hg i hi), map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show (fun y => R i (cliffordCoordinatesL2 (g i) y)) = (R i) ∘ cliffordCoordinatesL2 (g i)
    from rfl, (hg i hi).laplacian_CLM_comp_left]
  simp [R, cliffordCoordinateMulRight_apply, smoothLaplacian]

/-- **`Δ (∑ᵢ Gᵢ cᵢ) = ∑ᵢ (Δ Gᵢ) cᵢ`** at a point of an open set where the `Gᵢ` are smooth. -/
theorem smoothCKLaplacian_sum_mul_const {ι : Type*} (s : Finset ι)
    {G : ι → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (c : ι → EuclideanCliffordAlgebra n)
    {U : Set (ℝ × EuclideanPoint n)} (hU : IsOpen U)
    (hG : ∀ i ∈ s, ContDiffOn ℝ ∞ (ckCoordinates (G i)) U) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ U) :
    smoothCKLaplacian (fun q => ∑ i ∈ s, G i q * c i) p =
      ∑ i ∈ s, smoothCKLaplacian (G i) p * c i := by
  have ht : smoothCKTimeDerivative (smoothCKTimeDerivative fun q => ∑ i ∈ s, G i q * c i) p =
      ∑ i ∈ s, smoothCKTimeDerivative (smoothCKTimeDerivative (G i)) p * c i := by
    rw [smoothCKTimeDerivative_congr_of_eventuallyEq
      (smoothCKTimeDerivative_sum_mul_const_eventuallyEq s c hU hG hp)]
    exact smoothCKTimeDerivative_sum_mul_const s c fun i hi =>
      ((contDiffOn_ckCoordinates_smoothCKTimeDerivative hU (hG i hi)).contDiffAt
        (hU.mem_nhds hp)).differentiableAt (by simp)
  have hslice : ∀ i ∈ s, ContDiffAt ℝ 2 (cliffordCoordinatesL2 fun x => G i (p.1, x))
      ((euclideanSpaceEquiv n).symm p.2) := by
    intro i hi
    have hA : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin n) =>
        ((p.1, euclideanSpaceEquiv n y) : ℝ × EuclideanPoint n) :=
      contDiff_const.prodMk (euclideanSpaceEquiv n).contDiff
    have hpt : ((p.1, euclideanSpaceEquiv n ((euclideanSpaceEquiv n).symm p.2)) :
        ℝ × EuclideanPoint n) = p := by simp
    have h1 : ContDiffAt ℝ ∞ (ckCoordinates (G i))
        (p.1, euclideanSpaceEquiv n ((euclideanSpaceEquiv n).symm p.2)) := by
      rw [hpt]; exact (hG i hi).contDiffAt (hU.mem_nhds hp)
    exact (ContDiffAt.comp (g := ckCoordinates (G i))
      (f := fun y => ((p.1, euclideanSpaceEquiv n y) : ℝ × EuclideanPoint n)) _ h1
      hA.contDiffAt).of_le (by simp)
  rw [smoothCKLaplacian, ht, smoothLaplacian_sum_mul_const s c hslice, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smoothCKLaplacian, add_mul]

/-! ## The slice extension as an axial function -/

/-- With `D` symmetric under conjugation, `Ω_D` is the axially symmetric open set
`{x₀ + x : x₀ ± i|x| ∈ D}` of `Axial/FueterSceHolomorphic.lean`. -/
theorem axialSliceDomain_eq_axialDomain {D : Set ℂ} (hsymm : ∀ z ∈ D, conj z ∈ D) :
    axialSliceDomain D = axialDomain n (holDomain D) := by
  ext p
  have hw : holW (euclideanSqNorm p.2) = (euclideanNorm p.2 : ℂ) * I := by
    rw [holW, ite_eq_left_iff.2 ?_]
    · rfl
    · intro h; exact absurd (euclideanSqNorm_nonneg _) h
  have hc : (p.1 : ℂ) - (euclideanNorm p.2 : ℂ) * I = conj ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I) := by
    apply Complex.ext <;> simp
  simp only [axialSliceDomain, mem_ofPred_eq, axialDomain, holDomain, hw, hc]
  exact ⟨fun h => ⟨h, hsymm _ h⟩, fun h => h.1⟩

theorem isOpen_axialSliceDomain {D : Set ℂ} (hD : IsOpen D) (hsymm : ∀ z ∈ D, conj z ∈ D) :
    IsOpen (axialSliceDomain (n := n) D) := by
  rw [axialSliceDomain_eq_axialDomain hsymm]
  exact isOpen_axialDomain (isOpen_holDomain hD)

/-- On `Ω_D` the slice extension of an intrinsic `F` is the axial function
`a(x₀, |x|²) + x b(x₀, |x|²)` of `Axial/FueterSceHolomorphic.lean`. -/
theorem sliceExtension_eq_smoothAxial {F : ℂ → ℂ} {D : Set ℂ}
    (hF : ∀ z ∈ D, F (conj z) = conj (F z)) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ axialSliceDomain D) :
    sliceExtension F p = smoothAxial n (holA F) (holB F) p := by
  have hz : (p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I ∈ D := hp
  by_cases h0 : p.2 = 0
  · rw [smoothAxial_holA_holB_of_eq_zero F h0, show p = (p.1, 0) from Prod.ext rfl h0,
      sliceExtension_ofReal, Algebra.algebraMap_eq_smul_one]
  · rw [smoothAxial_holA_holB_of_ne h0 (hF _ hz), sliceExtension, Algebra.algebraMap_eq_smul_one,
      div_eq_mul_inv]
    rfl

/-! ## Fueter–Sce on slice monogenic functions -/

/-- The iterated Laplacians of `a(x₀, |x|²) + x b(x₀, |x|²)`, `F` holomorphic on `D`, are smooth on
`{x₀ + x : x₀ ± i|x| ∈ D}`. -/
theorem contDiffOn_ckCoordinates_smoothCKLaplacian_iterate_holomorphic {F : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hF : DifferentiableOn ℂ F D) (j : ℕ) :
    ContDiffOn ℝ ∞ (ckCoordinates (smoothCKLaplacian^[j] (smoothAxial n (holA F) (holB F))))
      (axialDomain n (holDomain D)) := by
  have hU := isOpen_holDomain hD
  obtain ⟨ha, hb⟩ := contDiffOn_holA_holB hD hF
  have heq := smoothCKLaplacian_iterate_smoothAxialMul_eqOn (n := n) hU ha hb smoothMonogenic_one
    smoothEuler_one j
  rw [smoothAxialMul_one, smoothAxialMul_one] at heq
  have hc' := contDiffOn_ckCoordinates_smoothAxial (n := n)
    (contDiffOn_axialRadialLaplacian_iterate_of_isOpen ha hU ((n : ℝ) + 2 * ((0 : ℕ) : ℝ)) j)
    (contDiffOn_axialRadialLaplacian_iterate_of_isOpen hb hU ((n : ℝ) + 2 * ((0 : ℕ) : ℝ) + 2) j)
  exact hc'.congr fun q hq => by simp only [ckCoordinates]; rw [← heq hq]

/-- **`Δʲ f = ∑_A Δʲ S_C[F_A] e_A`** on `Ω_D` for `f` slice monogenic, `S_C[F_A]` read as the
axial function `a(x₀, |x|²) + x b(x₀, |x|²)` of `F_A`. -/
theorem eqOn_smoothCKLaplacian_iterate_sum_sliceComponent {D : Set ℂ} (hD : IsOpen D)
    (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) (ω₀ : unitSphere n) (j : ℕ) :
    EqOn (smoothCKLaplacian^[j] f)
      (fun q => ∑ A, smoothCKLaplacian^[j] (smoothAxial n (holA (sliceComponent f ω₀ A))
        (holB (sliceComponent f ω₀ A))) q * euclideanCliffordBasis n A) (axialSliceDomain D) := by
  have hV : IsOpen (axialSliceDomain (n := n) D) := isOpen_axialSliceDomain hD hsymm
  have hVeq := axialSliceDomain_eq_axialDomain (n := n) hsymm
  have hFd : ∀ A, DifferentiableOn ℂ (sliceComponent f ω₀ A) D := fun A =>
    differentiableOn_sliceComponent hsymm hf ω₀ A
  induction j with
  | zero =>
    intro q hq
    simp only [Function.iterate_zero, id]
    rw [eq_sum_sliceExtension_sliceComponent hD hc hsymm hx₀ hf ω₀ hq]
    exact Finset.sum_congr rfl fun A _ => by
      rw [sliceExtension_eq_smoothAxial (fun z _ => sliceComponent_conj f ω₀ A z) hq]
  | succ j ih =>
    intro q hq
    rw [Function.iterate_succ_apply',
      smoothCKLaplacian_congr_of_eventuallyEq (ih.eventuallyEq_of_mem (hV.mem_nhds hq)),
      smoothCKLaplacian_sum_mul_const Finset.univ _ hV (fun A _ => by
        rw [hVeq]; exact contDiffOn_ckCoordinates_smoothCKLaplacian_iterate_holomorphic hD (hFd A) j)
        hq]
    exact Finset.sum_congr rfl fun A _ => by rw [Function.iterate_succ_apply']

/-- A unit vector of `ℝ^{2m+1}`. -/
def firstUnitVector (m : ℕ) : unitSphere (2 * m + 1) :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- **The Fueter–Sce map on slice monogenic functions** [DDG23, p. 8, Theorems 2.6 and 3.3],
odd `n = 2m + 1`: for `f` slice monogenic on the axially symmetric slice domain `Ω_D`,
`Δᵐ f` is monogenic on `Ω_D`, so `τₙ : SM(Ω_D) → M(Ω_D)`. -/
theorem smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_of_isSliceMonogenicOn (m : ℕ)
    {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ}
    (hx₀ : (x₀ : ℂ) ∈ D) {f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[m] f) (axialSliceDomain D) := by
  set ω₀ := firstUnitVector m
  set V : Set (ℝ × EuclideanPoint (2 * m + 1)) := axialSliceDomain D
  set b := euclideanCliffordBasis (2 * m + 1)
  have hV : IsOpen V := isOpen_axialSliceDomain hD hsymm
  have hVeq : V = axialDomain (2 * m + 1) (holDomain D) := axialSliceDomain_eq_axialDomain hsymm
  set F : Finset (Fin (2 * m + 1)) → ℂ → ℂ := fun A => sliceComponent f ω₀ A
  have hFd : ∀ A, DifferentiableOn ℂ (F A) D := fun A => differentiableOn_sliceComponent hsymm hf ω₀ A
  have hFi : ∀ A, ∀ z ∈ D, F A (conj z) = conj (F A z) := fun A z _ => sliceComponent_conj f ω₀ A z
  set G : Finset (Fin (2 * m + 1)) → ℝ × EuclideanPoint (2 * m + 1) →
      EuclideanCliffordAlgebra (2 * m + 1) :=
    fun A => smoothAxial (2 * m + 1) (holA (F A)) (holB (F A))
  have hGs : ∀ A, ContDiffOn ℝ ∞ (ckCoordinates (smoothCKLaplacian^[m] (G A))) V := fun A => by
    rw [hVeq]; exact contDiffOn_ckCoordinates_smoothCKLaplacian_iterate_holomorphic hD (hFd A) m
  have hmono : ∀ A, SmoothCKMonogenicOnNhd (smoothCKLaplacian^[m] (G A)) V := fun A => by
    rw [hVeq]
    exact smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphic m hD (hFd A) (hFi A)
  intro q hq
  have hev : smoothCKLaplacian^[m] f =ᶠ[𝓝 q] fun q => ∑ A, smoothCKLaplacian^[m] (G A) q * b A :=
    (eqOn_smoothCKLaplacian_iterate_sum_sliceComponent hD hc hsymm hx₀ hf ω₀ m)
      |>.eventuallyEq_of_mem (hV.mem_nhds hq)
  have hdiff : ∀ A ∈ (Finset.univ : Finset (Finset (Fin (2 * m + 1)))),
      DifferentiableAt ℝ (ckCoordinates (smoothCKLaplacian^[m] (G A))) q := fun A _ =>
    ((hGs A).contDiffAt (hV.mem_nhds hq)).differentiableAt (by simp)
  have hsmooth : ContDiffAt ℝ ∞
      (ckCoordinates fun q => ∑ A, smoothCKLaplacian^[m] (G A) q * b A) q := by
    have hcoord : ckCoordinates (fun q => ∑ A, smoothCKLaplacian^[m] (G A) q * b A) =
        fun q => ∑ A, cliffordCoordinateMulRight (b A)
          (ckCoordinates (smoothCKLaplacian^[m] (G A)) q) := by
      funext q
      simp [cliffordCoordinateMulRight_apply, ckCoordinates, map_sum]
    rw [hcoord]
    exact ContDiffAt.sum fun A _ => (cliffordCoordinateMulRight (b A)).contDiff.contDiffAt.comp q
      ((hGs A).contDiffAt (hV.mem_nhds hq))
  have hckev : ckCoordinates (smoothCKLaplacian^[m] f) =ᶠ[𝓝 q]
      ckCoordinates fun q => ∑ A, smoothCKLaplacian^[m] (G A) q * b A := by
    filter_upwards [hev] with q' hq'
    simp only [ckCoordinates, hq']
  refine ⟨hsmooth.congr_of_eventuallyEq hckev, ?_⟩
  rw [smoothCKDirac_congr_of_eventuallyEq hev, smoothCKDirac_sum_mul_const _ _ hdiff]
  exact Finset.sum_eq_zero fun A _ => by rw [(hmono A q hq).2, zero_mul]

/-- **`Δᵐ f` is axial** [DDG23, p. 8, `τₘ : SM(Ω) → AM(Ω)`], odd `n = 2m + 1`: on `Ω_D`,
`Δᵐ f = ∑_A (a_A(x₀, |x|²) + x b_A(x₀, |x|²)) e_A`, `a_A = 4ᵐ m! ∂_sᵐ a`, `b_A = 4ᵐ m! ∂_sᵐ b` for
the coefficients `a`, `b` of `F_A`; that is `A(x₀, |x|) + ω B(x₀, |x|)` with `A`, `B` valued in
`Cl_{0,n}`. -/
theorem eqOn_smoothCKLaplacian_iterate_of_isSliceMonogenicOn (m : ℕ)
    {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ}
    (hx₀ : (x₀ : ℂ) ∈ D) {f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) :
    EqOn (smoothCKLaplacian^[m] f) (fun q => ∑ A, smoothAxial (2 * m + 1)
      (fun r => 4 ^ m * m.factorial *
        axialRadialDeriv^[m] (holA (sliceComponent f (firstUnitVector m) A)) r)
      (fun r => 4 ^ m * m.factorial *
        axialRadialDeriv^[m] (holB (sliceComponent f (firstUnitVector m) A)) r) q *
        euclideanCliffordBasis (2 * m + 1) A) (axialSliceDomain D) := by
  intro q hq
  rw [eqOn_smoothCKLaplacian_iterate_sum_sliceComponent hD hc hsymm hx₀ hf (firstUnitVector m) m hq]
  have hq' : q ∈ axialDomain (2 * m + 1) (holDomain D) := by
    rwa [← axialSliceDomain_eq_axialDomain hsymm]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hFd := differentiableOn_sliceComponent hsymm hf (firstUnitVector m) A
  have hFi : ∀ z ∈ D, _ := fun z (_ : z ∈ D) => sliceComponent_conj f (firstUnitVector m) A z
  obtain ⟨ha, hb⟩ := contDiffOn_holA_holB hD hFd
  rw [smoothCKLaplacian_iterate_smoothAxial_eqOn_odd m (isOpen_holDomain hD) ha hb
    (fun r hr => (holA_holB_cauchyRiemann hD hFd hFi hr).1)
    (fun r hr => (holA_holB_cauchyRiemann hD hFd hFi hr).2) hq']

end CliffordAnalysis

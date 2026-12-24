/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.SlicePolyanalytic
public import CliffordAnalysis.FunctionTheory.FueterQuaternion

/-!
# The polyanalytic Fueter–Sce maps and the Clifford–Appell polyanalytic polynomials

[DDG23b, §7, Definitions 7.5–7.6, Theorems 7.8, 7.9, 7.13, Propositions 7.11, 7.15, pp. 27–31]. For
odd `n = 2m + 1` and `f` slice polyanalytic of order `M + 1` on an axially symmetric slice domain
`Ω_D`, with slice monogenic components `f = ∑_{k≤M} x̄ᵏ fₖ` (`slicePolyComponent`, unique by
Proposition 7.2 of `GeneralizedPower/SlicePolyanalytic.lean`):

* `polyFueterSceC` — **the first polyanalytic Fueter–Sce map** `C_{M+1}(f) = ∑ₖ x₀ᵏ Δᵐ fₖ`
  (Definition 7.5); it is polyanalytic monogenic of order `M + 1` with monogenic components
  `Δᵐ fₖ` (`isPolyanalyticMonogenicOn_polyFueterSceC`) and right linear
  (`eqOn_polyFueterSceC_mul_const`).
* `polyFueterSceTau` — **the second map** `τ_{M+1}(f) = Δᵐ Vᴹ f` (Definition 7.6), right linear
  off the axis (`eqOn_polyFueterSceTau_mul_const`).
* `smoothCKDirac_iterate_polyFueterSceC` — **Theorem 7.8**, `∂ᴹ C_{M+1}(f) = 2^{−M} τ_{M+1}(f)`
  on `Ω_D ∖ ℝ`: both sides are `M! Δᵐ f_M` (`eqOn_smoothCKDirac_iterate_sum_fst_pow_smul`,
  `eqOn_globalOperator_iterate_sum_ckParavectorConj_pow_mul`).
* **Theorem 7.9** on the monomials `x̄ᵏ xʲ`, `k ≤ M`: `C_{M+1}(x̄ᵏ xʲ) = x₀ᵏ Δᵐ xʲ`, which is `0`
  for `j < n − 1`, `x₀ᵏ 4ᵐ (−1)ᵐ Γ((n+1)/2)²` for `j = n − 1` and
  `Γ((n+1)/2)² 2^{n−1} (−1)ᵐ (n)_{j+1−n}/(j+1−n)! x₀ᵏ P_{j+1−n}` for `j ≥ n − 1`
  (`eqOn_polyFueterSceC_ckParavectorConj_pow_mul_ckParavector_pow_of_lt`, `_self`, `_of_le`),
  from the Fueter–Sce map on `xʲ` (`smoothCKLaplacian_iterate_pow_eq`, [DDG23b, Corollary 3.3]);
  **Remark 7.10**, `n = 3` (`…_three`).
* **Theorem 7.13**: `τ_{M+1}(x̄ᵏ xʲ) = 2ᴹ M! δ_{M,k} Δᵐ xʲ` off the axis, with the three cases
  (`polyFueterSceTau_ckParavectorConj_pow_mul_ckParavector_pow_of_lt`, `_self`, `_of_lt'`) and
  **Remark 7.14** for `n = 3`.
* `appellPolyanalytic` — **the Clifford–Appell polyanalytic polynomials** `A_{k,s} = x₀ᵏ P_s`
  ((7.6)), with the Appell-like property `∂̄ A_{k,s} = k A_{k−1,s} + 2s A_{k,s−1}`
  (`smoothCKConjugateDirac_appellPolyanalytic`, Proposition 7.11) and
  `∂ᴹ A_{k,j+1−n} = M! δ_{M,k} P_{j−n+1}` on `ℝ^{n+1}` (`smoothCKDirac_iterate_appellPolyanalytic`,
  Proposition 7.15), here directly from the Leibniz rule rather than through Theorems 7.8 and 7.13.

**(7.2) as printed is not the map.** The source rewrites `C_{M+1}(f)` as
`∑_{k=0}^{M} ∑_{s=0}^{M−k} (−1)ᵏ (−x₀)^{M−s}/(k! (M−k−s)!) ∂^{M−s} Δᵐ f`; this double sum collapses
to `Δᵐ f` for every `f` (`sum_printed_polyFueterSce_eq`), and for `M = 1`, `n = 3`, `f = x̄ x²` at
`x = 1` it is `12` while `C₂(f) = −4` (`polyFueterSceC_ne_printed`). Right linearity, which the
source reads off (7.2), holds by uniqueness of the components. Theorem 7.13 and Remark 7.14 hold at
every point off the axis, and Remark 7.14 needs no `j ≥ 2`.

The Laplacian and `V` keep smoothness on open sets (`contDiffOn_ckCoordinates_smoothCKLaplacian`,
`contDiffOn_ckCoordinates_globalOperator`), so they commute with right multiplication by
constants there.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate Filter Topology Set Finset

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## The Laplacian and the global operator on smooth functions -/

section Smooth

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- **`Δ_{n+1}` keeps smoothness** on open sets. -/
theorem contDiffOn_ckCoordinates_smoothCKLaplacian
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {U : Set (ℝ × EuclideanPoint n)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) (ckCoordinates F) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ckCoordinates (smoothCKLaplacian F)) U := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (ckCoordinates F)) U :=
    hF.fderiv_of_isOpen hU (by simp)
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ (ckCoordinates F))) U :=
    h1.fderiv_of_isOpen hU (by simp)
  have hev : ∀ v : ℝ × EuclideanPoint n, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q => fderiv ℝ (fderiv ℝ (ckCoordinates F)) q v v) U := fun v =>
    (h2.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  refine ((hev ((1 : ℝ), (0 : EuclideanPoint n))).add (ContDiffOn.sum (s := Finset.univ)
    fun j _ => hev ((0 : ℝ), standardBasisVector j))).congr fun q hq => ?_
  exact euclideanCliffordCoordinateEquiv_smoothCKLaplacian
    ((hF.contDiffAt (hU.mem_nhds hq)).of_le (by simp))

/-- The iterated Laplacians of a smooth function are smooth, on open sets. -/
theorem contDiffOn_ckCoordinates_smoothCKLaplacian_iterate
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {U : Set (ℝ × EuclideanPoint n)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) (ckCoordinates F) U) (i : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ckCoordinates (smoothCKLaplacian^[i] F)) U := by
  induction i with
  | zero => exact hF
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact contDiffOn_ckCoordinates_smoothCKLaplacian hU ih

/-- **`Δⁱ (F c) = (Δⁱ F) c`** on an open set where `F` is smooth. -/
theorem eqOn_smoothCKLaplacian_iterate_mul_const
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {U : Set (ℝ × EuclideanPoint n)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) (ckCoordinates F) U)
    (c : EuclideanCliffordAlgebra n) (i : ℕ) :
    EqOn (smoothCKLaplacian^[i] fun q => F q * c) (fun q => smoothCKLaplacian^[i] F q * c) U := by
  induction i with
  | zero => intro p _; rfl
  | succ i ih =>
    intro p hp
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      smoothCKLaplacian_congr_of_eventuallyEq (ih.eventuallyEq_of_mem (hU.mem_nhds hp))]
    simpa using smoothCKLaplacian_sum_mul_const {0} (G := fun _ => smoothCKLaplacian^[i] F)
      (fun _ => c) hU (fun _ _ => contDiffOn_ckCoordinates_smoothCKLaplacian_iterate hU hF i) hp

/-- `Δⁱ (r F) = r Δⁱ F`, `r` real, on an open set where `F` is smooth. -/
theorem eqOn_smoothCKLaplacian_iterate_const_smul
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {U : Set (ℝ × EuclideanPoint n)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) (ckCoordinates F) U) (r : ℝ) (i : ℕ) :
    EqOn (smoothCKLaplacian^[i] fun q => r • F q) (fun q => r • smoothCKLaplacian^[i] F q) U := by
  have hfun : (fun q => r • F q) = fun q => F q * algebraMap ℝ (EuclideanCliffordAlgebra n) r := by
    funext q
    rw [Algebra.smul_def, Algebra.commutes]
  intro p hp
  rw [hfun, eqOn_smoothCKLaplacian_iterate_mul_const hU hF _ i hp]
  beta_reduce
  rw [Algebra.smul_def, Algebra.commutes]

/-- `Δⁱ 0 = 0`. -/
theorem smoothCKLaplacian_iterate_zero (i : ℕ) :
    smoothCKLaplacian^[i] (fun _ : ℝ × EuclideanPoint n => (0 : EuclideanCliffordAlgebra n)) =
      fun _ => 0 := by
  have h : smoothCKLaplacian (fun _ : ℝ × EuclideanPoint n => (0 : EuclideanCliffordAlgebra n)) =
      fun _ => 0 := by
    funext p
    have := eqOn_smoothCKLaplacian_iterate_const_smul
      (F := fun _ => (1 : EuclideanCliffordAlgebra n))
      isOpen_univ contDiffOn_const 0 1 (mem_univ p)
    simpa using this
  exact Function.iterate_fixed h i

/-- `V (F c) = (V F) c` where `F` is differentiable. -/
theorem globalOperator_mul_const {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hF : DifferentiableAt ℝ (ckCoordinates F) p)
    (c : EuclideanCliffordAlgebra n) :
    globalOperator (fun q => F q * c) p = globalOperator F p * c := by
  set R := cliffordCoordMulRight (n := n) c
  have he : ckCoordinates (fun q => F q * c) = R ∘ ckCoordinates F := by
    funext q
    simp [R, cliffordCoordMulRight_eq, ckCoordinates]
  have hd : DifferentiableAt ℝ (ckCoordinates fun q => F q * c) p := by
    rw [he]
    exact R.differentiableAt.comp p hF
  have hfd : fderiv ℝ (ckCoordinates fun q => F q * c) p =
      R.comp (fderiv ℝ (ckCoordinates F) p) := by
    rw [he]
    exact (R.hasFDerivAt.comp p hF.hasFDerivAt).fderiv
  have hLR : ∀ a v, cliffordCoordMulLeft a (R v) = R (cliffordCoordMulLeft a v) := fun a v => by
    simp [R, cliffordCoordMulLeft_eq, cliffordCoordMulRight_eq, mul_assoc]
  apply (𝔈).injective
  rw [coord_globalOperator hd, hfd, show 𝔈 (globalOperator F p * c) = R (𝔈 (globalOperator F p))
    by simp [R, cliffordCoordMulRight_eq], coord_globalOperator hF]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, hLR, map_add, map_smul]

/-- The map `x ↦ (left multiplication by x)`, in coordinates. -/
private def leftMulVector (n : ℕ) :
    EuclideanPoint n →L[ℝ] (EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => cliffordCoordMulLeft (CliffordAlgebra.ι (euclideanQuadraticForm n) x)
      map_add' := fun x y => ContinuousLinearMap.ext fun e => by
        simp [cliffordCoordMulLeft_eq, add_mul]
      map_smul' := fun r x => ContinuousLinearMap.ext fun e => by
        simp [cliffordCoordMulLeft_eq] }

/-- **`V` keeps smoothness** on an open set off the axis. -/
theorem contDiffOn_ckCoordinates_globalOperator
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {W : Set (ℝ × EuclideanPoint n)}
    (hW : IsOpen W) (hW2 : ∀ p ∈ W, p.2 ≠ 0) (hF : ContDiffOn ℝ (⊤ : ℕ∞) (ckCoordinates F) W) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ckCoordinates (globalOperator F)) W := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (ckCoordinates F)) W :=
    hF.fderiv_of_isOpen hW (by simp)
  have hN : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × EuclideanPoint n => (euclideanNormSq q.2)⁻¹) W :=
    ((contDiff_euclideanNormSq.comp contDiff_snd).contDiffOn).inv fun q hq h =>
      hW2 q hq (euclideanNormSq_eq_zero_iff.1 h)
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × EuclideanPoint n => leftMulVector n q.2) W :=
    ((leftMulVector n).contDiff.comp contDiff_snd).contDiffOn
  have hv : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × EuclideanPoint n => fderiv ℝ (ckCoordinates F) q ((0 : ℝ), q.2)) W :=
    h1.clm_apply (contDiffOn_const.prodMk contDiffOn_snd)
  refine ((h1.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : EuclideanPoint n))))).add
    (hN.smul (hA.clm_apply hv))).congr fun q hq => ?_
  exact coord_globalOperator ((hF.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp))

/-- The iterates of `V` keep smoothness on an open set off the axis. -/
theorem contDiffOn_ckCoordinates_globalOperator_iterate
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {W : Set (ℝ × EuclideanPoint n)}
    (hW : IsOpen W) (hW2 : ∀ p ∈ W, p.2 ≠ 0) (hF : ContDiffOn ℝ (⊤ : ℕ∞) (ckCoordinates F) W)
    (i : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞) (ckCoordinates (globalOperator^[i] F)) W := by
  induction i with
  | zero => exact hF
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact contDiffOn_ckCoordinates_globalOperator hW hW2 ih

/-- `Vⁱ (F c) = (Vⁱ F) c` on an open set off the axis where `F` is smooth. -/
theorem eqOn_globalOperator_iterate_mul_const
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {W : Set (ℝ × EuclideanPoint n)}
    (hW : IsOpen W) (hW2 : ∀ p ∈ W, p.2 ≠ 0) (hF : ContDiffOn ℝ (⊤ : ℕ∞) (ckCoordinates F) W)
    (c : EuclideanCliffordAlgebra n) (i : ℕ) :
    EqOn (globalOperator^[i] fun q => F q * c) (fun q => globalOperator^[i] F q * c) W := by
  induction i with
  | zero => intro p _; rfl
  | succ i ih =>
    intro p hp
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      globalOperator_congr_of_eventuallyEq (ih.eventuallyEq_of_mem (hW.mem_nhds hp)),
      globalOperator_mul_const (((contDiffOn_ckCoordinates_globalOperator_iterate hW hW2 hF i
        ).contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp))]

/-- Slice monogenicity only sees the function on the (open) set. -/
theorem IsSliceMonogenicOn.congr {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω)
    {f g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : IsSliceMonogenicOn f Ω)
    (h : EqOn f g Ω) : IsSliceMonogenicOn g Ω := by
  intro η z hz
  refine (hf η z hz).congr_of_eventuallyEq ?_
  have hU : slicePoint η ⁻¹' Ω ∈ 𝓝 z :=
    (hΩ.preimage (contDiff_slicePoint η).continuous).mem_nhds hz
  filter_upwards [hU] with w hw
  simp only [sliceCoord, h hw]

/-- The zero function is slice monogenic. -/
theorem isSliceMonogenicOn_zero (Ω : Set (ℝ × EuclideanPoint n)) :
    IsSliceMonogenicOn (fun _ => (0 : EuclideanCliffordAlgebra n)) Ω := by
  intro η z _
  have h : sliceCoord (fun _ => (0 : EuclideanCliffordAlgebra n)) η = fun _ => 0 := by
    funext w
    simp [sliceCoord]
  rw [h]
  exact ⟨differentiableAt_const _, cauchyRiemannOp_const 0 z⟩

end Smooth

/-! ## The slice monogenic components -/

section Components

variable {n : ℕ}

/-- The slice monogenic components `f₀, …, f_M` of the polyanalytic decomposition
[DDG23b, Proposition 7.2, p. 27] of `f` on `Ω_D`, chosen once and for all (`0` if `f` has no such
decomposition); unique on `Ω_D` (`eqOn_slicePolyComponent`). -/
def slicePolyComponent (D : Set ℂ) (M : ℕ) (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (k : Fin (M + 1)) : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  open Classical in
  if h : ∃ fs : Fin (M + 1) → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      (∀ k, IsSliceMonogenicOn (fs k) (axialSliceDomain D)) ∧
        EqOn f (fun p => ∑ k : Fin (M + 1), ckParavectorConj p ^ (k : ℕ) * fs k p)
          (axialSliceDomain D)
  then h.choose k else fun _ => 0

/-- The chosen components are the components of any decomposition, on `Ω_D`. -/
theorem eqOn_slicePolyComponent (hn : n ≠ 0) {D : Set ℂ} (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) {M : ℕ} {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {fs : Fin (M + 1) → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hfs : ∀ k, IsSliceMonogenicOn (fs k) (axialSliceDomain D))
    (hf : EqOn f (fun p => ∑ k : Fin (M + 1), ckParavectorConj p ^ (k : ℕ) * fs k p)
      (axialSliceDomain D)) (k : Fin (M + 1)) :
    EqOn (slicePolyComponent D M f k) (fs k) (axialSliceDomain D) := by
  have h : ∃ fs : Fin (M + 1) → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      (∀ k, IsSliceMonogenicOn (fs k) (axialSliceDomain D)) ∧
        EqOn f (fun p => ∑ k : Fin (M + 1), ckParavectorConj p ^ (k : ℕ) * fs k p)
          (axialSliceDomain D) := ⟨fs, hfs, hf⟩
  have e : slicePolyComponent D M f k = h.choose k := by
    simp only [slicePolyComponent, h, ↓reduceDIte]
  rw [e]
  exact eqOn_of_sum_ckParavectorConj_pow_mul_eq hn hD hsymm h.choose_spec.1 hfs
    (fun p hp => (h.choose_spec.2 hp).symm.trans (hf hp)) k

/-- The chosen components of a slice polyanalytic function are slice monogenic. -/
theorem isSliceMonogenicOn_slicePolyComponent (hn : n ≠ 0) {D : Set ℂ} (hD : IsOpen D)
    (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    {M : ℕ} {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSlicePolyanalyticOn M f (axialSliceDomain D)) (k : Fin (M + 1)) :
    IsSliceMonogenicOn (slicePolyComponent D M f k) (axialSliceDomain D) := by
  obtain ⟨fs, hfs, hfe⟩ := (isSlicePolyanalyticOn_iff hn hD hc hsymm hx₀).1 hf
  exact (hfs k).congr (isOpen_axialSliceDomain hD hsymm)
    (eqOn_slicePolyComponent hn hD hsymm hfs hfe k).symm

end Components

/-! ## The polyanalytic Fueter–Sce maps, `n = 2m + 1` -/

section Maps

variable {m : ℕ}

/-- **The first polyanalytic Fueter–Sce map** [DDG23b, Definition 7.5, p. 27], `n = 2m + 1`:
`C_{M+1}(f) = ∑_{k≤M} x₀ᵏ Δ^{(n−1)/2} fₖ` for the slice monogenic components `fₖ` of `f`. -/
def polyFueterSceC (D : Set ℂ) (M m : ℕ)
    (f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)) :
    ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1) :=
  fun p => ∑ k : Fin (M + 1), p.1 ^ (k : ℕ) • smoothCKLaplacian^[m] (slicePolyComponent D M f k) p

/-- **The second polyanalytic Fueter–Sce map** [DDG23b, Definition 7.6, p. 28], `n = 2m + 1`:
`τ_{M+1}(f) = Δ^{(n−1)/2} Vᴹ f`. -/
def polyFueterSceTau (M m : ℕ)
    (f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)) :
    ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1) :=
  smoothCKLaplacian^[m] (globalOperator^[M] f)

variable {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D)
  {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
include hD hc hsymm hx₀

/-- **`C_{M+1}` maps into the polyanalytic monogenic functions** [DDG23b, Definition 7.5, p. 27]:
for `f` slice polyanalytic of order `M + 1` on `Ω_D`, the components `Δᵐ fₖ` are monogenic and
`C_{M+1}(f)` is polyanalytic monogenic of order `M + 1` there. -/
theorem isPolyanalyticMonogenicOn_polyFueterSceC {M : ℕ}
    {f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hf : IsSlicePolyanalyticOn M f (axialSliceDomain D)) :
    (∀ k, SmoothCKMonogenicOnNhd (smoothCKLaplacian^[m] (slicePolyComponent D M f k))
      (axialSliceDomain D)) ∧
      IsPolyanalyticMonogenicOn (M + 1) (polyFueterSceC D M m f) (axialSliceDomain D) := by
  have hk : ∀ k, SmoothCKMonogenicOnNhd (smoothCKLaplacian^[m] (slicePolyComponent D M f k))
      (axialSliceDomain D) := fun k =>
    smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_of_isSliceMonogenicOn m hD hc hsymm hx₀
      (isSliceMonogenicOn_slicePolyComponent (by omega) hD hc hsymm hx₀ hf k)
  exact ⟨hk, (isPolyanalyticMonogenicOn_iff (isOpen_axialSliceDomain hD hsymm)).2
    ⟨_, hk, fun p _ => rfl⟩⟩

omit hc hx₀ in
/-- `C_{M+1}` through any decomposition `f = ∑_{k≤M} x̄ᵏ fₖ` on `Ω_D`. -/
theorem eqOn_polyFueterSceC {M : ℕ}
    {f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    {fs : Fin (M + 1) → ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hfs : ∀ k, IsSliceMonogenicOn (fs k) (axialSliceDomain D))
    (hf : EqOn f (fun p => ∑ k : Fin (M + 1), ckParavectorConj p ^ (k : ℕ) * fs k p)
      (axialSliceDomain D)) :
    EqOn (polyFueterSceC D M m f)
      (fun p => ∑ k : Fin (M + 1), p.1 ^ (k : ℕ) • smoothCKLaplacian^[m] (fs k) p)
      (axialSliceDomain D) := by
  intro p hp
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eqOn_iterate_of_eventuallyEq (T := smoothCKLaplacian)
    (fun F G p h => smoothCKLaplacian_congr_of_eventuallyEq h) (isOpen_axialSliceDomain hD hsymm)
    (eqOn_slicePolyComponent (by omega) hD hsymm hfs hf k) m hp]

/-- **`C_{M+1}` is right linear** [DDG23b, (7.2), p. 27]: `C_{M+1}(f c) = C_{M+1}(f) c` on `Ω_D`. -/
theorem eqOn_polyFueterSceC_mul_const {M : ℕ}
    {f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hf : IsSlicePolyanalyticOn M f (axialSliceDomain D))
    (c : EuclideanCliffordAlgebra (2 * m + 1)) :
    EqOn (polyFueterSceC D M m fun q => f q * c) (fun p => polyFueterSceC D M m f p * c)
      (axialSliceDomain D) := by
  obtain ⟨fs, hfs, hfe⟩ := (isSlicePolyanalyticOn_iff (by omega) hD hc hsymm hx₀).1 hf
  have hΩ := isOpen_axialSliceDomain (n := 2 * m + 1) hD hsymm
  have hgs : ∀ k, IsSliceMonogenicOn (fun q => fs k q * c) (axialSliceDomain D) := by
    intro k η z hz
    have h := (hfs k η z hz).comp_clm (L := cliffordCoordMulRight c) fun e => by
      simp [cliffordCoordMulLeft_eq, cliffordCoordMulRight_eq, mul_assoc]
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp [sliceCoord, cliffordCoordMulRight_eq]
  have hge : EqOn (fun q => f q * c)
      (fun p => ∑ k : Fin (M + 1), ckParavectorConj p ^ (k : ℕ) * (fs k p * c))
      (axialSliceDomain D) := fun p hp => by
    simp only [hfe hp, Finset.sum_mul, mul_assoc]
  have hsm : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (ckCoordinates (fs k)) (axialSliceDomain D) := fun k =>
    contDiffOn_ckCoordinates_of_isSliceMonogenicOn hD hc hsymm hx₀ (hfs k) (firstUnitVector m)
  intro p hp
  rw [eqOn_polyFueterSceC hD hsymm hgs hge hp]
  beta_reduce
  rw [eqOn_polyFueterSceC hD hsymm hfs hfe hp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eqOn_smoothCKLaplacian_iterate_mul_const hΩ (hsm k) c m hp, smul_mul_assoc]

omit hD hc hsymm hx₀ in
/-- **`τ_{M+1}` is right linear** [DDG23b, p. 28]: `τ_{M+1}(f c) = τ_{M+1}(f) c` off the axis, for
`f` smooth on an open `Ω`. -/
theorem eqOn_polyFueterSceTau_mul_const {M : ℕ} {Ω : Set (ℝ × EuclideanPoint (2 * m + 1))}
    (hΩ : IsOpen Ω)
    {f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (ckCoordinates f) Ω) (c : EuclideanCliffordAlgebra (2 * m + 1)) :
    EqOn (polyFueterSceTau M m fun q => f q * c) (fun p => polyFueterSceTau M m f p * c)
      (Ω ∩ {p | p.2 ≠ 0}) := by
  have hW : IsOpen (Ω ∩ {p : ℝ × EuclideanPoint (2 * m + 1) | p.2 ≠ 0}) :=
    hΩ.inter (isOpen_ne_fun continuous_snd continuous_const)
  have hW2 : ∀ p ∈ Ω ∩ {p : ℝ × EuclideanPoint (2 * m + 1) | p.2 ≠ 0}, p.2 ≠ 0 := fun p hp => hp.2
  have hfW := hf.mono (inter_subset_left (t := {p : ℝ × EuclideanPoint (2 * m + 1) | p.2 ≠ 0}))
  intro p hp
  rw [polyFueterSceTau, polyFueterSceTau, eqOn_iterate_of_eventuallyEq (T := smoothCKLaplacian)
    (fun F G p h => smoothCKLaplacian_congr_of_eventuallyEq h) hW
    (eqOn_globalOperator_iterate_mul_const hW hW2 hfW c M) m hp,
    eqOn_smoothCKLaplacian_iterate_mul_const hW
      (contDiffOn_ckCoordinates_globalOperator_iterate hW hW2 hfW M) c m hp]

/-- **The two polyanalytic Fueter–Sce maps** [DDG23b, Theorem 7.8, p. 28, citing its
[10, Theorem 3.13]]: for `f` slice polyanalytic of order `M + 1` on `Ω_D`,
`∂ᴹ C_{M+1}(f) = 2^{−M} τ_{M+1}(f)` on `Ω_D ∖ ℝ`, `∂ = ∂₀ + D`. -/
theorem smoothCKDirac_iterate_polyFueterSceC {M : ℕ}
    {f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hf : IsSlicePolyanalyticOn M f (axialSliceDomain D)) {p : ℝ × EuclideanPoint (2 * m + 1)}
    (hp : p ∈ axialSliceDomain D) (hp2 : p.2 ≠ 0) :
    smoothCKDirac^[M] (polyFueterSceC D M m f) p = (1 / 2 ^ M : ℝ) • polyFueterSceTau M m f p := by
  obtain ⟨fs, hfs, hfe⟩ := (isSlicePolyanalyticOn_iff (by omega) hD hc hsymm hx₀).1 hf
  have hΩ := isOpen_axialSliceDomain (n := 2 * m + 1) hD hsymm
  have hW : IsOpen (axialSliceDomain D ∩ {p : ℝ × EuclideanPoint (2 * m + 1) | p.2 ≠ 0}) :=
    hΩ.inter (isOpen_ne_fun continuous_snd continuous_const)
  have hpW : p ∈ axialSliceDomain D ∩ {p : ℝ × EuclideanPoint (2 * m + 1) | p.2 ≠ 0} := ⟨hp, hp2⟩
  have hsm : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (ckCoordinates (fs k)) (axialSliceDomain D) := fun k =>
    contDiffOn_ckCoordinates_of_isSliceMonogenicOn hD hc hsymm hx₀ (hfs k) (firstUnitVector m)
  set G : ℕ → ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1) :=
    fun k => smoothCKLaplacian^[m] (finExtend (slicePolyComponent D M f) k)
  have hC : polyFueterSceC D M m f = fun q => ∑ k ∈ range (M + 1), q.1 ^ k • G k q := by
    funext q
    rw [polyFueterSceC, ← Fin.sum_univ_eq_sum_range (fun k => q.1 ^ k • G k q)]
    simp only [G, finExtend_of_lt _ (Fin.is_lt _), Fin.eta]
  have hG : ∀ k ∈ range (M + 1), SmoothCKMonogenicOnNhd (G k) (axialSliceDomain D) := by
    intro k hk
    simp only [G, finExtend_of_lt _ (Finset.mem_range.1 hk)]
    exact (isPolyanalyticMonogenicOn_polyFueterSceC hD hc hsymm hx₀ hf).1 _
  -- the left side: `∂ᴹ C_{M+1}(f) = M! Δᵐ f_M`
  have hL : smoothCKDirac^[M] (polyFueterSceC D M m f) p =
      (M.factorial : ℝ) • smoothCKLaplacian^[m] (fs (Fin.last M)) p := by
    rw [hC, eqOn_smoothCKDirac_iterate_sum_fst_pow_smul hΩ _ hG M hp]
    beta_reduce
    rw [Finset.sum_range_succ,
      Finset.sum_eq_zero fun k hk => by
        rw [Nat.descFactorial_eq_zero_iff_lt.2 (Finset.mem_range.1 hk), Nat.cast_zero, zero_smul],
      zero_add, Nat.descFactorial_self, Nat.sub_self, pow_zero, one_smul]
    simp only [G, finExtend_of_lt _ (Nat.lt_succ_self M)]
    rw [eqOn_iterate_of_eventuallyEq (T := smoothCKLaplacian)
      (fun F G p h => smoothCKLaplacian_congr_of_eventuallyEq h) hΩ
      (eqOn_slicePolyComponent (by omega) hD hsymm hfs hfe _) m hp]
    rfl
  -- the right side: `Vᴹ f = 2ᴹ M! f_M` off the axis
  have hV : EqOn (globalOperator^[M] f)
      (fun q => ((2 ^ M * M.factorial : ℕ) : ℝ) • fs (Fin.last M) q)
      (axialSliceDomain D ∩ {p : ℝ × EuclideanPoint (2 * m + 1) | p.2 ≠ 0}) := fun q hq => by
    rw [eqOn_iterate_of_eventuallyEq (T := globalOperator)
      (fun F G p h => globalOperator_congr_of_eventuallyEq h) hΩ hfe M hq.1]
    exact eqOn_globalOperator_iterate_sum_ckParavectorConj_pow_mul hD hc hsymm hx₀ hfs hq
  rw [hL, polyFueterSceTau, eqOn_iterate_of_eventuallyEq (T := smoothCKLaplacian)
    (fun F G p h => smoothCKLaplacian_congr_of_eventuallyEq h) hW hV m hpW,
    eqOn_smoothCKLaplacian_iterate_const_smul hΩ (hsm _) _ m hp, smul_smul]
  congr 1
  push_cast
  field_simp

end Maps

/-! ## The action on the monomials `x̄ᵏ xʲ` -/

section Monomials

variable {m : ℕ}

/-- `Δᵐ xʲ = γ_m ∏_{i<2m}(j − i) Q_{j−2m}` on `ℝ^{n+1}`, `n = 2m + 1`. -/
private theorem smoothCKLaplacian_iterate_ckParavector_pow (m j : ℕ) :
    smoothCKLaplacian^[m] (fun q : ℝ × EuclideanPoint (2 * m + 1) => ckParavector q ^ j) =
      fun p => (fueterSceConst m * ∏ i ∈ range (2 * m), ((j : ℝ) - i)) •
        ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (j - 2 * m)) p := by
  rw [ckParavector_pow_eq_smoothAxial]
  exact smoothCKLaplacian_iterate_pow_eq m j

/-- `(n)_s = (2m + s)!/(2m)!` for `n = 2m + 1`. -/
private theorem ascPochhammer_eval_two_mul_add_one (m s : ℕ) :
    (ascPochhammer ℝ s).eval (((2 * m + 1 : ℕ) : ℕ) : ℝ) =
      ((2 * m + s).factorial : ℝ) / ((2 * m).factorial : ℝ) := by
  rw [← ascPochhammer_eval_cast, ascPochhammer_nat_eq_ascFactorial,
    ← Nat.factorial_mul_ascFactorial (2 * m) s]
  push_cast
  field_simp

/-- The constant of [DDG23b, Corollary 3.3]: `γ_m (2m + s)!/s! = Γ((n+1)/2)² 2^{n−1} (−1)^{(n−1)/2}
(n)_s/s!`, `n = 2m + 1`. -/
private theorem fueterSceConst_mul_factorial_div (m s : ℕ) :
    fueterSceConst m * (((2 * m + s).factorial : ℝ) / (s.factorial : ℝ)) =
      Real.Gamma ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2) ^ 2 * 2 ^ (2 * m) * (-1) ^ m *
        ((ascPochhammer ℝ s).eval ((2 * m + 1 : ℕ) : ℝ) / (s.factorial : ℝ)) := by
  rw [fueterSceConst_eq_Gamma, ascPochhammer_eval_two_mul_add_one]
  field_simp

variable {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D)
  {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
include hD hsymm

/-- `C_{M+1}(x̄ᵏ xʲ) = x₀ᵏ Δᵐ xʲ` [DDG23b, proof of Theorem 7.9, p. 29], `k ≤ M`. -/
theorem eqOn_polyFueterSceC_ckParavectorConj_pow_mul_ckParavector_pow {M k : ℕ} (hk : k ≤ M)
    (j : ℕ) :
    EqOn (polyFueterSceC D M m fun q => ckParavectorConj q ^ k * ckParavector q ^ j)
      (fun p => p.1 ^ k • smoothCKLaplacian^[m] (fun q => ckParavector q ^ j) p)
      (axialSliceDomain D) := by
  set fs : Fin (M + 1) → ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1) :=
    fun k' => if (k' : ℕ) = k then fun q => ckParavector q ^ j else fun _ => 0
  have hfs : ∀ k', IsSliceMonogenicOn (fs k') (axialSliceDomain D) := fun k' => by
    simp only [fs]
    split_ifs
    · exact isSliceMonogenicOn_ckParavector_pow j _
    · exact isSliceMonogenicOn_zero _
  have hk' : k < M + 1 := Nat.lt_succ_of_le hk
  have hfe : EqOn (fun q => ckParavectorConj q ^ k * ckParavector q ^ j)
      (fun p => ∑ k' : Fin (M + 1), ckParavectorConj p ^ (k' : ℕ) * fs k' p)
      (axialSliceDomain D) := fun p _ => by
    beta_reduce
    rw [Finset.sum_eq_single ⟨k, hk'⟩ (fun b _ hb => by
      simp [fs, show (b : ℕ) ≠ k from fun h => hb (Fin.ext h)]) (by simp)]
    simp [fs]
  intro p hp
  rw [eqOn_polyFueterSceC hD hsymm hfs hfe hp]
  beta_reduce
  rw [Finset.sum_eq_single ⟨k, hk'⟩ (fun b _ hb => by
    simp [fs, show (b : ℕ) ≠ k from fun h => hb (Fin.ext h), smoothCKLaplacian_iterate_zero])
    (by simp)]
  simp [fs]

/-- **The first polyanalytic Fueter–Sce map on `x̄ᵏ xʲ`, `j < n − 1`** [DDG23b, Theorem 7.9,
p. 29], `n = 2m + 1`, `k ≤ M`: `C_{M+1}(x̄ᵏ xʲ) = 0`. -/
theorem eqOn_polyFueterSceC_ckParavectorConj_pow_mul_ckParavector_pow_of_lt {M k j : ℕ}
    (hk : k ≤ M) (hj : j < 2 * m) :
    EqOn (polyFueterSceC D M m fun q => ckParavectorConj q ^ k * ckParavector q ^ j) 0
      (axialSliceDomain D) := by
  intro p hp
  rw [eqOn_polyFueterSceC_ckParavectorConj_pow_mul_ckParavector_pow hD hsymm hk j hp,
    smoothCKLaplacian_iterate_ckParavector_pow]
  beta_reduce
  rw [Finset.prod_eq_zero (Finset.mem_range.2 hj) (sub_self _)]
  simp

/-- **The first polyanalytic Fueter–Sce map on `x̄ᵏ x^{n−1}`** [DDG23b, Theorem 7.9, p. 29],
`n = 2m + 1`, `k ≤ M`: `C_{M+1}(x̄ᵏ x^{n−1}) = x₀ᵏ 4^{(n−1)/2} (−1)^{(n−1)/2} Γ((n+1)/2)²`. -/
theorem eqOn_polyFueterSceC_ckParavectorConj_pow_mul_ckParavector_pow_self {M k : ℕ}
    (hk : k ≤ M) :
    EqOn (polyFueterSceC D M m fun q => ckParavectorConj q ^ k * ckParavector q ^ (2 * m))
      (fun p => (p.1 ^ k * 4 ^ m * (-1) ^ m * Real.Gamma ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2) ^ 2) •
        (1 : EuclideanCliffordAlgebra (2 * m + 1))) (axialSliceDomain D) := by
  intro p hp
  have h := fueterSceConst_mul_factorial_div m 0
  simp only [add_zero, Nat.factorial_zero, Nat.cast_one, div_one, ascPochhammer_zero,
    Polynomial.eval_one] at h
  rw [eqOn_polyFueterSceC_ckParavectorConj_pow_mul_ckParavector_pow hD hsymm hk _ hp]
  rw [show (fun q : ℝ × EuclideanPoint (2 * m + 1) => ckParavector q ^ (2 * m)) =
    smoothAxial (2 * m + 1) (holA fun z => z ^ (2 * m + 0)) (holB fun z => z ^ (2 * m + 0)) from
      funext fun q => (smoothAxial_holA_holB_pow (2 * m + 0) q).symm,
    smoothCKLaplacian_iterate_pow_add_eq]
  beta_reduce
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, Nat.add_zero]
  rw [show ckAppellPolynomial (2 * m + 1) 0 = 1 by
    simp [ckAppellPolynomial, ckAxialSum, appellCoeff, appellDenominator,
      ckAxialMonomial_zero_zero],
    map_one, Pi.one_apply, smul_smul, h, show (4 : ℝ) ^ m = 2 ^ (2 * m) by rw [pow_mul]; norm_num]
  congr 1
  ring

/-- **The first polyanalytic Fueter–Sce map on `x̄ᵏ xʲ`, `j ≥ n − 1`** [DDG23b, Theorem 7.9,
p. 29], `n = 2m + 1`, `k ≤ M`: `C_{M+1}(x̄ᵏ xʲ) = Γ((n+1)/2)² 2^{n−1} (−1)^{(n−1)/2}
(n)_{j+1−n}/(j+1−n)! x₀ᵏ P_{j+1−n}(x)`, `(n)_s` the Pochhammer symbol and `P_s` the
Clifford–Appell polynomial. -/
theorem eqOn_polyFueterSceC_ckParavectorConj_pow_mul_ckParavector_pow_of_le {M k j : ℕ}
    (hk : k ≤ M) (hj : 2 * m ≤ j) :
    EqOn (polyFueterSceC D M m fun q => ckParavectorConj q ^ k * ckParavector q ^ j)
      (fun p => (Real.Gamma ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2) ^ 2 * 2 ^ (2 * m) * (-1) ^ m *
        ((ascPochhammer ℝ (j + 1 - (2 * m + 1))).eval ((2 * m + 1 : ℕ) : ℝ) /
          ((j + 1 - (2 * m + 1)).factorial : ℝ)) * p.1 ^ k) •
        ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (j + 1 - (2 * m + 1))) p)
      (axialSliceDomain D) := by
  intro p hp
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [eqOn_polyFueterSceC_ckParavectorConj_pow_mul_ckParavector_pow hD hsymm hk _ hp,
    show (fun q : ℝ × EuclideanPoint (2 * m + 1) => ckParavector q ^ (2 * m + s)) =
      smoothAxial (2 * m + 1) (holA fun z => z ^ (2 * m + s)) (holB fun z => z ^ (2 * m + s)) from
        funext fun q => (smoothAxial_holA_holB_pow _ q).symm, smoothCKLaplacian_iterate_pow_add_eq,
    show 2 * m + s + 1 - (2 * m + 1) = s by omega]
  beta_reduce
  rw [smul_smul, fueterSceConst_mul_factorial_div]
  congr 1
  ring

/-- **Remark 7.10** [DDG23b, p. 29], `n = 3`, `j ≥ 2`, `k ≤ M`: `C_{M+1}(q̄ᵏ qʲ) =
−2j(j − 1) x₀ᵏ P³_{j−2}(q)`, the quaternionic result of the source's [27, Theorem 3.3]. -/
theorem eqOn_polyFueterSceC_ckParavectorConj_pow_mul_ckParavector_pow_three {M k j : ℕ}
    (hk : k ≤ M) :
    EqOn (polyFueterSceC D M 1 fun q => ckParavectorConj q ^ k * ckParavector q ^ j)
      (fun p => (-2 * j * ((j : ℝ) - 1) * p.1 ^ k) •
        ckRealize (2 * 1 + 1) (ckAppellPolynomial (2 * 1 + 1) (j - 2)) p) (axialSliceDomain D) := by
  intro p hp
  rw [eqOn_polyFueterSceC_ckParavectorConj_pow_mul_ckParavector_pow hD hsymm hk j hp,
    smoothCKLaplacian_iterate_ckParavector_pow]
  beta_reduce
  rw [smul_smul]
  have h1 : fueterSceConst 1 = -2 := by
    rw [fueterSceConst_eq]
    norm_num [Nat.factorial]
  congr 1
  simp only [h1, Finset.prod_range_succ, Finset.prod_range_zero]
  push_cast
  ring

omit hD hsymm

include hD hc hsymm hx₀ in
/-- **`x̄ᵏ xʲ` is slice polyanalytic of order `M + 1`** on `Ω_D` for `k ≤ M` [DDG23b, (7.4),
p. 28]. -/
theorem isSlicePolyanalyticOn_ckParavectorConj_pow_mul_ckParavector_pow {M k : ℕ} (hk : k ≤ M)
    (j : ℕ) :
    IsSlicePolyanalyticOn M
      (fun q : ℝ × EuclideanPoint (2 * m + 1) => ckParavectorConj q ^ k * ckParavector q ^ j)
      (axialSliceDomain D) := by
  refine (isSlicePolyanalyticOn_iff (by omega) hD hc hsymm hx₀).2
    ⟨fun k' => if (k' : ℕ) = k then fun q => ckParavector q ^ j else fun _ => 0, fun k' => ?_,
      fun p _ => ?_⟩
  · dsimp only
    split_ifs
    · exact isSliceMonogenicOn_ckParavector_pow j _
    · exact isSliceMonogenicOn_zero _
  · beta_reduce
    rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le hk⟩ (fun b _ hb => by
      simp [show (b : ℕ) ≠ k from fun h => hb (Fin.ext h)]) (by simp)]
    simp

/-- `τ_{M+1}(x̄ᵏ xʲ) = 2ᴹ M! δ_{M,k} Δᵐ xʲ` off the axis [DDG23b, proof of Theorem 7.13, p. 30],
`k ≤ M`. -/
theorem polyFueterSceTau_ckParavectorConj_pow_mul_ckParavector_pow {M k : ℕ} (hk : k ≤ M)
    (j : ℕ) {p : ℝ × EuclideanPoint (2 * m + 1)} (hp2 : p.2 ≠ 0) :
    polyFueterSceTau M m (fun q => ckParavectorConj q ^ k * ckParavector q ^ j) p =
      if k = M then ((2 ^ M * M.factorial : ℕ) : ℝ) •
        smoothCKLaplacian^[m] (fun q => ckParavector q ^ j) p else 0 := by
  have hW : IsOpen {p : ℝ × EuclideanPoint (2 * m + 1) | p.2 ≠ 0} :=
    isOpen_ne_fun continuous_snd continuous_const
  rw [polyFueterSceTau, eqOn_iterate_of_eventuallyEq (T := smoothCKLaplacian)
    (fun F G p h => smoothCKLaplacian_congr_of_eventuallyEq h) hW
    (eqOn_globalOperator_iterate_ckParavectorConj_pow_mul_ckParavector_pow hk j) m hp2]
  split_ifs with hkM
  · exact eqOn_smoothCKLaplacian_iterate_const_smul isOpen_univ
      (contDiff_ckCoordinates_ckParavector_pow j).contDiffOn _ m (mem_univ p)
  · rw [smoothCKLaplacian_iterate_zero]

/-- **The second polyanalytic Fueter–Sce map on `x̄ᵏ xʲ`, `j < n − 1`** [DDG23b, Theorem 7.13,
p. 30], `n = 2m + 1`, `k ≤ M`, off the axis: `τ_{M+1}(x̄ᵏ xʲ) = 0`. -/
theorem polyFueterSceTau_ckParavectorConj_pow_mul_ckParavector_pow_of_lt {M k j : ℕ}
    (hk : k ≤ M) (hj : j < 2 * m) {p : ℝ × EuclideanPoint (2 * m + 1)} (hp2 : p.2 ≠ 0) :
    polyFueterSceTau M m (fun q => ckParavectorConj q ^ k * ckParavector q ^ j) p = 0 := by
  rw [polyFueterSceTau_ckParavectorConj_pow_mul_ckParavector_pow hk j hp2,
    smoothCKLaplacian_iterate_ckParavector_pow]
  split_ifs
  · rw [Finset.prod_eq_zero (Finset.mem_range.2 hj) (sub_self _)]
    simp
  · rfl

/-- **The second polyanalytic Fueter–Sce map on `x̄ᵏ x^{n−1}`** [DDG23b, Theorem 7.13, p. 30],
`n = 2m + 1`, `k ≤ M`, off the axis:
`τ_{M+1}(x̄ᵏ x^{n−1}) = 2^{M+n−1} M! (−1)^{(n−1)/2} [((n−1)/2)!]² δ_{M,k}`. -/
theorem polyFueterSceTau_ckParavectorConj_pow_mul_ckParavector_pow_self {M k : ℕ} (hk : k ≤ M)
    {p : ℝ × EuclideanPoint (2 * m + 1)} (hp2 : p.2 ≠ 0) :
    polyFueterSceTau M m (fun q => ckParavectorConj q ^ k * ckParavector q ^ (2 * m)) p =
      (2 ^ (M + 2 * m) * M.factorial * (-1) ^ m * (m.factorial : ℝ) ^ 2 *
        if M = k then 1 else 0) • (1 : EuclideanCliffordAlgebra (2 * m + 1)) := by
  rw [polyFueterSceTau_ckParavectorConj_pow_mul_ckParavector_pow hk _ hp2]
  split_ifs with h1 h2 h2
  · subst h1
    rw [show (fun q : ℝ × EuclideanPoint (2 * m + 1) => ckParavector q ^ (2 * m)) =
      smoothAxial (2 * m + 1) (holA fun z => z ^ (2 * m + 0)) (holB fun z => z ^ (2 * m + 0)) from
        funext fun q => (smoothAxial_holA_holB_pow (2 * m + 0) q).symm,
      smoothCKLaplacian_iterate_pow_add_eq]
    beta_reduce
    rw [show ckAppellPolynomial (2 * m + 1) 0 = 1 by
        simp [ckAppellPolynomial, ckAxialSum, appellCoeff, appellDenominator,
          ckAxialMonomial_zero_zero], map_one, Pi.one_apply, smul_smul, fueterSceConst_eq]
    congr 1
    have hf : ((2 * m).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    rw [show (-4 : ℝ) ^ m = (-1) ^ m * 2 ^ (2 * m) by rw [pow_mul, ← mul_pow]; norm_num]
    field_simp
    ring_nf
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- **The second polyanalytic Fueter–Sce map on `x̄ᵏ xʲ`, `j > n − 1`** [DDG23b, Theorem 7.13,
p. 30], `n = 2m + 1`, `k ≤ M`, off the axis: `τ_{M+1}(x̄ᵏ xʲ) = 2^{M+n−1} M! Γ((n+1)/2)²
(n)_{j−n+1}/(j−n+1)! (−1)^{(n−1)/2} P_{j−n+1}(x) δ_{M,k}`. -/
theorem polyFueterSceTau_ckParavectorConj_pow_mul_ckParavector_pow_of_lt' {M k j : ℕ}
    (hk : k ≤ M) (hj : 2 * m < j) {p : ℝ × EuclideanPoint (2 * m + 1)} (hp2 : p.2 ≠ 0) :
    polyFueterSceTau M m (fun q => ckParavectorConj q ^ k * ckParavector q ^ j) p =
      (2 ^ (M + 2 * m) * M.factorial * Real.Gamma ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2) ^ 2 *
        ((ascPochhammer ℝ (j - (2 * m + 1) + 1)).eval ((2 * m + 1 : ℕ) : ℝ) /
          ((j - (2 * m + 1) + 1).factorial : ℝ)) * (-1) ^ m * if M = k then 1 else 0) •
        ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (j - (2 * m + 1) + 1)) p := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hj.le
  have hs : 2 * m + s - (2 * m + 1) + 1 = s := by omega
  rw [polyFueterSceTau_ckParavectorConj_pow_mul_ckParavector_pow hk _ hp2, hs]
  split_ifs with h1 h2 h2
  · rw [show (fun q : ℝ × EuclideanPoint (2 * m + 1) => ckParavector q ^ (2 * m + s)) =
      smoothAxial (2 * m + 1) (holA fun z => z ^ (2 * m + s)) (holB fun z => z ^ (2 * m + s)) from
        funext fun q => (smoothAxial_holA_holB_pow _ q).symm, smoothCKLaplacian_iterate_pow_add_eq]
    beta_reduce
    rw [smul_smul, fueterSceConst_mul_factorial_div]
    congr 1
    push_cast
    ring
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- **Remark 7.14** [DDG23b, p. 30], `n = 3`, `k ≤ M`, off the axis: `τ_{M+1}(q̄ᵏ qʲ) = 0` for
`j < 2`, the quaternionic result of the source's [27, Theorem 3.14]. -/
theorem polyFueterSceTau_ckParavectorConj_pow_mul_ckParavector_pow_three_of_lt {M k j : ℕ}
    (hk : k ≤ M) (hj : j < 2) {p : ℝ × EuclideanPoint (2 * 1 + 1)} (hp2 : p.2 ≠ 0) :
    polyFueterSceTau M 1 (fun q => ckParavectorConj q ^ k * ckParavector q ^ j) p = 0 :=
  polyFueterSceTau_ckParavectorConj_pow_mul_ckParavector_pow_of_lt hk hj hp2

/-- **Remark 7.14** [DDG23b, p. 30], `n = 3`, `j ≥ 2`, `k ≤ M`, off the axis:
`τ_{M+1}(q̄ᵏ qʲ) = −2^{M+1} M! j(j − 1) δ_{M,k} P³_{j−2}(q)`; for `j < 2` both sides vanish, so
`j ≥ 2` is not needed. -/
theorem polyFueterSceTau_ckParavectorConj_pow_mul_ckParavector_pow_three {M k j : ℕ}
    (hk : k ≤ M) {p : ℝ × EuclideanPoint (2 * 1 + 1)} (hp2 : p.2 ≠ 0) :
    polyFueterSceTau M 1 (fun q => ckParavectorConj q ^ k * ckParavector q ^ j) p =
      (-2 ^ (M + 1) * M.factorial * j * ((j : ℝ) - 1) * if M = k then 1 else 0) •
        ckRealize (2 * 1 + 1) (ckAppellPolynomial (2 * 1 + 1) (j - 2)) p := by
  rw [polyFueterSceTau_ckParavectorConj_pow_mul_ckParavector_pow hk j hp2]
  split_ifs with h1 h2 h2
  · rw [smoothCKLaplacian_iterate_ckParavector_pow]
    beta_reduce
    rw [smul_smul]
    have h1 : fueterSceConst 1 = -2 := by
      rw [fueterSceConst_eq]
      norm_num [Nat.factorial]
    congr 1
    simp only [h1, Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

end Monomials

/-! ## The Clifford–Appell polyanalytic polynomials -/

section Appell

variable {n : ℕ}

/-- **The Clifford–Appell polyanalytic polynomials** [DDG23b, (7.6), p. 29]:
`A_{k,s}(x) = x₀ᵏ P_s(x)`. -/
def appellPolyanalytic (n k s : ℕ) (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  p.1 ^ k • ckRealize n (ckAppellPolynomial n s) p

/-- `∂̄ P_s = 2s P_{s−1}`. -/
private theorem smoothCKConjugateDirac_ckAppellPolynomial (hn : n ≠ 0) (s : ℕ) :
    smoothCKConjugateDirac (ckRealize n (ckAppellPolynomial n s)) =
      fun p => (2 * s : ℝ) • ckRealize n (ckAppellPolynomial n (s - 1)) p := by
  rw [smoothCKConjugateDirac_ckRealize]
  rcases s with _ | s
  · have h1 : ckAppellPolynomial n 0 = 1 := by
      simp [ckAppellPolynomial, ckAxialSum, appellCoeff, appellDenominator,
        ckAxialMonomial_zero_zero]
    have h0 : ckConjugateDirac (ckAppellPolynomial n 0) = 0 := by
      apply ckRealize_injective n
      rw [← smoothCKConjugateDirac_ckRealize, h1, map_one, map_zero]
      funext p
      simp only [smoothCKConjugateDirac, smoothCKTimeDerivative, smoothCKSpatialDirac,
        smoothDirac, smoothPartial, Pi.one_apply, deriv_const']
      rw [show (fun _ : Finset (Fin n) => (0 : ℝ)) = 0 from rfl]
      simp
    rw [h0, map_zero]
    funext p
    simp
  · have h := ckConjugateDirac_ckAppellPolynomial hn s
    have h2 : ckConjugateDirac (ckAppellPolynomial n (s + 1)) =
        (2 * ((s : ℝ) + 1)) • ckAppellPolynomial n s := by
      rw [← smul_smul, ← h, smul_smul]
      norm_num
    rw [h2, map_smul, Nat.add_sub_cancel]
    funext p
    push_cast
    rfl

/-- **The Appell-like property** [DDG23b, Proposition 7.11, (7.7), p. 29], `n ≥ 1`:
`∂̄ A_{k,s} = k A_{k−1,s} + 2s A_{k,s−1}` on `ℝ^{n+1}`, `∂̄ = ∂₀ − D`. -/
theorem smoothCKConjugateDirac_appellPolyanalytic (hn : n ≠ 0) (k s : ℕ)
    (p : ℝ × EuclideanPoint n) :
    smoothCKConjugateDirac (appellPolyanalytic n k s) p =
      (k : ℝ) • appellPolyanalytic n (k - 1) s p +
        (2 * s : ℝ) • appellPolyanalytic n k (s - 1) p := by
  rw [show appellPolyanalytic n k s = fun q => q.1 ^ k • ckRealize n (ckAppellPolynomial n s) q
    from rfl, smoothCKConjugateDirac_fst_pow_smul k
      ((ckRealize_ckSmooth _).differentiable (by simp) p),
    smoothCKConjugateDirac_ckAppellPolynomial hn]
  simp only [appellPolyanalytic, smul_comm (p.1 ^ k)]

end Appell

/-- **`∂ᴹ A_{k,j+1−n} = M! δ_{M,k} P_{j−n+1}`** [DDG23b, Proposition 7.15, p. 30], `n = 2m + 1`,
`k ≤ M`, `j > n − 1`, on `ℝ^{n+1}`, `∂ = ∂₀ + D`. -/
theorem smoothCKDirac_iterate_appellPolyanalytic {m M k j : ℕ} (hk : k ≤ M) (hj : 2 * m < j) :
    smoothCKDirac^[M] (appellPolyanalytic (2 * m + 1) k (j + 1 - (2 * m + 1))) =
      fun p => ((M.factorial : ℝ) * if M = k then 1 else 0) •
        ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) (j - (2 * m + 1) + 1)) p := by
  rw [← Nat.sub_add_comm hj]
  set s := j + 1 - (2 * m + 1)
  have hfun : appellPolyanalytic (2 * m + 1) k s =
      fun q => ∑ k' ∈ ({k} : Finset ℕ), q.1 ^ k' • ckRealize (2 * m + 1)
        (ckAppellPolynomial (2 * m + 1) s) q := by
    funext q
    simp [appellPolyanalytic]
  funext p
  rw [hfun, eqOn_smoothCKDirac_iterate_sum_fst_pow_smul isOpen_univ {k}
    (c := fun _ => ckRealize (2 * m + 1) (ckAppellPolynomial (2 * m + 1) s))
    (fun _ _ q _ => smoothCKMonogenicAt_ckAppellPolynomial (by omega) s q) M (mem_univ p)]
  beta_reduce
  rw [Finset.sum_singleton]
  split_ifs with h
  · subst h
    rw [Nat.descFactorial_self, Nat.sub_self, pow_zero, one_smul, mul_one]
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 (lt_of_le_of_ne hk (Ne.symm h)), mul_zero, Nat.cast_zero,
      zero_smul, zero_smul]

/-! ## Formula (7.2) as printed -/

/-- **(7.2) as printed collapses** [DDG23b, (7.2), p. 27]: for every `f`, `M`, `m` and every point,
`∑_{k=0}^{M} ∑_{s=0}^{M−k} (−1)ᵏ (−x₀)^{M−s}/(k! (M−k−s)!) ∂^{M−s} Δᵐ f = Δᵐ f`, by the binomial
theorem for `(1 − 1)ʳ`. -/
theorem sum_printed_polyFueterSce_eq {n : ℕ} (M m : ℕ)
    (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (p : ℝ × EuclideanPoint n) :
    ∑ k ∈ range (M + 1), ∑ s ∈ range (M - k + 1),
      ((-1) ^ k * (-p.1) ^ (M - s) / ((k.factorial : ℝ) * ((M - k - s).factorial : ℝ))) •
        smoothCKDirac^[M - s] (smoothCKLaplacian^[m] f) p = smoothCKLaplacian^[m] f p := by
  set a : ℕ → EuclideanCliffordAlgebra n := fun r => smoothCKDirac^[r] (smoothCKLaplacian^[m] f) p
  set T : ℕ → ℕ → EuclideanCliffordAlgebra n := fun k i =>
    ((-1) ^ k * (-p.1) ^ (k + i) / ((k.factorial : ℝ) * (i.factorial : ℝ))) • a (k + i)
  have e1 : ∀ k ∈ range (M + 1), ∑ s ∈ range (M - k + 1),
      ((-1) ^ k * (-p.1) ^ (M - s) / ((k.factorial : ℝ) * ((M - k - s).factorial : ℝ))) •
        a (M - s) =
        ∑ i ∈ range (M + 1 - k), T k i := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    rw [show M + 1 - k = M - k + 1 by omega, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := Finset.mem_range.1 hs
    simp only [T]
    rw [show M - (M - k + 1 - 1 - s) = k + s by omega,
      show M - k - (M - k + 1 - 1 - s) = s by omega]
  have e2 : ∀ r ∈ range (M + 1), ∑ k ∈ range (r + 1), T k (r - k) =
      ((-p.1) ^ r * if r = 0 then (1 : ℝ) else 0) • a r := by
    intro r _
    rw [← sum_pow_mul_polyanalyticWeight (-1) r, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    simp only [T, polyanalyticWeight, Nat.add_sub_cancel' hk', neg_neg, one_pow]
    congr 1
    ring
  rw [Finset.sum_congr rfl e1, ← Finset.sum_range_diag_flip, Finset.sum_congr rfl e2,
    Finset.sum_range_succ']
  simp [a]

/-- `Δ (x̄ x²) = 12` at `(1, 0)` in `ℝ⁴`: `x̄ x² = (x₀² + |x|²)(x₀ + x)`. -/
private theorem smoothCKLaplacian_ckParavectorConj_mul_sq :
    smoothCKLaplacian (fun q : ℝ × EuclideanPoint (2 * 1 + 1) =>
      ckParavectorConj q * ckParavector q ^ 2) ((1 : ℝ), 0) =
        (12 : ℝ) • (1 : EuclideanCliffordAlgebra (2 * 1 + 1)) := by
  set a : ℝ × ℝ → ℝ := fun q => (q.1 ^ 2 + q.2) * q.1
  set b : ℝ × ℝ → ℝ := fun q => q.1 ^ 2 + q.2
  have hfun : (fun q : ℝ × EuclideanPoint (2 * 1 + 1) => ckParavectorConj q * ckParavector q ^ 2) =
      smoothAxial (2 * 1 + 1) a b := by
    funext q
    rw [pow_two, ← mul_assoc, ckParavectorConj_mul, ← Algebra.smul_def]
    simp only [ckParavector, ckNormSq, smoothAxial, a, b, Algebra.algebraMap_eq_smul_one]
    module
  have ha : ContDiff ℝ 2 a := by fun_prop
  have hb : ContDiff ℝ 2 b := by fun_prop
  have hT : axialTimeDeriv a = fun q => 3 * q.1 ^ 2 + q.2 := by
    funext q
    obtain ⟨t, s⟩ := q
    refine axialTimeDeriv_eq_of_hasDerivAt (ha.differentiable (by norm_num) _) ?_
    have h := (((hasDerivAt_pow 2 t).add_const s).mul (hasDerivAt_id t))
    refine h.congr_deriv ?_
    simp only [id]
    ring
  have hTT : axialTimeDeriv (axialTimeDeriv a) ((1 : ℝ), (0 : ℝ)) = 6 := by
    rw [hT]
    refine axialTimeDeriv_eq_of_hasDerivAt (by fun_prop) ?_
    have h := ((hasDerivAt_pow 2 (1 : ℝ)).const_mul 3).add_const (0 : ℝ)
    refine h.congr_deriv ?_
    norm_num
  have hR : axialRadialDeriv a ((1 : ℝ), (0 : ℝ)) = 1 := by
    refine axialRadialDeriv_eq_of_hasDerivAt (ha.differentiable (by norm_num) _) ?_
    have h := ((hasDerivAt_id (0 : ℝ)).const_add ((1 : ℝ) ^ 2)).mul_const (1 : ℝ)
    refine h.congr_deriv ?_
    norm_num
  rw [hfun, smoothCKLaplacian_smoothAxial ha hb]
  have h0 : euclideanNormSq (0 : EuclideanPoint (2 * 1 + 1)) = 0 := by
    simp [euclideanNormSq]
  simp only [smoothAxial, h0, hTT, hR, map_zero, smul_zero, add_zero]
  norm_num

/-- **(7.2) as printed fails** [DDG23b, (7.2), p. 27]: for `M = 1`, `n = 3` (`m = 1`) and the
slice polyanalytic function `f = x̄ x²` of order `2`, `C₂(f)(1) = x₀ Δ(x²) = −4` at `x = (1, 0)`,
while the printed double sum is `Δ(x̄ x²) = Δ(|x|² x) = 12 x` there
(`sum_printed_polyFueterSce_eq`); the correct identity is the definition
`C_{M+1}(f) = ∑_k x₀ᵏ Δᵐ fₖ`. -/
theorem polyFueterSceC_ne_printed :
    IsSlicePolyanalyticOn 1 (fun q : ℝ × EuclideanPoint (2 * 1 + 1) =>
        ckParavectorConj q * ckParavector q ^ 2) (axialSliceDomain univ) ∧
      polyFueterSceC univ 1 1 (fun q => ckParavectorConj q * ckParavector q ^ 2) ((1 : ℝ), 0) ≠
        ∑ k ∈ range (1 + 1), ∑ s ∈ range (1 - k + 1),
          ((-1) ^ k * (-((1 : ℝ), (0 : EuclideanPoint (2 * 1 + 1))).1) ^ (1 - s) /
            ((k.factorial : ℝ) * ((1 - k - s).factorial : ℝ))) •
            smoothCKDirac^[1 - s] (smoothCKLaplacian^[1]
              fun q => ckParavectorConj q * ckParavector q ^ 2) ((1 : ℝ), 0) := by
  have hsymm : ∀ z ∈ (univ : Set ℂ), conj z ∈ univ := fun _ _ => mem_univ _
  have hfun : (fun q : ℝ × EuclideanPoint (2 * 1 + 1) => ckParavectorConj q * ckParavector q ^ 2) =
      fun q => ckParavectorConj q ^ 1 * ckParavector q ^ (2 * 1) := by
    simp
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact isSlicePolyanalyticOn_ckParavectorConj_pow_mul_ckParavector_pow isOpen_univ
      isPreconnected_univ hsymm (mem_univ ((0 : ℝ) : ℂ)) le_rfl _
  · rw [sum_printed_polyFueterSce_eq, Function.iterate_one,
      smoothCKLaplacian_ckParavectorConj_mul_sq,
      hfun, eqOn_polyFueterSceC_ckParavectorConj_pow_mul_ckParavector_pow_self (m := 1)
        isOpen_univ hsymm le_rfl (mem_univ _)]
    have h1 : (1 : EuclideanCliffordAlgebra (2 * 1 + 1)) ≠ 0 := by
      rw [← euclideanCliffordBasis_empty]
      exact (euclideanCliffordBasis _).ne_zero ∅
    intro h
    have h' := smul_left_injective ℝ h1 h
    norm_num [Real.Gamma_two] at h'

end CliffordAnalysis

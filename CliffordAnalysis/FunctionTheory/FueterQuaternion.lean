/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.PolymonogenicQuaternion
public import CliffordAnalysis.Axial.FueterSceHolomorphic
public import CliffordAnalysis.CKSmooth.AxialUniquenessClifford
public import CliffordAnalysis.CKSmooth.Harmonic
public import CliffordAnalysis.Spherical.Kelvin
public import CliffordAnalysis.Harmonic.Polyaxial.PolySphereAngularSelfAdjoint
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Fueter's theorem in `ℍ`

[DDG23, (1.1), p. 2], Fueter's theorem of 1934: for `f = α + iβ` holomorphic on an open `D ⊆ ℂ`
with `f(z̄) = f(z)‾`, the function of a quaternion `q = q₀ + q`

`F(q) = α(q₀, |q|) + (q/|q|) β(q₀, |q|)`

has `D_q Δ_q F = 0` wherever `q₀ + i|q| ∈ D`, `D_q = ∂_{q₀} + i∂_{q₁} + j∂_{q₂} + k∂_{q₃}` and `Δ_q`
the Laplacian of `ℝ⁴` (`quaternionDirac_quaternionLaplacian_holomorphic`).  It is Sce's theorem
at `m = 1` in `Cl_{0,3}` (`smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphic`,
`Axial/FueterSceHolomorphic.lean`) read through the corner `ρ : Cl_{0,3} → ℍ` of
`Euclidean/QuaternionCorner.lean`: with the split `y ↦ (y₀, (y₁, y₂, y₃))` of `ℝ⁴`
(`quaternionPointSplit`) and the coordinates of `ℝ × ℝ³`,

* `D_q (ρ ∘ H ∘ split) = ρ((∂₀ + D) H ∘ split)` (`quaternionDirac_comp_quaternionPointSplit`), from
  `ρ(eⱼ) = i, j, k`;
* `Δ_q (ρ ∘ G ∘ split) = ρ(Δ G ∘ split)` (`quaternionLaplacian_comp_quaternionPointSplit`), both
  sides `D²Φ(d₀, d₀) + ∑ⱼ D²Φ(dⱼ, dⱼ)` for the coordinates `Φ` of `G`
  (`euclideanCliffordCoordinateEquiv_smoothCKLaplacian`);
* `F = ρ ∘ (a + x b) ∘ split` for the slice function `a(x₀, |x|²) + x b(x₀, |x|²)` of `f`
  (`smoothAxial_holA_holB_of_ne`), after reflecting `f` to the conjugation-symmetric
  `D ∪ \overline{D}`, which leaves `F` unchanged.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate Filter Topology Set
open scoped ContDiff

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ
local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-! ## Derivatives of `(x₀, x)`-functions in coordinates -/

section Coordinates

variable {n : ℕ}

/-- The derivative of `q ↦ DΦ(q) v` is `w ↦ D²Φ(q)(w, v)`. -/
theorem hasFDerivAt_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × EuclideanPoint n → E} {q : ℝ × EuclideanPoint n}
    (hΦ : DifferentiableAt ℝ (fderiv ℝ Φ) q) (v : ℝ × EuclideanPoint n) :
    HasFDerivAt (fun r => fderiv ℝ Φ r v)
      ((ContinuousLinearMap.apply ℝ E v).comp (fderiv ℝ (fderiv ℝ Φ) q)) q :=
  (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp q hΦ.hasFDerivAt

/-- **The Laplacian of `ℝ^{n+1}` in coordinates**: where the coordinates `Φ` of `G` are `C²`,
`ΔG = D²Φ(p)(d₀, d₀) + ∑ⱼ D²Φ(p)(dⱼ, dⱼ)`, `d₀ = (1, 0)`, `dⱼ = (0, eⱼ)`. -/
theorem euclideanCliffordCoordinateEquiv_smoothCKLaplacian
    {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hG : ContDiffAt ℝ 2 (ckCoordinates G) p) :
    𝔈 n (smoothCKLaplacian G p) =
      fderiv ℝ (fderiv ℝ (ckCoordinates G)) p ((1 : ℝ), (0 : EuclideanPoint n))
          ((1 : ℝ), (0 : EuclideanPoint n)) +
        ∑ j, fderiv ℝ (fderiv ℝ (ckCoordinates G)) p ((0 : ℝ), standardBasisVector j)
          ((0 : ℝ), standardBasisVector j) := by
  set Φ := ckCoordinates G
  have hdiff : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ Φ q :=
    (hG.eventually (by simp)).mono fun q hq => hq.differentiableAt (by norm_num)
  have hD2 : DifferentiableAt ℝ (fderiv ℝ Φ) p :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [smoothCKLaplacian, map_add]
  congr 1
  · -- the time part
    have ht : ckCoordinates (smoothCKTimeDerivative G) =ᶠ[𝓝 p]
        fun q => fderiv ℝ Φ q ((1 : ℝ), (0 : EuclideanPoint n)) :=
      hdiff.mono fun q hq => euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hq
    have hd := hasFDerivAt_fderiv_apply hD2 ((1 : ℝ), (0 : EuclideanPoint n))
    rw [euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative
      (hd.differentiableAt.congr_of_eventuallyEq ht), ht.fderiv_eq, hd.fderiv]
    rfl
  · -- the space part
    set g : EuclideanPoint n → EuclideanCliffordAlgebra n := fun x => G (p.1, x)
    have hin : ∀ x, HasFDerivAt (fun x : EuclideanPoint n => (p.1, x))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanPoint n)) x := fun x => hasFDerivAt_prodMk_right p.1 x
    have hg2 : ContDiffAt ℝ 2 (cliffordCoordinates g) p.2 :=
      hG.comp (f := fun x : EuclideanPoint n => (p.1, x)) p.2 (contDiffAt_const.prodMk contDiffAt_id)
    have hdiff' : ∀ᶠ x in 𝓝 p.2, DifferentiableAt ℝ Φ (p.1, x) :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hdiff
    rw [smoothLaplacian_apply_eq_sum hg2, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpi : cliffordCoordinates (smoothPartial i g) =ᶠ[𝓝 p.2]
        fun x => fderiv ℝ Φ (p.1, x) ((0 : ℝ), standardBasisVector i) := by
      filter_upwards [hdiff'] with x hx
      have hc : HasFDerivAt (fun y => Φ (p.1, y))
          ((fderiv ℝ Φ (p.1, x)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanPoint n))) x :=
        hx.hasFDerivAt.comp x (hin x)
      rw [cliffordCoordinates_apply, smoothPartial_eq_fderiv i hc.differentiableAt,
        LinearEquiv.apply_symm_apply]
      change fderiv ℝ (fun y => Φ (p.1, y)) x (Pi.single i 1) = _
      rw [hc.fderiv]
      rfl
    have hd : HasFDerivAt (fun x => fderiv ℝ Φ (p.1, x) ((0 : ℝ), standardBasisVector i))
        (((ContinuousLinearMap.apply ℝ _ ((0 : ℝ), standardBasisVector i)).comp
          (fderiv ℝ (fderiv ℝ Φ) p)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanPoint n))) p.2 :=
      HasFDerivAt.comp (g := fun r => fderiv ℝ Φ r ((0 : ℝ), standardBasisVector i)) p.2
        (hasFDerivAt_fderiv_apply hD2 ((0 : ℝ), standardBasisVector i)) (hin p.2)
    have hd' : DifferentiableAt ℝ (cliffordCoordinates (smoothPartial i g)) p.2 :=
      hd.differentiableAt.congr_of_eventuallyEq hpi
    rw [smoothPartial_eq_fderiv i hd', LinearEquiv.apply_symm_apply]
    change fderiv ℝ (cliffordCoordinates (smoothPartial i g)) p.2 (Pi.single i 1) = _
    rw [hpi.fderiv_eq, hd.fderiv]
    rfl

end Coordinates

/-! ## Functions of a quaternion variable through the split `ℝ⁴ = ℝ × ℝ³` -/

/-- The split `y ↦ (y₀, (y₁, y₂, y₃))` of `ℝ⁴` into `ℝ × ℝ³`. -/
def quaternionPointSplit : EuclideanPoint 4 →L[ℝ] ℝ × EuclideanPoint 3 :=
  (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.pi fun j : Fin 3 =>
    ContinuousLinearMap.proj j.succ)

/-- `split y = (y₀, (y₁, y₂, y₃))`. -/
theorem quaternionPointSplit_apply (y : EuclideanPoint 4) :
    quaternionPointSplit y = (y 0, fun j : Fin 3 => y j.succ) := rfl

/-- `split e₀ = (1, 0)`. -/
theorem quaternionPointSplit_standardBasisVector_zero :
    quaternionPointSplit (standardBasisVector 0) = ((1 : ℝ), (0 : EuclideanPoint 3)) := by
  ext i
  · simp [quaternionPointSplit_apply, standardBasisVector]
  · simp [quaternionPointSplit_apply, standardBasisVector, Fin.succ_ne_zero]

/-- `split e_{i+1} = (0, eᵢ)`. -/
theorem quaternionPointSplit_standardBasisVector_succ (i : Fin 3) :
    quaternionPointSplit (standardBasisVector i.succ) = ((0 : ℝ), standardBasisVector i) := by
  ext j
  · simp [quaternionPointSplit_apply, standardBasisVector, (Fin.succ_ne_zero i).symm]
  · simp [quaternionPointSplit_apply, standardBasisVector, Pi.single_apply, Fin.succ_inj]

/-- `ρ(c) = ρ_{coord}(𝔈 c)`. -/
theorem quaternionCornerHom_eq_coordInv (c : EuclideanCliffordAlgebra 3) :
    quaternionCornerHom c = quaternionCornerCoordInv (𝔈 3 c) := by
  change _ = quaternionCornerHom ((𝔈 3).symm (𝔈 3 c))
  rw [LinearEquiv.symm_apply_apply]

/-- `∂ⱼ(ρ_{coord} ∘ Ψ ∘ split) = ρ_{coord}(DΨ(split y)(split eⱼ))`. -/
theorem quaternionPartial_comp_quaternionPointSplit
    {Ψ : ℝ × EuclideanPoint 3 → EuclideanCliffordCoordinates 3} {y : EuclideanPoint 4}
    (hΨ : DifferentiableAt ℝ Ψ (quaternionPointSplit y)) (j : Fin 4) :
    quaternionPartial j (fun z => quaternionCornerCoordInv (Ψ (quaternionPointSplit z))) y =
      quaternionCornerCoordInv
        (fderiv ℝ Ψ (quaternionPointSplit y) (quaternionPointSplit (standardBasisVector j))) := by
  have h := (quaternionCornerCoordInv.hasFDerivAt (x := Ψ (quaternionPointSplit y))).comp y
    (hΨ.hasFDerivAt.comp y quaternionPointSplit.hasFDerivAt)
  rw [quaternionPartial]
  change fderiv ℝ (⇑quaternionCornerCoordInv ∘ (Ψ ∘ ⇑quaternionPointSplit)) y _ = _
  rw [h.fderiv]
  rfl

/-- `∂ⱼ f(y)` depends only on the germ of `f` at `y`. -/
theorem quaternionPartial_congr_of_eventuallyEq {f g : EuclideanPoint 4 → ℍ} {y : EuclideanPoint 4}
    (h : f =ᶠ[𝓝 y] g) (j : Fin 4) : quaternionPartial j f y = quaternionPartial j g y := by
  rw [quaternionPartial, quaternionPartial, h.fderiv_eq]

/-- `D_q f(y)` depends only on the germ of `f` at `y`. -/
theorem quaternionDirac_congr_of_eventuallyEq {f g : EuclideanPoint 4 → ℍ} {y : EuclideanPoint 4}
    (h : f =ᶠ[𝓝 y] g) : quaternionDirac f y = quaternionDirac g y := by
  simp only [quaternionDirac, quaternionPartial_congr_of_eventuallyEq h]

/-- `Δ_q f(y)` depends only on the germ of `f` at `y`. -/
theorem quaternionLaplacian_congr_of_eventuallyEq {f g : EuclideanPoint 4 → ℍ}
    {y : EuclideanPoint 4} (h : f =ᶠ[𝓝 y] g) :
    quaternionLaplacian f y = quaternionLaplacian g y := by
  have h' : ∀ j, quaternionPartial j f =ᶠ[𝓝 y] quaternionPartial j g := fun j => by
    filter_upwards [h.eventuallyEq_nhds] with z hz
    exact quaternionPartial_congr_of_eventuallyEq hz j
  simp only [quaternionLaplacian, quaternionPartial_congr_of_eventuallyEq (h' _)]

/-- **`D_q (ρ ∘ H ∘ split) = ρ((∂₀ + D) H ∘ split)`**: the quaternion Dirac operator read through
the corner `ρ : Cl_{0,3} → ℍ`, where the coordinates of `H` are differentiable. -/
theorem quaternionDirac_comp_quaternionPointSplit
    {H : ℝ × EuclideanPoint 3 → EuclideanCliffordAlgebra 3} {y : EuclideanPoint 4}
    (hH : DifferentiableAt ℝ (ckCoordinates H) (quaternionPointSplit y)) :
    quaternionDirac (fun z => quaternionCornerHom (H (quaternionPointSplit z))) y =
      quaternionCornerHom (smoothCKDirac H (quaternionPointSplit y)) := by
  have hfun : (fun z => quaternionCornerHom (H (quaternionPointSplit z))) =
      fun z => quaternionCornerCoordInv (ckCoordinates H (quaternionPointSplit z)) :=
    funext fun z => quaternionCornerHom_eq_coordInv _
  have hM : ∀ (i : Fin 3) (c : EuclideanCliffordCoordinates 3),
      quaternionCornerCoordInv (cliffordCoordinateMulι i c) =
        quaternionCornerHom (CliffordAlgebra.ι (euclideanQuadraticForm 3) (standardBasisVector i)) *
          quaternionCornerCoordInv c := fun i c => by
    have hc : cliffordCoordinateMulι i c = 𝔈 3 (CliffordAlgebra.ι (euclideanQuadraticForm 3)
        (standardBasisVector i) * (𝔈 3).symm c) := rfl
    rw [hc, ← quaternionCornerHom_eq_coordInv, map_mul, quaternionCornerHom_eq_coordInv ((𝔈 3).symm c),
      LinearEquiv.apply_symm_apply]
  rw [hfun, quaternionCornerHom_eq_coordInv, euclideanCliffordCoordinateEquiv_smoothCKDirac hH]
  simp only [quaternionDirac, quaternionPartial_comp_quaternionPointSplit hH, map_add, hM,
    Fin.sum_univ_three, quaternionCornerHom_ι]
  rw [quaternionPointSplit_standardBasisVector_zero,
    show (1 : Fin 4) = Fin.succ 0 from rfl, show (2 : Fin 4) = Fin.succ 1 from rfl,
    show (3 : Fin 4) = Fin.succ 2 from rfl, quaternionPointSplit_standardBasisVector_succ,
    quaternionPointSplit_standardBasisVector_succ, quaternionPointSplit_standardBasisVector_succ]
  simp [standardBasisVector, add_assoc]

/-- **`Δ_q (ρ ∘ G ∘ split) = ρ(Δ G ∘ split)`**: the Laplacian of `ℝ⁴` read through the corner,
where the coordinates of `G` are smooth. -/
theorem quaternionLaplacian_comp_quaternionPointSplit
    {G : ℝ × EuclideanPoint 3 → EuclideanCliffordAlgebra 3} {W : Set (ℝ × EuclideanPoint 3)}
    (hW : IsOpen W) (hG : ContDiffOn ℝ ∞ (ckCoordinates G) W) {y : EuclideanPoint 4}
    (hy : quaternionPointSplit y ∈ W) :
    quaternionLaplacian (fun z => quaternionCornerHom (G (quaternionPointSplit z))) y =
      quaternionCornerHom (smoothCKLaplacian G (quaternionPointSplit y)) := by
  set Φ := ckCoordinates G
  have hfun : (fun z => quaternionCornerHom (G (quaternionPointSplit z))) =
      fun z => quaternionCornerCoordInv (Φ (quaternionPointSplit z)) :=
    funext fun z => quaternionCornerHom_eq_coordInv _
  have hU : IsOpen (quaternionPointSplit ⁻¹' W) := hW.preimage quaternionPointSplit.continuous
  have hsm : ∀ q ∈ W, ContDiffAt ℝ ∞ Φ q := fun q hq => hG.contDiffAt (hW.mem_nhds hq)
  have hD2 : ∀ q ∈ W, DifferentiableAt ℝ (fderiv ℝ Φ) q := fun q hq =>
    ((hsm q hq).fderiv_right (m := 1) (by norm_cast)).differentiableAt (by norm_num)
  have h1 : ∀ j, quaternionPartial j (fun z => quaternionCornerCoordInv (Φ (quaternionPointSplit z)))
      =ᶠ[𝓝 y] fun z => quaternionCornerCoordInv
        ((fun q => fderiv ℝ Φ q (quaternionPointSplit (standardBasisVector j))) (quaternionPointSplit z)) :=
    fun j => by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact quaternionPartial_comp_quaternionPointSplit
        ((hsm _ hz).differentiableAt (by simp)) j
  rw [hfun, quaternionCornerHom_eq_coordInv,
    euclideanCliffordCoordinateEquiv_smoothCKLaplacian ((hsm _ hy).of_le (by norm_cast))]
  simp only [quaternionLaplacian]
  have h2 : ∀ j, quaternionPartial j (quaternionPartial j
      (fun z => quaternionCornerCoordInv (Φ (quaternionPointSplit z)))) y =
        quaternionCornerCoordInv (fderiv ℝ (fderiv ℝ Φ) (quaternionPointSplit y)
          (quaternionPointSplit (standardBasisVector j)) (quaternionPointSplit (standardBasisVector j))) :=
    fun j => by
      have hd := hasFDerivAt_fderiv_apply (hD2 _ hy) (quaternionPointSplit (standardBasisVector j))
      rw [quaternionPartial_congr_of_eventuallyEq (h1 j) j,
        quaternionPartial_comp_quaternionPointSplit hd.differentiableAt j, hd.fderiv]
      rfl
  simp only [h2]
  rw [Fin.sum_univ_succ, map_add, map_sum, quaternionPointSplit_standardBasisVector_zero]
  simp only [quaternionPointSplit_standardBasisVector_succ]
  rfl

/-! ## Fueter's theorem -/

/-- `|Im q| = |x|` for `q = x₀ + x₁i + x₂j + x₃k`, `x = (x₁, x₂, x₃)`. -/
theorem norm_quaternionPoint_im (z : EuclideanPoint 4) :
    ‖(quaternionPoint z).im‖ = Real.sqrt (euclideanSqNorm (quaternionPointSplit z).2) := by
  rw [← Real.sqrt_mul_self (norm_nonneg _), ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def']
  congr 1
  simp [quaternionPoint, quaternionPointSplit_apply, euclideanSqNorm, euclideanNormSq,
    Fin.sum_univ_three]

/-- **Fueter's theorem** [DDG23, (1.1), p. 2; Fueter 1934]: for `f = α + iβ` holomorphic on an
open `D ⊆ ℂ` with `f(z̄) = f(z)‾`, `F(q) = α(q₀, |q|) + (q/|q|) β(q₀, |q|)`, `q = Im q`, has
`D_q Δ_q F = 0` wherever `q₀ + i|q| ∈ D`. It is Sce's theorem in `Cl_{0,3}` at `m = 1`
(`smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphic`) read in `ℍ` through the corner
`ρ : Cl_{0,3} → ℍ`, `F = ρ ∘ (a + x b) ∘ split`; `f` is first reflected to
`D ∪ \overline{D}`, which leaves `F` unchanged. -/
theorem quaternionDirac_quaternionLaplacian_holomorphic {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z))
    {x : EuclideanPoint 4} (hx : (x 0 : ℂ) + ‖(quaternionPoint x).im‖ * I ∈ D) :
    quaternionDirac (fun y => ∑ j : Fin 4, quaternionPartial j (quaternionPartial j (fun z =>
        (((f ((z 0 : ℂ) + ‖(quaternionPoint z).im‖ * I)).re : ℝ) : ℍ) +
          (f ((z 0 : ℂ) + ‖(quaternionPoint z).im‖ * I)).im •
            (‖(quaternionPoint z).im‖⁻¹ • (quaternionPoint z).im))) y) x = 0 := by
  classical
  set F : EuclideanPoint 4 → ℍ := fun z =>
    (((f ((z 0 : ℂ) + ‖(quaternionPoint z).im‖ * I)).re : ℝ) : ℍ) +
      (f ((z 0 : ℂ) + ‖(quaternionPoint z).im‖ * I)).im •
        (‖(quaternionPoint z).im‖⁻¹ • (quaternionPoint z).im) with hFdef
  change quaternionDirac (quaternionLaplacian F) x = 0
  -- the reflection of `f` to `D ∪ D̄`
  set D' : Set ℂ := D ∪ conj ⁻¹' D
  set f' : ℂ → ℂ := fun z => if z ∈ D then f z else conj (f (conj z))
  have hcont : Continuous (conj : ℂ → ℂ) := Complex.continuous_conj
  have hD' : IsOpen D' := hD.union (hD.preimage hcont)
  have hfeq : ∀ z ∈ D, f' z = f z := fun z hz => ite_eq_left hz
  have hconjD : ∀ z ∈ D', z ∉ D → conj z ∈ D := fun z hz hzD => hz.resolve_left hzD
  have hf' : DifferentiableOn ℂ f' D' := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hzD : z ∈ D
    · exact ((hf z hzD).differentiableAt (hD.mem_nhds hzD)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hD.mem_nhds hzD) fun w hw => hfeq w hw)
    · have hcz := hconjD z hz hzD
      have hd : DifferentiableAt ℂ (conj ∘ f ∘ conj) z :=
        differentiableAt_conj_conj_iff.2 ((hf _ hcz).differentiableAt (hD.mem_nhds hcz))
      refine hd.congr_of_eventuallyEq (Filter.eventually_of_mem
        ((hD.preimage hcont).mem_nhds hcz) fun w hw => ?_)
      by_cases hwD : w ∈ D
      · have h := hint _ hw
        rw [Complex.conj_conj] at h
        simp only [f', ite_eq_left hwD, Function.comp_apply, h]
      · simp only [f', ite_eq_right hwD, Function.comp_apply]
  have hint' : ∀ z ∈ D', f' (conj z) = conj (f' z) := by
    intro z hz
    by_cases hzD : z ∈ D
    · rw [hfeq z hzD]
      by_cases hcz : conj z ∈ D
      · rw [hfeq _ hcz, hint z hzD]
      · simp only [f', ite_eq_right hcz, Complex.conj_conj]
    · have hcz := hconjD z hz hzD
      simp only [f', ite_eq_right hzD, ite_eq_left hcz, Complex.conj_conj]
  -- the slice function in `Cl_{0,3}` and the open set where `F = ρ ∘ G ∘ split`
  set G := smoothAxial 3 (holA f') (holB f')
  set W := axialDomain 3 (holDomain D')
  have hWo : IsOpen W := isOpen_axialDomain (isOpen_holDomain hD')
  have hGs : ContDiffOn ℝ ∞ (ckCoordinates G) W :=
    contDiffOn_ckCoordinates_smoothAxial (contDiffOn_holA_holB hD' hf').1
      (contDiffOn_holA_holB hD' hf').2
  set U : Set (EuclideanPoint 4) := {z | (z 0 : ℂ) + ‖(quaternionPoint z).im‖ * I ∈ D}
  have hUo : IsOpen U := by
    have hc : Continuous fun z : EuclideanPoint 4 => (z 0 : ℂ) + ‖(quaternionPoint z).im‖ * I := by
      simp only [norm_quaternionPoint_im, quaternionPointSplit_apply]
      exact (Complex.continuous_ofReal.comp (continuous_apply 0)).add
        ((Complex.continuous_ofReal.comp ((contDiff_euclideanNormSq.continuous.comp
          (continuous_pi fun j => continuous_apply _)).sqrt)).mul continuous_const)
    exact hD.preimage hc
  have hW : ∀ z ∈ U, quaternionPointSplit z ∈ W := by
    intro z hz
    have hs : holW (euclideanSqNorm (quaternionPointSplit z).2) = (‖(quaternionPoint z).im‖ : ℂ) * I := by
      rw [norm_quaternionPoint_im, holW, ite_eq_left (euclideanSqNorm_nonneg _)]
    refine ⟨Or.inl ?_, Or.inr ?_⟩
    · rw [hs]; exact hz
    · rw [hs]
      show conj ((z 0 : ℂ) - (‖(quaternionPoint z).im‖ : ℂ) * I) ∈ D
      have hz' : (z 0 : ℂ) + ‖(quaternionPoint z).im‖ * I ∈ D := hz
      simpa [map_sub, map_mul, Complex.conj_ofReal] using hz'
  have hFeq : ∀ z ∈ U, F z = quaternionCornerHom (G (quaternionPointSplit z)) := by
    intro z hz
    set v := (quaternionPointSplit z).2 with hv
    have hn : ‖(quaternionPoint z).im‖ = Real.sqrt (euclideanSqNorm v) := norm_quaternionPoint_im z
    have hz0 : (quaternionPointSplit z).1 = z 0 := rfl
    have hzU : (z 0 : ℂ) + ‖(quaternionPoint z).im‖ * I ∈ D := hz
    by_cases hv0 : v = 0
    · have hs : ‖(quaternionPoint z).im‖ = 0 := by
        rw [hn, hv0]; simp [euclideanSqNorm, euclideanNormSq]
      have him : (quaternionPoint z).im = 0 := norm_eq_zero.1 hs
      have hzD : ((z 0 : ℝ) : ℂ) ∈ D := by
        rwa [hs, Complex.ofReal_zero, zero_mul, add_zero] at hzU
      have hG0 : G (quaternionPointSplit z) = (f' (quaternionPointSplit z).1).re • 1 :=
        smoothAxial_holA_holB_of_eq_zero f' hv0
      rw [hG0, hz0, hfeq _ hzD, map_smul, map_one]
      show (((f ((z 0 : ℂ) + ‖(quaternionPoint z).im‖ * I)).re : ℝ) : ℍ) +
        (f ((z 0 : ℂ) + ‖(quaternionPoint z).im‖ * I)).im •
          (‖(quaternionPoint z).im‖⁻¹ • (quaternionPoint z).im) = _
      rw [hs, him, Complex.ofReal_zero, zero_mul, add_zero, smul_zero, smul_zero, add_zero]
      ext <;> simp
    · have hzD : (z 0 : ℂ) + (Real.sqrt (euclideanSqNorm v) : ℂ) * I ∈ D := by rwa [hn] at hzU
      have hc := hint' _ (Or.inl hzD)
      have hG1 := smoothAxial_holA_holB_of_ne (f := f') (p := quaternionPointSplit z) hv0
        (by rw [hz0]; exact hc)
      have hsq : Real.sqrt (euclideanSqNorm v) ≠ 0 := fun h0 => hv0
        (euclideanSqNorm_eq_zero_iff.1 ((Real.sqrt_eq_zero (euclideanSqNorm_nonneg _)).1 h0))
      rw [show G (quaternionPointSplit z) = _ from hG1, hz0, hfeq _ hzD, map_add, map_smul, map_smul,
        map_one, quaternionCornerHom_ι]
      show (((f ((z 0 : ℂ) + ‖(quaternionPoint z).im‖ * I)).re : ℝ) : ℍ) +
        (f ((z 0 : ℂ) + ‖(quaternionPoint z).im‖ * I)).im •
          (‖(quaternionPoint z).im‖⁻¹ • (quaternionPoint z).im) = _
      rw [hn]
      ext <;> simp [quaternionPoint, hv, quaternionPointSplit_apply] <;> field_simp
  -- the Laplacian, then the Dirac operator, through the corner
  have hxU : x ∈ U := hx
  have hΔ : quaternionLaplacian F =ᶠ[𝓝 x]
      fun z => quaternionCornerHom (smoothCKLaplacian G (quaternionPointSplit z)) := by
    filter_upwards [hUo.mem_nhds hxU] with z hz
    rw [quaternionLaplacian_congr_of_eventuallyEq (g := fun z => quaternionCornerHom
      (G (quaternionPointSplit z))) (Filter.eventually_of_mem (hUo.mem_nhds hz) hFeq)]
    exact quaternionLaplacian_comp_quaternionPointSplit hWo hGs (hW z hz)
  have hH : SmoothCKMonogenicOnNhd (smoothCKLaplacian G) W := by
    simpa using smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphic 1 hD' hf' hint'
  have hHx := hH _ (hW x hxU)
  rw [quaternionDirac_congr_of_eventuallyEq hΔ,
    quaternionDirac_comp_quaternionPointSplit (hHx.1.differentiableAt (by simp)), hHx.2, map_zero]

end CliffordAnalysis

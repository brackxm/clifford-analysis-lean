/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionExponential
public import CliffordAnalysis.Euclidean.QuaternionTensor

/-!
# Fluxes through boxes for functions of a quaternion variable

[BraMor, §§1–3]: for a closed box `I = [a, b] ⊆ ℝ⁴` and `h, f : ℝ⁴ → ℍ`, the flux
`∫_{∂I} h dσ f = ∑ᵢ (∫_{xᵢ=bᵢ} h eᵢ f − ∫_{xᵢ=aᵢ} h eᵢ f)` (`quaternionBoxFluxMul`), `e₀ = 1`, and
`∫_{∂I} dσ f` for `h = 1` (`quaternionBoxFlux`). **Stokes' theorem** on boxes,
`∫_{∂I} h dσ f = ∫_I ((hD) f + h (Df)) dx⁴` (`quaternionBoxFluxMul_eq_integral`), from mathlib's
divergence theorem.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ
local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-- The flux `∫_{∂[a, b]} h dσ f`: the face `xᵢ = bᵢ` carries `eᵢ`, the face `xᵢ = aᵢ` carries `−eᵢ`. -/
def quaternionBoxFluxMul (a b : EuclideanPoint 4) (h f : EuclideanPoint 4 → ℍ) : ℍ :=
  ∑ i, ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      h (i.insertNth (b i) x) * quaternionUnit i * f (i.insertNth (b i) x)) -
    ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      h (i.insertNth (a i) x) * quaternionUnit i * f (i.insertNth (a i) x))

/-- The flux `∫_{∂[a, b]} dσ f`. -/
def quaternionBoxFlux (a b : EuclideanPoint 4) (f : EuclideanPoint 4 → ℍ) : ℍ :=
  quaternionBoxFluxMul a b (fun _ => 1) f

theorem quaternionDirac_eq_sum {f : EuclideanPoint 4 → ℍ} (x : EuclideanPoint 4) :
    quaternionDirac f x = ∑ i, quaternionUnit i * fderiv ℝ f x (Pi.single i 1) := by
  simp [quaternionDirac, quaternionPartial, standardBasisVector, Fin.sum_univ_four, quaternionUnit]

theorem quaternionRightDirac_eq_sum {f : EuclideanPoint 4 → ℍ} (x : EuclideanPoint 4) :
    quaternionRightDirac f x = ∑ i, fderiv ℝ f x (Pi.single i 1) * quaternionUnit i := by
  simp [quaternionRightDirac, quaternionPartial, standardBasisVector, Fin.sum_univ_four, quaternionUnit]

/-- **Stokes' theorem on a box** [BraMor, Proposition 1.1; Bra76a, Theorem 2.1]:
`∫_{∂[a, b]} h dσ f = ∫_{[a, b]} ((hD) f + h (Df))` for `h`, `f` of class `C¹` near the box. -/
theorem quaternionBoxFluxMul_eq_integral {a b : EuclideanPoint 4} (hab : a ≤ b)
    {h f : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hsub : Icc a b ⊆ U)
    (hh : ContDiffOn ℝ 1 h U) (hf : ContDiffOn ℝ 1 f U) :
    quaternionBoxFluxMul a b h f =
      ∫ x in Icc a b, (quaternionRightDirac h x * f x + h x * quaternionDirac f x) := by
  have hdh : ∀ x ∈ U, HasFDerivAt h (fderiv ℝ h x) x := fun x hx =>
    ((hh.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hdf : ∀ x ∈ U, HasFDerivAt f (fderiv ℝ f x) x := fun x hx =>
    ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  set F' : Fin 4 → EuclideanPoint 4 → EuclideanPoint 4 →L[ℝ] ℍ := fun i x =>
    fderiv ℝ (fun y => h y * quaternionUnit i * f y) x
  have hF' : ∀ x ∈ U, ∀ i, HasFDerivAt (fun y => h y * quaternionUnit i * f y) (F' i x) x :=
    fun x hx i => (((hdh x hx).mul_const' (quaternionUnit i)).mul' (hdf x hx)).differentiableAt.hasFDerivAt
  have hval : ∀ x ∈ U, ∀ i v, F' i x v =
      h x * quaternionUnit i * fderiv ℝ f x v + fderiv ℝ h x v * quaternionUnit i * f x :=
    fun x hx i v => by
      have : HasFDerivAt (fun y => h y * quaternionUnit i * f y) ((h x * quaternionUnit i) • fderiv ℝ f x +
          MulOpposite.op (f x) • MulOpposite.op (quaternionUnit i) • fderiv ℝ h x) x :=
        ((hdh x hx).mul_const' (quaternionUnit i)).mul' (hdf x hx)
      show fderiv ℝ (fun y => h y * quaternionUnit i * f y) x v = _
      rw [this.fderiv]
      simp [mul_assoc]
  have hsum : ∀ x ∈ U, ∑ i, F' i x (Pi.single i 1) =
      quaternionRightDirac h x * f x + h x * quaternionDirac f x := fun x hx => by
    rw [quaternionRightDirac_eq_sum, quaternionDirac_eq_sum, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hval x hx, add_comm, mul_assoc (h x)]
  have hcont : ContinuousOn (fun x => quaternionRightDirac h x * f x + h x * quaternionDirac f x) U := by
    have hdhc : ContinuousOn (fun x => fderiv ℝ h x) U := hh.continuousOn_fderiv_of_isOpen hU le_rfl
    have hdfc : ContinuousOn (fun x => fderiv ℝ f x) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
    have : ContinuousOn (fun x => ∑ i, (h x * quaternionUnit i * fderiv ℝ f x (Pi.single i 1) +
        fderiv ℝ h x (Pi.single i 1) * quaternionUnit i * f x)) U :=
      continuousOn_finsetSum _ fun i _ =>
        ((hh.continuousOn.mul continuousOn_const).mul (hdfc.clm_apply continuousOn_const)).add
          (((hdhc.clm_apply continuousOn_const).mul continuousOn_const).mul hf.continuousOn)
    exact this.congr fun x hx => by
      rw [← hsum x hx]
      exact Finset.sum_congr rfl fun i _ => hval x hx i _
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' a b hab
    (fun i x => h x * quaternionUnit i * f x) F' ∅ countable_empty
    (fun i => ((hh.continuousOn.mono hsub).mul continuousOn_const).mul (hf.continuousOn.mono hsub))
    (fun x hx i => hF' x (hsub ⟨fun j => (hx.1 j trivial).1.le, fun j => (hx.1 j trivial).2.le⟩) i)
    (((hcont.mono hsub).integrableOn_compact isCompact_Icc).congr_fun
      (fun x hx => (hsum x (hsub hx)).symm) measurableSet_Icc)
  rw [setIntegral_congr_fun measurableSet_Icc fun x hx => (hsum x (hsub hx)).symm, hdiv]
  rfl

/-! ## Morera's theorem, through `ℍ ↪ Cl_{0,3} ↪ Cl_{0,4}` -/

/-- `q ↦ 𝔈(e₀ Φ(σ q))`, injective. -/
def quaternionFluxCoord : ℍ →L[ℝ] EuclideanCliffordCoordinates 4 :=
  LinearMap.toContinuousLinearMap ((𝔈 4).toLinearMap ∘ₗ
    LinearMap.mulLeft ℝ (ckAxisGen 3) ∘ₗ (ckToVector 3) ∘ₗ quaternionCorner)

theorem quaternionFluxCoord_apply (q : ℍ) :
    quaternionFluxCoord q = 𝔈 4 (ckAxisGen 3 * ckToVector 3 (quaternionCorner q)) := rfl

theorem quaternionFluxCoord_injective : Function.Injective quaternionFluxCoord := by
  intro p q h
  rw [quaternionFluxCoord_apply, quaternionFluxCoord_apply] at h
  have h1 := congrArg (ckAxisGen 3 * ·) ((𝔈 4).injective h)
  simp only [← mul_assoc, ckAxisGen_mul_self, neg_one_mul, neg_inj] at h1
  exact quaternionCorner_injective (ckToVector_injective h1)

/-- `eᵢ Φ(σ q) = e₀ Φ(σ(eᵢ q))` in `Cl_{0,4}`, `eᵢ` the generator `i` of `Cl_{0,4}` and the unit `i`
of `ℍ`, `e₀ = 1` in `ℍ`. -/
theorem cliffordCoordinateMulι_quaternionVectorCoord (i : Fin 4) (q : ℍ) :
    cliffordCoordinateMulι i (quaternionVectorCoord q) = quaternionFluxCoord (quaternionUnit i * q) := by
  have h := ckVectorAlgHom_mul_ι_mul_ckToVector (n := 3) 1 (quaternionCorner q) (standardBasisVector i)
  simp only [map_one, one_mul] at h
  rw [mul_quaternionCorner, quaternionCornerHom_ckParavectorPoint] at h
  have hu : quaternionPoint (standardBasisVector i) = quaternionUnit i := by
    fin_cases i <;> ext <;> simp [quaternionPoint, standardBasisVector, quaternionUnit]
  rw [hu] at h
  rw [quaternionFluxCoord_apply, quaternionVectorCoord_apply, cliffordCoordinateMulι]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, LinearEquiv.symm_apply_apply, LinearMap.mulLeft_apply]
  rw [h, ckToVector_apply, mul_neg, ← mul_assoc, ckAxisGen_mul_self, neg_one_mul, neg_neg]

theorem integrableOn_quaternion_face {a b : EuclideanPoint 4} {f : EuclideanPoint 4 → ℍ}
    (hf : ContinuousOn f (Icc a b)) (i : Fin 4) {c : ℝ} (hc : c ∈ Icc (a i) (b i)) :
    IntegrableOn (fun x => f (i.insertNth c x)) (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :=
  integrableOn_face (n := 3) hf i hc

/-- **The flux through the box, read in `Cl_{0,4}`**: `∫_{∂I} dσ Φ(σ f) = e₀ Φ(σ ∫_{∂I} dσ f)`. -/
theorem boxFlux_quaternionVectorCoord {a b : EuclideanPoint 4} (hab : a ≤ b)
    {f : EuclideanPoint 4 → ℍ} (hf : ContinuousOn f (Icc a b)) :
    boxFlux (n := 3) a b (fun y => quaternionVectorCoord (f y)) =
      quaternionFluxCoord (quaternionBoxFlux a b f) := by
  simp only [boxFlux, quaternionBoxFlux, quaternionBoxFluxMul, one_mul, map_sum, map_sub]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb := integrableOn_quaternion_face hf i ⟨hab i, le_rfl⟩
  have ha := integrableOn_quaternion_face hf i ⟨le_rfl, hab i⟩
  have e1 : ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), quaternionUnit i * f (i.insertNth (b i) x) =
      quaternionUnit i * ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f (i.insertNth (b i) x) :=
    (ContinuousLinearMap.mul ℝ ℍ (quaternionUnit i)).integral_comp_comm hb
  have e2 : ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), quaternionUnit i * f (i.insertNth (a i) x) =
      quaternionUnit i * ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f (i.insertNth (a i) x) :=
    (ContinuousLinearMap.mul ℝ ℍ (quaternionUnit i)).integral_comp_comm ha
  rw [quaternionVectorCoord.integral_comp_comm hb, quaternionVectorCoord.integral_comp_comm ha,
    cliffordCoordinateMulι_quaternionVectorCoord, cliffordCoordinateMulι_quaternionVectorCoord, e1, e2]

theorem cliffordCoordinates_quaternionVectorForm (f : EuclideanPoint 4 → ℍ) :
    cliffordCoordinates (quaternionVectorForm f) = fun y => quaternionVectorCoord (f y) := by
  funext y; simp [quaternionVectorForm, quaternionVectorCoord_apply]

/-- **Morera's theorem** [BraMor, Proposition 3.1]: `f` continuous on an open `U` with vanishing
flux `∫_{∂I} dσ f` through every box `I ⊆ U` is smooth and left monogenic there. -/
theorem quaternion_morera {U : Set (EuclideanPoint 4)} (hU : IsOpen U) {f : EuclideanPoint 4 → ℍ}
    (hf : ContinuousOn f U)
    (hflux : ∀ a b, a ≤ b → Icc a b ⊆ U → quaternionBoxFlux a b f = 0) :
    ContDiffOn ℝ ∞ f U ∧ EqOn (quaternionDirac f) 0 U := by
  have hV := smoothMonogenicOnNhd_of_boxFlux_eq_zero (n := 3) (by norm_num)
    (f := quaternionVectorForm f) hU (by
      rw [cliffordCoordinates_quaternionVectorForm]
      exact quaternionVectorCoord.continuous.comp_continuousOn hf) fun a b hab hsub => by
      rw [cliffordCoordinates_quaternionVectorForm, boxFlux_quaternionVectorCoord hab (hf.mono hsub),
        hflux a b hab hsub, map_zero]
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hU).1 hV
  rw [cliffordSmoothOn_iff, cliffordCoordinates_quaternionVectorForm] at hs
  have hfs : ContDiffOn ℝ ∞ f U :=
    (quaternionVectorCoordInv.contDiff.comp_contDiffOn hs).congr fun y _ => by
      simp [quaternionVectorCoordInv_apply]
  refine ⟨hfs, fun x hx => ?_⟩
  have hdiff : DifferentiableAt ℝ (fun y => 𝔈 3 (quaternionCorner (f y))) x := by
    have := ((quaternionCornerCoord.contDiff.comp_contDiffOn hfs).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
    simpa [quaternionCornerCoord_apply] using this
  have h := smoothDirac_ckToVector (n := 3) hdiff
  rw [ckPointDirac_quaternionCorner] at h
  have h0 := hD hx
  change smoothDirac (fun y => ckToVector 3 (quaternionCorner (f y))) x = 0 at h0
  rw [h] at h0
  show quaternionDirac f x = 0
  apply quaternionCorner_injective
  rw [map_zero]
  exact ckVectorAlgHom_injective (by rw [map_zero]; exact h0)

end CliffordAnalysis

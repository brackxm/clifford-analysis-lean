/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.PlaneGeometricAlgebra
public import CliffordAnalysis.CK.RieszSystem
public import CliffordAnalysis.Smooth.Euler

/-!
# The Dirac operator of the geometric algebra `ℝ_{2,0}`

On `ℝ_{2,0}`-valued functions of the plane (`Euclidean/PlaneGeometricAlgebra.lean`):

* `planeConj_planeTransfer` — the transfer `ψ : Cl_{0,2} → ℝ_{2,0}` intertwines the conjugations,
  through the basis expansion `planeTransfer_eq_of_basis`;
* `planePartial`, `planeDirac`, `planeRightDirac`, `planeLaplacian` — the partial derivatives
  (coordinatewise in the basis `ψ(e_A)`), the Dirac operator `∂ = e₁∂ₓ + e₂∂_y` from both sides,
  and the Laplacian of `ℝ_{2,0}`-valued functions; `planeDirac_planeTransfer` — `∂(ψg) = ψ(∂ĝ)`;
  `planeDirac_planeDirac` — **`∂² = Δ`**; `planeConj_planeDirac` — `(∂f)‾ = −f̄∂`;
  `planeDirac_eq_polar` — `∂ = ω∂_r + (1/r)ωe₁₂∂_α`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra
open scoped ContDiff Laplacian

open ClassicalAnalysis

namespace CliffordAnalysis

local notation "𝐠" => euclideanCliffordGenerator

/-! ### The transfer and the conjugations -/

theorem planeTransfer_eq_of_basis (a : EuclideanCliffordAlgebra 2) :
    a = (euclideanCliffordBasis 2).repr a ∅ • (1 : EuclideanCliffordAlgebra 2) +
      (euclideanCliffordBasis 2).repr a {0} • 𝐠 0 + (euclideanCliffordBasis 2).repr a {1} • 𝐠 1 +
        (euclideanCliffordBasis 2).repr a {0, 1} • (𝐠 0 * 𝐠 1) := by
  conv_lhs => rw [← (euclideanCliffordBasis 2).sum_repr a]
  rw [show (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, euclideanCliffordBasis_empty, euclideanCliffordGenerator_mul_of_lt
      (by decide)]
  simp only [euclideanCliffordBasis_singleton, euclideanCliffordGenerator]
  abel

/-- `ψ` intertwines the conjugations of `Cl_{0,2}` and `ℝ_{2,0}`. -/
theorem planeConj_planeTransfer (a : EuclideanCliffordAlgebra 2) :
    planeConj (planeTransfer a) = planeTransfer (cliffordConj a) := by
  rw [planeTransfer_eq_of_basis a]
  have hc : ∀ j : Fin 2, cliffordConj (𝐠 j) = -𝐠 j := fun j => cliffordConj_ι _
  simp only [map_add, map_smul, sigTransfer_one, planeTransfer_gen,
    planeTransfer_gen_zero_mul_one, planeConj_one, planeConj_planeGen, map_neg, planeConj_mul,
    cliffordConj_mul, cliffordConj_one, hc, neg_mul_neg, gen_one_mul_zero, planeGen_one_mul_zero]

/-! ### The Dirac operator of `ℝ_{2,0}` -/

/-- **The partial derivative `∂ⱼ`** of an `ℝ_{2,0}`-valued function, coordinatewise in the basis
`ψ(e_A)` (`smoothPartial` read through `ψ`). -/
def planePartial (j : Fin 2) (f : EuclideanPoint 2 → PlaneAlgebra) : EuclideanPoint 2 → PlaneAlgebra :=
  fun x => planeTransfer (smoothPartial j (fun y => planeTransfer.symm (f y)) x)

/-- **The Dirac operator `∂ = e₁∂ₓ + e₂∂_y` of `ℝ_{2,0}`**, acting from the left. -/
def planeDirac (f : EuclideanPoint 2 → PlaneAlgebra) : EuclideanPoint 2 → PlaneAlgebra :=
  fun x => ∑ j, planeGen j * planePartial j f x

/-- The Dirac operator acting from the right, `f∂ = ∂ₓf e₁ + ∂_yf e₂`. -/
def planeRightDirac (f : EuclideanPoint 2 → PlaneAlgebra) : EuclideanPoint 2 → PlaneAlgebra :=
  fun x => ∑ j, planePartial j f x * planeGen j

/-- The Laplacian `Δ = ∂ₓ² + ∂_y²` of an `ℝ_{2,0}`-valued function, coordinatewise. -/
def planeLaplacian (f : EuclideanPoint 2 → PlaneAlgebra) : EuclideanPoint 2 → PlaneAlgebra :=
  fun x => planeTransfer (smoothLaplacian (fun y => planeTransfer.symm (f y)) x)

theorem planePartial_planeTransfer (j : Fin 2) (g : EuclideanPoint 2 → EuclideanCliffordAlgebra 2) :
    planePartial j (fun y => planeTransfer (g y)) = fun x => planeTransfer (smoothPartial j g x) := by
  funext x; simp [planePartial]

/-- `∂ⱼ` commutes with a linear map of `ℝ_{2,0}`. -/
theorem planePartial_comp_linearMap (j : Fin 2) (L : PlaneAlgebra →ₗ[ℝ] PlaneAlgebra)
    {f : EuclideanPoint 2 → PlaneAlgebra} {x : EuclideanPoint 2}
    (hf : DifferentiableAt ℝ (cliffordCoordinates fun y => planeTransfer.symm (f y)) x) :
    planePartial j (fun y => L (f y)) x = L (planePartial j f x) := by
  have h := smoothPartial_comp_linearMap_apply j
    (planeTransfer.symm.toLinearMap ∘ₗ L ∘ₗ planeTransfer.toLinearMap) hf
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply] at h
  simp only [planePartial, h, LinearEquiv.apply_symm_apply]

/-- **`∂(ψg) = ψ(∂ĝ)`**: the Dirac operator of `ℝ_{2,0}` read in `Cl_{0,2}`. -/
theorem planeDirac_planeTransfer {g : EuclideanPoint 2 → EuclideanCliffordAlgebra 2}
    {x : EuclideanPoint 2} (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) :
    planeDirac (fun y => planeTransfer (g y)) x =
      planeTransfer (smoothDirac (fun y => involute (g y)) x) := by
  simp only [planeDirac, planePartial_planeTransfer, smoothDirac, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp := smoothPartial_comp_linearMap_apply j involute.toLinearMap hg
  simp only [AlgHom.toLinearMap_apply] at hp
  rw [hp, smul_eq_mul,
    show ι (euclideanQuadraticForm 2) (standardBasisVector j) = 𝐠 j from rfl, planeTransfer_gen_mul,
    involute_involute]

/-- **`∂² = Δ`** in `ℝ_{2,0}` (in `Cl_{0,2}`, `∂² = −Δ`). -/
theorem planeDirac_planeDirac {f : EuclideanPoint 2 → PlaneAlgebra}
    (hf : CliffordSmooth fun y => planeTransfer.symm (f y)) :
    planeDirac (planeDirac f) = planeLaplacian f := by
  set g := fun y => planeTransfer.symm (f y) with hgdef
  have hfg : f = fun y => planeTransfer (g y) := funext fun y => by simp [g]
  have hg' : CliffordSmooth fun y => involute (g y) := hf.comp_linearMap involute.toLinearMap
  have h1 : planeDirac f = fun x => planeTransfer (smoothDirac (fun y => involute (g y)) x) := by
    funext x; rw [hfg]; exact planeDirac_planeTransfer (hf.differentiable_cliffordCoordinates x)
  have h2 : (fun x => involute (smoothDirac (fun y => involute (g y)) x)) =
      fun x => -smoothDirac g x := by
    funext x
    simp only [smoothDirac, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp := smoothPartial_comp_linearMap_apply j involute.toLinearMap
      (hf.differentiable_cliffordCoordinates x)
    simp only [AlgHom.toLinearMap_apply] at hp
    rw [hp, smul_eq_mul, smul_eq_mul, map_mul, involute_involute, involute_ι, neg_mul]
  funext x
  rw [h1, planeDirac_planeTransfer (hg'.smoothDirac.differentiable_cliffordCoordinates x), h2,
    smoothDirac_neg_apply (hf.smoothDirac.differentiable_cliffordCoordinates x), smoothDirac_sq hf]
  simp [planeLaplacian, g]

/-- **`P_p = ∂S_{p+1}` is monogenic** in `ℝ_{2,0}` for a smooth harmonic `S_{p+1}`: `∂P_p = ∂²S =
ΔS = 0`. -/
theorem planeDirac_planeDirac_scalar {q : EuclideanSpace ℝ (Fin 2) → ℝ} (hq : ContDiff ℝ ∞ q)
    (hΔ : Δ q = 0) :
    planeDirac (planeDirac fun y => q ((euclideanSpaceEquiv 2).symm y) • (1 : PlaneAlgebra)) = 0 := by
  have hs : (fun y => planeTransfer.symm (q ((euclideanSpaceEquiv 2).symm y) • (1 : PlaneAlgebra))) =
      fun y => algebraMap ℝ (EuclideanCliffordAlgebra 2) (q ((euclideanSpaceEquiv 2).symm y)) := by
    funext y
    rw [map_smul, show planeTransfer.symm 1 = 1 by rw [LinearEquiv.symm_apply_eq, sigTransfer_one],
      Algebra.algebraMap_eq_smul_one]
  have hsm : CliffordSmooth fun y =>
      planeTransfer.symm (q ((euclideanSpaceEquiv 2).symm y) • (1 : PlaneAlgebra)) := by
    rw [hs]
    show ContDiff ℝ ∞ fun y => euclideanCliffordCoordinateEquiv 2
      (algebraMap ℝ _ (q ((euclideanSpaceEquiv 2).symm y)))
    simp only [Algebra.algebraMap_eq_smul_one, map_smul]
    exact (hq.comp (euclideanSpaceEquiv 2).symm.contDiff).smul contDiff_const
  rw [planeDirac_planeDirac hsm]
  funext z
  rw [planeLaplacian, hs, smoothLaplacian_algebraMap_comp_symm (hq.contDiffAt.of_le (by norm_num)),
    hΔ]
  simp

/-- **`(∂f)‾ = −f̄∂`**: `f` is left monogenic iff `f̄` is right monogenic. -/
theorem planeConj_planeDirac {f : EuclideanPoint 2 → PlaneAlgebra} {x : EuclideanPoint 2}
    (hf : DifferentiableAt ℝ (cliffordCoordinates fun y => planeTransfer.symm (f y)) x) :
    planeConj (planeDirac f x) = -planeRightDirac (fun y => planeConj (f y)) x := by
  simp only [planeDirac, planeRightDirac, map_sum, ← Finset.sum_neg_distrib,
    planePartial_comp_linearMap _ planeConj hf, planeConj_mul, planeConj_planeGen, mul_neg]

/-- **`∂ = ω∂_r + (1/r)ωe₁₂∂_α`** at `x = rω ≠ 0`, `∂_r = ω₁∂ₓ + ω₂∂_y`, `∂_α = x∂_y − y∂ₓ`. -/
theorem planeDirac_eq_polar (f : EuclideanPoint 2 → PlaneAlgebra) {x : EuclideanPoint 2}
    {r : ℝ} (hr : r ^ 2 = x 0 ^ 2 + x 1 ^ 2) (hr0 : r ≠ 0) :
    planeDirac f x = planeVec (r⁻¹ • x) * ((r⁻¹ * x 0) • planePartial 0 f x +
        (r⁻¹ * x 1) • planePartial 1 f x) +
      r⁻¹ • (planeVec (r⁻¹ • x) * planeBivector *
        (x 0 • planePartial 1 f x - x 1 • planePartial 0 f x)) := by
  have hω : planeVec (r⁻¹ • x) * planeVec (r⁻¹ • x) = 1 := by
    have h1 : (r⁻¹ * x 0) ^ 2 + (r⁻¹ * x 1) ^ 2 = 1 := by
      rw [mul_pow, mul_pow, ← mul_add, ← hr, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr0)]
    rw [planeVec_mul_self]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h1, one_smul]
  have hD : planeDirac f x = planeVec (r⁻¹ • x) * (planeVec (r⁻¹ • x) * planeDirac f x) := by
    rw [← mul_assoc, hω, one_mul]
  rw [hD]
  simp only [planeDirac, Fin.sum_univ_two, planeVec_eq_sum, Pi.smul_apply, smul_eq_mul, add_mul,
    mul_add, smul_mul_assoc, mul_smul_comm, planeGen_mul_self_mul, planeGen_one_mul_zero_mul,
    planeBivector, mul_sub, smul_sub, planeGen_mul_self, smul_smul, mul_neg, mul_one, neg_mul]
  module

end CliffordAnalysis

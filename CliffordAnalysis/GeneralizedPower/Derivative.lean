/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.FueterSceGlobal
public import CliffordAnalysis.GeneralizedPower.Kelvin
public import CliffordAnalysis.Harmonic.WeightedAlmansi
public import CliffordAnalysis.CKSmooth.GeneralizedPowerPolynomial

/-!
# The derivatives of the generalized powers

[DSS92, III.2.3, Remarks 2.3.2 (6), p. 324]: the generalized powers are closed under `∂₀`. The
derivative `∂₀ CK(f)` of a CK extension is monogenic
(`SmoothCKMonogenicOnNhd.smoothCKTimeDerivative`) and equals `−D f` on `x₀ = 0`
(`smoothCKTimeDerivative_zero_fst`), so it is `CK(−D f)`; with
`D(|x|^α Pₖ) = α |x|^{α−2} x Pₖ` and `D(x |x|^β Pₖ) = −(n + 2k + β) |x|^β Pₖ` this gives, on
`{|x₀| < |x|}` for `n ≥ 2`,

`∂₀ CK(|x|^α Pₖ) = −α CK(x |x|^{α−2} Pₖ)`   (`eqOn_smoothCKTimeDerivative_innerGeneralizedPower`),
`∂₀ CK(x |x|^β Pₖ) = (n + 2k + β) CK(|x|^β Pₖ)`
  (`eqOn_smoothCKTimeDerivative_outerGeneralizedPower`),

the source's `∂ₓ` acting on `(Iω)^α Pₖ` by the factors `G_k(α)`, read through
`∂₀ CK(f) = −CK(∂ₓ f)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- On `x₀ = 0` the time derivative of a monogenic function is `−D` of its restriction. -/
theorem smoothCKTimeDerivative_zero_fst {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hF : SmoothCKMonogenicAt F (0, x)) :
    smoothCKTimeDerivative F (0, x) = -smoothDirac (fun y => F (0, y)) x := by
  have h := hF.2
  rw [smoothCKDirac] at h
  exact eq_neg_of_add_eq_zero_left h

/-- **`∂₀ CK(|x|^α Pₖ) = −α CK(x |x|^{α−2} Pₖ)`** [DSS92, III.2.3, Remarks 2.3.2 (6), p. 324],
on `{|x₀| < |x|}`, `n ≥ 2`. -/
theorem eqOn_smoothCKTimeDerivative_innerGeneralizedPower (hn : 2 ≤ n) (α : ℝ) {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k) :
    EqOn (smoothCKTimeDerivative (innerGeneralizedPower α k P))
      (fun p => (-α) • outerGeneralizedPower (α - 2) k P p)
          (axialDomain n generalizedPowerDomain) := by
  obtain ⟨-, hmono⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  have hQ := polynomialMonogenic_realize_smoothMonogenic hmono
  have hΩ := isOpen_axialDomain (n := n) isOpen_generalizedPowerDomain
  have hF := smoothCKMonogenicOnNhd_innerGeneralizedPower α hP
  refine eqOn_of_smoothCKMonogenicOnNhd (by omega) hΩ
      (isPreconnected_axialDomain_generalizedPowerDomain hn)
    (hF.smoothCKTimeDerivative (by omega) hΩ)
    ((smoothCKMonogenicOnNhd_outerGeneralizedPower (α - 2) hP).const_smul hΩ _) hΩ subset_rfl
    (generalizedPowerDomain_point_mem (by omega)) rfl ?_
  rintro ⟨t, x⟩ hp ht
  simp only at ht
  subst ht
  have hx : x ≠ 0 := fun h => by
    have := (mem_axialDomain_generalizedPowerDomain.1 hp).1
    simp [h, euclideanSqNorm, euclideanNormSq] at this
  rw [smoothCKTimeDerivative_zero_fst (hF _ hp)]
  have hfun : (fun y => innerGeneralizedPower α k P (0, y)) =
      fun y => euclideanNormSq y ^ (α / 2) • cliffordPolynomialRealize n P y := by
    funext y
    rw [innerGeneralizedPower_zero_fst]
  rw [hfun, smoothDirac_rpow_smul_apply hx ((hQ.1.differentiable (by simp)) x), hQ.2,
    Pi.zero_apply, smul_zero, add_zero, outerGeneralizedPower_zero_fst, smul_smul, ← neg_smul]
  congr 1
  rw [show (α - 2) / 2 = α / 2 - 1 by ring]
  ring

/-- **`∂₀ CK(x |x|^β Pₖ) = (n + 2k + β) CK(|x|^β Pₖ)`** [DSS92, III.2.3, Remarks 2.3.2 (6),
p. 324], on `{|x₀| < |x|}`, `n ≥ 2`. -/
theorem eqOn_smoothCKTimeDerivative_outerGeneralizedPower (hn : 2 ≤ n) (β : ℝ) {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k) :
    EqOn (smoothCKTimeDerivative (outerGeneralizedPower β k P))
      (fun p => ((n : ℝ) + 2 * k + β) • innerGeneralizedPower β k P p)
          (axialDomain n generalizedPowerDomain) := by
  obtain ⟨hhom, hmono⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  have hQ := polynomialMonogenic_realize_smoothMonogenic hmono
  have hΩ := isOpen_axialDomain (n := n) isOpen_generalizedPowerDomain
  have hF := smoothCKMonogenicOnNhd_outerGeneralizedPower β hP
  refine eqOn_of_smoothCKMonogenicOnNhd (by omega) hΩ
      (isPreconnected_axialDomain_generalizedPowerDomain hn)
    (hF.smoothCKTimeDerivative (by omega) hΩ)
    ((smoothCKMonogenicOnNhd_innerGeneralizedPower β hP).const_smul hΩ _) hΩ subset_rfl
    (generalizedPowerDomain_point_mem (by omega)) rfl ?_
  rintro ⟨t, x⟩ hp ht
  simp only at ht
  subst ht
  have hs : 0 < euclideanSqNorm x := (mem_axialDomain_generalizedPowerDomain.1 hp).1
  have hx : x ≠ 0 := fun h => by simp [h, euclideanSqNorm, euclideanNormSq] at hs
  rw [smoothCKTimeDerivative_zero_fst (hF _ hp)]
  have hfun : (fun y => outerGeneralizedPower β k P (0, y)) =
      fun y => euclideanNormSq y ^ (β / 2) • smoothPosition (cliffordPolynomialRealize n P) y := by
    funext y
    rw [outerGeneralizedPower_zero_fst]
    rfl
  have hX := cliffordSmooth_smoothPosition hQ.1
  have hDX : smoothDirac (smoothPosition (cliffordPolynomialRealize n P)) x =
      (-((n : ℝ) + 2 * k)) • cliffordPolynomialRealize n P x := by
    have h := smoothDirac_smoothPosition_add (x := x) ((hQ.1.differentiable (by simp)) x)
    rw [hQ.2, Pi.zero_apply, mul_zero, add_zero,
      smoothEuler_cliffordPolynomialRealize_of_mem_homogeneous hhom] at h
    rw [h]
    module
  rw [hfun, smoothDirac_rpow_smul_apply hx ((hX.differentiable (by simp)) x), hDX,
    innerGeneralizedPower_zero_fst]
  simp only [smoothPosition]
  rw [← mul_assoc, ι_mul_ι_self, smul_mul_assoc, one_mul, smul_smul, smul_smul, ← add_smul,
    ← neg_smul, smul_smul]
  congr 1
  rw [show euclideanNormSq x ^ (β / 2 - 1) = euclideanNormSq x ^ (β / 2) * (euclideanNormSq x)⁻¹ by
    rw [Real.rpow_sub_one hs.ne', div_eq_mul_inv]]
  have : euclideanNormSq x ≠ 0 := hs.ne'
  field_simp
  ring

end CliffordAnalysis

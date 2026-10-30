/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CKInversion
public import CliffordAnalysis.CKSmooth.GeneralizedPower

/-!
# The inversion of the generalized powers

[DSS92, III.2.3, Remarks 2.3.2 (3), pp. 322–323]. The inversion `J f(x) = x̄/|x|^{n+1} f(−x̄/|x|²)`
is the Kelvin inversion of `FunctionTheory/CKInversion.lean` after the point reflection `x ↦ −x`,
which keeps monogenicity up to sign (`smoothCKDirac_comp_neg`), so `J` keeps monogenicity and maps
`{|x₀| < |x|}` to itself. On `x₀ = 0` it sends `|x|^α Pₖ(x)` to `−x |x|^{−n−1−α−2k} Pₖ(x)` and `x
|x|^β Pₖ(x)` to `|x|^{−n−1−β−2k} Pₖ(x)`, so by the uniqueness of the CK extensions
(`CKSmooth/GeneralizedPower.lean`), for `n ≥ 2`,

`J [CK(|x|^α Pₖ)] = −CK(x |x|^{−n−1−α−2k} Pₖ)`
  (`eqOn_ckReflectedInversion_innerGeneralizedPower`), `J [CK(x |x|^β Pₖ)] = CK(|x|^{−n−1−β−2k} Pₖ)`
    (`eqOn_ckReflectedInversion_outerGeneralizedPower`),

the source's (2.11), `q_{−m−α,k,m} = −p̃_{α,k,m}` and `p_{−m−α,k,m} = q̃_{α,k,m}`, in the
normalization `Pₖ(x) = |x|ᵏ Pₖ(ω)` of the library. With the point reflection alone, the CK
extension of `(−ω)^α Pₖ` is `(−1)ᵏ X_k^α(−x) Pₖ` (`eqOn_generalizedPower_comp_neg`, Remarks
2.3.2 (4)).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## The point reflection -/

/-- `(∂₀ + D)(f(−·))(p) = −((∂₀ + D) f)(−p)`. -/
theorem smoothCKDirac_comp_neg {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hf : DifferentiableAt ℝ (ckCoordinates f) (-p)) :
    smoothCKDirac (fun q => f (-q)) p = -smoothCKDirac f (-p) := by
  have hneg : HasFDerivAt (fun q : ℝ × EuclideanPoint n => -q)
      (-ContinuousLinearMap.id ℝ (ℝ × EuclideanPoint n)) p := (hasFDerivAt_id p).neg
  have hd : DifferentiableAt ℝ (ckCoordinates fun q => f (-q)) p := by
    change DifferentiableAt ℝ (ckCoordinates f ∘ fun q => -q) p
    exact hf.comp p hneg.differentiableAt
  rw [smoothCKDirac_eq_ckDirDeriv hd, smoothCKDirac_eq_ckDirDeriv hf,
    ckDirDeriv_comp (φ' := fun q => -q) hf hneg]
  simp only [neg_apply, ContinuousLinearMap.id_apply]
  rw [ckDirDeriv_neg, neg_add]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ckDirDeriv_comp (φ' := fun q => -q) hf hneg]
  simp only [neg_apply, ContinuousLinearMap.id_apply]
  rw [ckDirDeriv_neg, mul_neg]

/-- The point reflection keeps monogenicity. -/
theorem SmoothCKMonogenicAt.comp_neg {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hf : SmoothCKMonogenicAt f (-p)) :
    SmoothCKMonogenicAt (fun q => f (-q)) p := by
  refine ⟨?_, ?_⟩
  · change ContDiffAt ℝ ∞ (ckCoordinates f ∘ fun q => -q) p
    exact hf.1.comp p contDiffAt_id.neg
  · rw [smoothCKDirac_comp_neg (hf.1.differentiableAt (by simp)), hf.2, neg_zero]

/-! ## The inversion `J` on `{|x₀| < |x|}` -/

theorem neg_ckInversionMap_mem_generalizedPowerDomain {p : ℝ × EuclideanPoint n}
    (hp : p ∈ axialDomain n generalizedPowerDomain) : -ckInversionMap p ∈
        axialDomain n generalizedPowerDomain := by
  rw [mem_axialDomain_generalizedPowerDomain] at hp ⊢
  obtain ⟨hs, h1⟩ := hp
  have hρ : 0 < ckSqNorm p := by unfold ckSqNorm; positivity
  have h2 : (-ckInversionMap p).2 = (ckSqNorm p)⁻¹ • p.2 := by simp [ckInversionMap, ckConjMap]
  have hsq : euclideanSqNorm (-ckInversionMap p).2 = (ckSqNorm p)⁻¹ ^ 2 * euclideanSqNorm p.2 := by
    rw [h2]
    simp only [euclideanSqNorm, euclideanNormSq, Pi.smul_apply, smul_eq_mul, mul_pow,
      ← Finset.mul_sum]
  have hfst : (-ckInversionMap p).1 = -((ckSqNorm p)⁻¹ * p.1) := by
    simp [ckInversionMap, ckConjMap]
  rw [hsq, hfst]
  have hi : 0 < (ckSqNorm p)⁻¹ ^ 2 := by positivity
  refine ⟨mul_pos hi hs, ?_⟩
  rw [neg_sq, mul_pow]
  exact mul_lt_mul_of_pos_left h1 hi

/-- **`J` keeps monogenicity on `{|x₀| < |x|}`**. -/
theorem smoothCKMonogenicOnNhd_ckReflectedInversion
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : SmoothCKMonogenicOnNhd f (axialDomain n generalizedPowerDomain)) :
    SmoothCKMonogenicOnNhd (ckInversion fun q => f (-q))
        (axialDomain n generalizedPowerDomain) := by
  intro p hp
  have hp0 : p ≠ 0 := by
    rintro rfl
    have := (mem_axialDomain_generalizedPowerDomain.1 hp).1
    simp [euclideanSqNorm, euclideanNormSq] at this
  refine SmoothCKMonogenicAt.ckInversion hp0 ?_
  refine SmoothCKMonogenicAt.comp_neg ?_
  exact hf _ (neg_ckInversionMap_mem_generalizedPowerDomain hp)

/-! ## The boundary values -/

theorem ckCauchyKernel_zero_fst (x : EuclideanPoint n) :
    ckCauchyKernel n (0, x) = -(euclideanSqNorm x ^ (-((n : ℝ) + 1) / 2) • ιₙ x) := by
  simp [ckCauchyKernel, smoothAxial, ckKernelA, ckKernelB]

theorem neg_ckInversionMap_zero_fst (x : EuclideanPoint n) :
    -ckInversionMap ((0, x) : ℝ × EuclideanPoint n) = (0, (euclideanSqNorm x)⁻¹ • x) := by
  simp [ckInversionMap, ckConjMap, ckSqNorm]

/-- The value of `J f` on `x₀ = 0`. -/
theorem ckReflectedInversion_zero_fst (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint n) :
    ckInversion (fun q => f (-q)) (0, x) =
      -(euclideanSqNorm x ^ (-((n : ℝ) + 1) / 2) • ιₙ x) * f (0, (euclideanSqNorm x)⁻¹ • x) := by
  simp only [ckInversion]
  rw [ckCauchyKernel_zero_fst, neg_ckInversionMap_zero_fst]

theorem euclideanSqNorm_inv_smul {x : EuclideanPoint n} (hx : 0 < euclideanSqNorm x) :
    euclideanSqNorm ((euclideanSqNorm x)⁻¹ • x) = (euclideanSqNorm x)⁻¹ := by
  have h : euclideanSqNorm ((euclideanSqNorm x)⁻¹ • x) =
      (euclideanSqNorm x)⁻¹ ^ 2 * euclideanSqNorm x := by
    simp only [euclideanSqNorm, euclideanNormSq, Pi.smul_apply, smul_eq_mul, mul_pow,
      ← Finset.mul_sum]
  rw [h]
  field_simp

/-- **The inversion of the inner generalized powers** [DSS92, III.2.3, Remarks 2.3.2 (3), (2.11),
pp. 322–323], `n ≥ 2`: on `{|x₀| < |x|}`, `J [CK(|x|^α Pₖ)] = −CK(x |x|^{−n−1−α−2k} Pₖ)`. -/
theorem eqOn_ckReflectedInversion_innerGeneralizedPower (hn : 2 ≤ n) (α : ℝ) {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k) :
    EqOn (ckInversion fun q => innerGeneralizedPower α k P (-q))
      (fun p => -outerGeneralizedPower (-((n : ℝ) + 1) - α - 2 * k) k P p)
      (axialDomain n generalizedPowerDomain) := by
  obtain ⟨hhom, -⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  have hJ := smoothCKMonogenicOnNhd_ckReflectedInversion
      (smoothCKMonogenicOnNhd_innerGeneralizedPower α hP)
  have hJn : SmoothCKMonogenicOnNhd (fun p => -ckInversion
      (fun q => innerGeneralizedPower α k P (-q)) p)
      (axialDomain n generalizedPowerDomain) := by
    simpa [neg_one_smul] using hJ.const_smul (isOpen_axialDomain isOpen_generalizedPowerDomain) (-1)
  -- a point on `x₀ = 0` in the domain
  set e : EuclideanPoint n := Pi.single ⟨0, by omega⟩ 1
  have he : euclideanSqNorm e = 1 := by
    simp only [e, euclideanSqNorm, euclideanNormSq]
    rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => by simp [hj]) (by simp)]
    simp
  have hp₀ : ((0 : ℝ), e) ∈ axialDomain n generalizedPowerDomain := by
    rw [mem_axialDomain_generalizedPowerDomain, he]; norm_num
  have h := eqOn_outerGeneralizedPower (by omega) (-((n : ℝ) + 1) - α - 2 * k) hP
    (isOpen_axialDomain isOpen_generalizedPowerDomain)
        (isPreconnected_axialDomain_generalizedPowerDomain hn) subset_rfl
    (G := fun p => -ckInversion (fun q => innerGeneralizedPower α k P (-q)) p)
    hJn hp₀ rfl ?_
  · intro p hp
    have := h hp
    simp only at this
    show _ = -outerGeneralizedPower _ k P p
    rw [← this, neg_neg]
  · rintro ⟨t, x⟩ hp ht
    simp only at ht
    subst ht
    have hs : 0 < euclideanSqNorm x := (mem_axialDomain_generalizedPowerDomain.1 hp).1
    simp only
    rw [ckReflectedInversion_zero_fst, innerGeneralizedPower_zero_fst, euclideanSqNorm_inv_smul hs,
      cliffordPolynomialRealize_smul_of_mem_homogeneous hhom, neg_mul, neg_neg, smul_mul_smul_comm,
      mul_smul_comm, smul_smul]
    congr 1
    rw [Real.inv_rpow hs.le, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hs.le,
      ← Real.rpow_neg hs.le, ← Real.rpow_add hs, ← Real.rpow_add hs]
    congr 1
    ring

/-- **The inversion of the outer generalized powers** [DSS92, III.2.3, Remarks 2.3.2 (3), (2.11),
pp. 322–323], `n ≥ 2`: on `{|x₀| < |x|}`, `J [CK(x |x|^β Pₖ)] = CK(|x|^{−n−1−β−2k} Pₖ)`. -/
theorem eqOn_ckReflectedInversion_outerGeneralizedPower (hn : 2 ≤ n) (β : ℝ) {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k) :
    EqOn (ckInversion fun q => outerGeneralizedPower β k P (-q))
      (innerGeneralizedPower (-((n : ℝ) + 1) - β - 2 * k) k P)
          (axialDomain n generalizedPowerDomain) := by
  obtain ⟨hhom, -⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  have hJ := smoothCKMonogenicOnNhd_ckReflectedInversion
      (smoothCKMonogenicOnNhd_outerGeneralizedPower β hP)
  set e : EuclideanPoint n := Pi.single ⟨0, by omega⟩ 1
  have he : euclideanSqNorm e = 1 := by
    simp only [e, euclideanSqNorm, euclideanNormSq]
    rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => by simp [hj]) (by simp)]
    simp
  have hp₀ : ((0 : ℝ), e) ∈ axialDomain n generalizedPowerDomain := by
    rw [mem_axialDomain_generalizedPowerDomain, he]; norm_num
  refine eqOn_innerGeneralizedPower (by omega) _ hP
      (isOpen_axialDomain isOpen_generalizedPowerDomain)
    (isPreconnected_axialDomain_generalizedPowerDomain hn) subset_rfl hJ hp₀ rfl ?_
  rintro ⟨t, x⟩ hp ht
  simp only at ht
  subst ht
  have hs : 0 < euclideanSqNorm x := (mem_axialDomain_generalizedPowerDomain.1 hp).1
  simp only
  rw [ckReflectedInversion_zero_fst, outerGeneralizedPower_zero_fst, euclideanSqNorm_inv_smul hs,
    cliffordPolynomialRealize_smul_of_mem_homogeneous hhom, map_smul, smul_mul_smul_comm,
    mul_smul_comm]
  set ρ := euclideanSqNorm x
  have hXX : ιₙ x * (ιₙ x * cliffordPolynomialRealize n P x) =
      (-ρ) • cliffordPolynomialRealize n P x := by
    rw [← mul_assoc, ι_mul_ι_self, smul_mul_assoc, one_mul]
  rw [neg_mul, smul_mul_smul_comm, hXX, smul_smul, smul_neg, smul_smul, ← neg_smul]
  congr 1
  have e1 : ρ ^ ((-((n : ℝ) + 1) - β - 2 * k) / 2) =
      ρ ^ (-((n : ℝ) + 1) / 2) * ρ ^ (-(β / 2)) * (ρ ^ (k : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hs.le (k : ℝ), ← Real.rpow_add hs, ← Real.rpow_add hs]
    congr 1
    ring
  rw [e1, Real.rpow_natCast, Real.inv_rpow hs.le, Real.rpow_neg hs.le]
  have hρ : ρ ≠ 0 := hs.ne'
  rw [inv_pow]
  field_simp

/-! ## The reflected generalized power -/

/-- **The CK extension of `(−ω)^α Pₖ` is the reflected generalized power** [DSS92, III.2.3,
Remarks 2.3.2 (4), pp. 323–324], `n ≥ 2`: `(−1)ᵏ X_k^α(−x) Pₖ(−x)` is monogenic on
`{|x₀| < |x|}` and equals `cos(πα/2) CK(|x|^α Pₖ) − sin(πα/2) CK(x |x|^{α−1} Pₖ)`, the CK extension
of `(−ω)^α Pₖ = |x|^α (cos(πα/2) − ω sin(πα/2)) Pₖ`. -/
theorem eqOn_generalizedPower_comp_neg (hn : 2 ≤ n) (α : ℝ) {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) :
    EqOn (fun p => ((-1 : ℝ) ^ k) • generalizedPower α k P (-p))
      (fun p => Real.cos (Real.pi * α / 2) • innerGeneralizedPower α k P p -
        Real.sin (Real.pi * α / 2) • outerGeneralizedPower (α - 1) k P p)
            (axialDomain n generalizedPowerDomain) := by
  obtain ⟨hhom, -⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  have hΩ := isOpen_axialDomain (n := n) isOpen_generalizedPowerDomain
  have hneg : ∀ p ∈ axialDomain n generalizedPowerDomain, -p ∈
      axialDomain n generalizedPowerDomain := by
    intro p hp
    rw [mem_axialDomain_generalizedPowerDomain] at hp ⊢
    have h : euclideanSqNorm (-p.2) = euclideanSqNorm p.2 := by
      simp [euclideanSqNorm, euclideanNormSq]
    simpa [h, neg_sq] using hp
  have h₁ : SmoothCKMonogenicOnNhd (fun p => ((-1 : ℝ) ^ k) • generalizedPower α k P (-p))
      (axialDomain n generalizedPowerDomain) := by
    have h := fun p (hp : p ∈ axialDomain n generalizedPowerDomain) =>
      SmoothCKMonogenicAt.comp_neg ((smoothCKMonogenicOnNhd_generalizedPower α hP) _ (hneg p hp))
    exact (SmoothCKMonogenicOnNhd.const_smul hΩ (fun p hp => h p hp) _)
  have h₂ : SmoothCKMonogenicOnNhd (fun p => Real.cos (Real.pi * α / 2) •
      innerGeneralizedPower α k P p -
      Real.sin (Real.pi * α / 2) • outerGeneralizedPower (α - 1) k P p)
          (axialDomain n generalizedPowerDomain) :=
    ((smoothCKMonogenicOnNhd_innerGeneralizedPower α hP).const_smul hΩ _).sub hΩ
      ((smoothCKMonogenicOnNhd_outerGeneralizedPower (α - 1) hP).const_smul hΩ _)
  set e : EuclideanPoint n := Pi.single ⟨0, by omega⟩ 1
  have he : euclideanSqNorm e = 1 := by
    simp only [e, euclideanSqNorm, euclideanNormSq]
    rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => by simp [hj]) (by simp)]
    simp
  have hp₀ : ((0 : ℝ), e) ∈ axialDomain n generalizedPowerDomain := by
    rw [mem_axialDomain_generalizedPowerDomain, he]; norm_num
  refine eqOn_of_smoothCKMonogenicOnNhd (by omega) hΩ
      (isPreconnected_axialDomain_generalizedPowerDomain hn)
    h₁ h₂ hΩ subset_rfl hp₀ rfl ?_
  rintro ⟨t, x⟩ _ ht
  simp only at ht
  subst ht
  have hPneg :
      cliffordPolynomialRealize n P (-x) = ((-1 : ℝ) ^ k) • cliffordPolynomialRealize n P x := by
    rw [← cliffordPolynomialRealize_smul_of_mem_homogeneous hhom, neg_one_smul]
  have hsq : euclideanSqNorm (-x) = euclideanSqNorm x := by
    simp [euclideanSqNorm, euclideanNormSq]
  have h1 : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  simp only [Prod.neg_mk, neg_zero]
  rw [generalizedPower_zero_fst, innerGeneralizedPower_zero_fst, outerGeneralizedPower_zero_fst,
      hsq, hPneg,
    map_neg, neg_mul, mul_smul_comm, smul_add, smul_smul, smul_smul, smul_neg, smul_smul]
  set C := Real.cos (Real.pi * α / 2) * euclideanSqNorm x ^ (α / 2)
  set S := Real.sin (Real.pi * α / 2) * euclideanSqNorm x ^ ((α - 1) / 2)
  rw [show (-1 : ℝ) ^ k * C * (-1) ^ k = C by linear_combination C * h1, smul_neg, smul_smul,
    show (-1 : ℝ) ^ k * (S * (-1) ^ k) = S by linear_combination S * h1, ← mul_smul, ← mul_smul,
    sub_eq_add_neg]

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CKBiregularRepresentation
public import CliffordAnalysis.Harmonic.Riesz.RieszKernelComplex

/-!
# The Bochner–Martinelli kernels of the biregular setting

[BPbm] for the CK operators `D_x`, `D_y` on `ℝ^{n+1} × ℝ^{n+1} = ℝ^{2n+2}`: the kernels
`K₁(x, y) = ȳ/(ω_{2n+2}|(x, y)|^{2n+2})` (`ckBMKernelOne`) and
`K₂(x, y) = x̄/(ω_{2n+2}|(x, y)|^{2n+2})` (`ckBMKernelTwo`), not biregular, satisfy

`ω D_y K₁ = (n+1)/|(x, y)|^{2n+2} − (2n+2)|y|²/|(x, y)|^{2n+4}`,
`ω K₂ D_x = (n+1)/|(x, y)|^{2n+2} − (2n+2)|x|²/|(x, y)|^{2n+4}`

off the origin (`ckPointDirac_ckBMKernelOne`, `ckPointRightDirac_ckBMKernelTwo`), so that
`D_y K₁ + K₂ D_x = 0` and the Bochner–Martinelli form is closed
(`ckPointDirac_ckBMKernelOne_add_ckPointRightDirac_ckBMKernelTwo`, [BPbm, Proposition 2.1]). The
computation is general: `D(φ x̄) = (∇φ) x̄ + (n + 1)φ` and `(φ x̄)D = x̄ (∇φ) + (n + 1)φ` for a real
`φ` (`ckPointDirac_smul_ckParavectorConjLinear`, `ckPointRightDirac_smul_ckParavectorConjLinear`),
with `∇(|x|² + s)^m = 2m(|x|² + s)^{m−1} x` (`ckGradParavector_euclideanNormSq_add_zpow`) and
`x x̄ = x̄ x = |x|²`. The boundary integral of the Bochner–Martinelli formula is `ckBMFlux`.

The paper's own statements: `Literature/BrackxPincket1984BochnerMartinelli.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## `D` of `φ x̄` -/

/-- `∑ⱼ (∂ⱼφ) eⱼ`, `e₀ = 1`: the gradient of a real function as a paravector. -/
def ckGradParavector (φ : EuclideanPoint (n + 1) → ℝ) (x : EuclideanPoint (n + 1)) :
    EuclideanCliffordAlgebra n :=
  algebraMap ℝ _ (fderiv ℝ φ x (standardBasisVector 0)) +
    ∑ i : Fin n, fderiv ℝ φ x (standardBasisVector i.succ) • ιₙ (standardBasisVector i)

theorem ckPartial_smul_ckParavectorConjLinear {φ : EuclideanPoint (n + 1) → ℝ}
    {x : EuclideanPoint (n + 1)} (hφ : DifferentiableAt ℝ φ x) (j : Fin (n + 1)) :
    ckPartial j (fun z => φ z • ckParavectorConjLinear n z) x =
      fderiv ℝ φ x (standardBasisVector j) • ckParavectorConjLinear n x +
        φ x • ckParavectorConjLinear n (standardBasisVector j) := by
  have hd : HasFDerivAt (fun z => 𝔈 n (φ z • ckParavectorConjLinear n z))
      (φ x • ckParavectorConjCLM n + (fderiv ℝ φ x).smulRight (ckParavectorConjCLM n x)) x :=
    (hφ.hasFDerivAt.smul (ckParavectorConjCLM n).hasFDerivAt).congr_of_eventuallyEq
      (.of_forall fun z => by simp [ckParavectorConjCLM_apply])
  apply (𝔈 n).injective
  rw [coords_ckPartial, hd.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, ckParavectorConjCLM_apply, map_add, map_smul]
  abel

/-- **`D(φ x̄) = (∇φ) x̄ + (n + 1) φ`**, `∇φ = ∑ⱼ (∂ⱼφ) eⱼ`. -/
theorem ckPointDirac_smul_ckParavectorConjLinear {φ : EuclideanPoint (n + 1) → ℝ}
    {x : EuclideanPoint (n + 1)} (hφ : DifferentiableAt ℝ φ x) :
    ckPointDirac (fun z => φ z • ckParavectorConjLinear n z) x =
      ckGradParavector φ x * ckParavectorConjLinear n x +
        algebraMap ℝ _ (((n : ℝ) + 1) * φ x) := by
  simp only [ckPointDirac]
  simp_rw [ckPartial_smul_ckParavectorConjLinear hφ,
    ckParavectorConjLinear_standardBasisVector_zero,
    ckParavectorConjLinear_standardBasisVector_succ]
  have hι : ∀ i : Fin n, ιₙ (standardBasisVector i) * (φ x • -ιₙ (standardBasisVector i)) =
      φ x • (1 : EuclideanCliffordAlgebra n) := fun i => by
    rw [mul_smul_comm, mul_neg, gen_mul_gen_self, neg_neg]
  simp only [mul_add, hι, mul_smul_comm, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ckGradParavector, add_mul, Finset.sum_mul,
    smul_mul_assoc, Algebra.algebraMap_eq_smul_one, one_mul]
  rw [add_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  abel

/-- **`(φ x̄) D = x̄ (∇φ) + (n + 1) φ`**. -/
theorem ckPointRightDirac_smul_ckParavectorConjLinear {φ : EuclideanPoint (n + 1) → ℝ}
    {x : EuclideanPoint (n + 1)} (hφ : DifferentiableAt ℝ φ x) :
    ckPointRightDirac (fun z => φ z • ckParavectorConjLinear n z) x =
      ckParavectorConjLinear n x * ckGradParavector φ x +
        algebraMap ℝ _ (((n : ℝ) + 1) * φ x) := by
  simp only [ckPointRightDirac]
  simp_rw [ckPartial_smul_ckParavectorConjLinear hφ,
    ckParavectorConjLinear_standardBasisVector_zero,
    ckParavectorConjLinear_standardBasisVector_succ]
  have hι : ∀ i : Fin n, (φ x • -ιₙ (standardBasisVector i)) * ιₙ (standardBasisVector i) =
      φ x • (1 : EuclideanCliffordAlgebra n) := fun i => by
    rw [smul_mul_assoc, neg_mul, gen_mul_gen_self, neg_neg]
  simp only [add_mul, hι, smul_mul_assoc, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ckGradParavector, mul_add, Finset.mul_sum,
    mul_smul_comm, Algebra.algebraMap_eq_smul_one, mul_one]
  rw [one_mul, add_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  abel

/-! ## The radial factor -/

theorem ckParavectorPoint_mul_ckParavectorConjLinear (x : EuclideanPoint (n + 1)) :
    ckParavectorPoint x * ckParavectorConjLinear n x = algebraMap ℝ _ (euclideanNormSq x) := by
  have h := ckParavector_mul_conj ((x 0, Fin.tail x) : ℝ × EuclideanPoint n)
  rw [ckSqNorm_eq_euclideanNormSq, ckVectorPoint_apply, Fin.cons_self_tail] at h
  rw [ckParavectorConjLinear_apply]
  exact h

theorem ckParavectorConjLinear_mul_ckParavectorPoint (x : EuclideanPoint (n + 1)) :
    ckParavectorConjLinear n x * ckParavectorPoint x = algebraMap ℝ _ (euclideanNormSq x) := by
  have h := ckParavectorConj_mul ((x 0, Fin.tail x) : ℝ × EuclideanPoint n)
  rw [ckSqNorm_eq_euclideanNormSq, ckVectorPoint_apply, Fin.cons_self_tail] at h
  rw [ckParavectorConjLinear_apply]
  exact h

theorem fderiv_euclideanNormSq_add_zpow {s : ℝ} {x : EuclideanPoint (n + 1)}
    (hr : euclideanNormSq x + s ≠ 0) (m : ℤ) (j : Fin (n + 1)) :
    fderiv ℝ (fun z => (euclideanNormSq z + s) ^ m) x (standardBasisVector j) =
      m * (euclideanNormSq x + s) ^ (m - 1) * (2 * x j) := by
  have hψ : HasFDerivAt (fun z : EuclideanPoint (n + 1) => euclideanNormSq z + s)
      (∑ i, (2 • x i ^ (2 - 1)) • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (n + 1) => ℝ) i) x :=
    (hasFDerivAt_euclideanNormSq_sum x).add_const s
  have hg := (hasDerivAt_zpow m (euclideanNormSq x + s) (Or.inl hr)).comp_hasFDerivAt x hψ
  rw [show (fun z : EuclideanPoint (n + 1) => (euclideanNormSq z + s) ^ m) =
    (fun t : ℝ => t ^ m) ∘ fun z => euclideanNormSq z + s from rfl, hg.fderiv]
  simp [standardBasisVector, Pi.single_apply]

theorem differentiableAt_euclideanNormSq_add_zpow {s : ℝ} {x : EuclideanPoint (n + 1)}
    (hr : euclideanNormSq x + s ≠ 0) (m : ℤ) :
    DifferentiableAt ℝ (fun z => (euclideanNormSq z + s) ^ m) x := by
  have hg := (hasDerivAt_zpow m (euclideanNormSq x + s) (Or.inl hr)).comp_hasFDerivAt x
    ((hasFDerivAt_euclideanNormSq_sum x).add_const s)
  exact hg.differentiableAt

/-- `∇ (|x|² + s)^m = 2m (|x|² + s)^{m−1} x`, `x` the paravector. -/
theorem ckGradParavector_euclideanNormSq_add_zpow {s : ℝ} {x : EuclideanPoint (n + 1)}
    (hr : euclideanNormSq x + s ≠ 0) (m : ℤ) :
    ckGradParavector (fun z => (euclideanNormSq z + s) ^ m) x =
      (2 * m * (euclideanNormSq x + s) ^ (m - 1)) • ckParavectorPoint x := by
  simp only [ckGradParavector, fderiv_euclideanNormSq_add_zpow hr, ckParavectorPoint]
  have hι : ιₙ (Fin.tail x) = ∑ i : Fin n, x i.succ • ιₙ (standardBasisVector i) := by
    simp only [← map_smul, ← map_sum]
    congr 1
    conv_lhs => rw [← Finset.univ_sum_single (Fin.tail x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [standardBasisVector, Fin.tail]
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hι, smul_add, Finset.smul_sum, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, smul_smul]
  congr 1
  · ring_nf
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
    ring_nf

theorem ckGradParavector_const_mul (c : ℝ) {g : EuclideanPoint (n + 1) → ℝ}
    {x : EuclideanPoint (n + 1)} (hg : DifferentiableAt ℝ g x) :
    ckGradParavector (fun z => c * g z) x = c • ckGradParavector g x := by
  have h : fderiv ℝ (fun z => c * g z) x = c • fderiv ℝ g x := fderiv_const_mul hg c
  simp only [ckGradParavector, h, smul_apply, smul_eq_mul, map_mul,
    smul_add, Finset.smul_sum, mul_smul, Algebra.algebraMap_eq_smul_one, smul_one_mul]

/-! ## The kernels -/

/-- `|(x, y)|² = |x|² + |y|²`. -/
def ckBMRadiusSq (p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) : ℝ :=
  euclideanNormSq p.1 + euclideanNormSq p.2

/-- The area `ω_{2n+2}` of the unit sphere of `ℝ^{2n+2}`. -/
def ckBMArea (n : ℕ) : ℝ := (sphereMeasure (n + 1 + (n + 1))).real univ

/-- **The kernel** `K₁(x, y) = ȳ/(ω_{2n+2} |(x, y)|^{2n+2})` [BPbm, §2]. -/
def ckBMKernelOne (p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) :
    EuclideanCliffordAlgebra n :=
  ((ckBMArea n)⁻¹ * ckBMRadiusSq p ^ (-((n : ℤ) + 1))) • ckParavectorConjLinear n p.2

/-- **The kernel** `K₂(x, y) = x̄/(ω_{2n+2} |(x, y)|^{2n+2})` [BPbm, §2]. -/
def ckBMKernelTwo (p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) :
    EuclideanCliffordAlgebra n :=
  ((ckBMArea n)⁻¹ * ckBMRadiusSq p ^ (-((n : ℤ) + 1))) • ckParavectorConjLinear n p.1

/-- **`ω D_y K₁ = (n+1)/|(x, y)|^{2n+2} − (2n+2)|y|²/|(x, y)|^{2n+4}`**, a real function. -/
theorem ckPointDirac_ckBMKernelOne {p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)}
    (hp : ckBMRadiusSq p ≠ 0) :
    ckPointDirac (fun y => ckBMKernelOne (p.1, y)) p.2 =
      algebraMap ℝ _ ((ckBMArea n)⁻¹ * (2 * (-((n : ℝ) + 1)) *
        ckBMRadiusSq p ^ (-((n : ℤ) + 1) - 1) * euclideanNormSq p.2 +
          ((n : ℝ) + 1) * ckBMRadiusSq p ^ (-((n : ℤ) + 1)))) := by
  have hr : euclideanNormSq p.2 + euclideanNormSq p.1 ≠ 0 := by
    rw [add_comm]; exact hp
  have hd := differentiableAt_euclideanNormSq_add_zpow hr (-((n : ℤ) + 1))
  have hfun : (fun y => ckBMKernelOne (p.1, y)) = fun y =>
      ((ckBMArea n)⁻¹ * (euclideanNormSq y + euclideanNormSq p.1) ^ (-((n : ℤ) + 1))) •
        ckParavectorConjLinear n y := by
    funext y
    simp only [ckBMKernelOne, ckBMRadiusSq, add_comm (euclideanNormSq p.1)]
  rw [hfun, ckPointDirac_smul_ckParavectorConjLinear (hd.const_mul _),
    ckGradParavector_const_mul _ hd, ckGradParavector_euclideanNormSq_add_zpow hr, smul_smul,
    smul_mul_assoc, ckParavectorPoint_mul_ckParavectorConjLinear, Algebra.smul_def, ← map_mul,
    ← map_add, ckBMRadiusSq, add_comm (euclideanNormSq p.1)]
  congr 1
  push_cast
  ring

/-- **`ω K₂ D_x = (n+1)/|(x, y)|^{2n+2} − (2n+2)|x|²/|(x, y)|^{2n+4}`**, a real function. -/
theorem ckPointRightDirac_ckBMKernelTwo {p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)}
    (hp : ckBMRadiusSq p ≠ 0) :
    ckPointRightDirac (fun x => ckBMKernelTwo (x, p.2)) p.1 =
      algebraMap ℝ _ ((ckBMArea n)⁻¹ * (2 * (-((n : ℝ) + 1)) *
        ckBMRadiusSq p ^ (-((n : ℤ) + 1) - 1) * euclideanNormSq p.1 +
          ((n : ℝ) + 1) * ckBMRadiusSq p ^ (-((n : ℤ) + 1)))) := by
  have hr : euclideanNormSq p.1 + euclideanNormSq p.2 ≠ 0 := hp
  have hd := differentiableAt_euclideanNormSq_add_zpow hr (-((n : ℤ) + 1))
  simp only [ckBMKernelTwo, ckBMRadiusSq]
  rw [ckPointRightDirac_smul_ckParavectorConjLinear (hd.const_mul _),
    ckGradParavector_const_mul _ hd, ckGradParavector_euclideanNormSq_add_zpow hr, smul_smul,
    mul_smul_comm, ckParavectorConjLinear_mul_ckParavectorPoint, Algebra.smul_def, ← map_mul,
    ← map_add]
  congr 1
  push_cast
  ring

/-- **[BPbm, Proposition 2.1]**: in `ℝ^{2n+2} ∖ {0}`, `D_y K₁` and `K₂ D_x` are real and
`D_y K₁ + K₂ D_x = 0`, so the Bochner–Martinelli form `k = k₁ + k₂` is closed. -/
theorem ckPointDirac_ckBMKernelOne_add_ckPointRightDirac_ckBMKernelTwo
    {p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} (hp : ckBMRadiusSq p ≠ 0) :
    ckPointDirac (fun y => ckBMKernelOne (p.1, y)) p.2 +
      ckPointRightDirac (fun x => ckBMKernelTwo (x, p.2)) p.1 = 0 := by
  rw [ckPointDirac_ckBMKernelOne hp, ckPointRightDirac_ckBMKernelTwo hp, ← map_add]
  have h1 : ckBMRadiusSq p ^ (-((n : ℤ) + 1) - 1) * ckBMRadiusSq p =
      ckBMRadiusSq p ^ (-((n : ℤ) + 1)) := by
    rw [zpow_sub_one₀ hp, mul_assoc, inv_mul_cancel₀ hp, mul_one]
  have h2 : euclideanNormSq p.2 + euclideanNormSq p.1 = ckBMRadiusSq p := by
    rw [ckBMRadiusSq, add_comm]
  rw [show (ckBMArea n)⁻¹ * (2 * -((n : ℝ) + 1) * ckBMRadiusSq p ^ (-((n : ℤ) + 1) - 1) *
      euclideanNormSq p.2 + ((n : ℝ) + 1) * ckBMRadiusSq p ^ (-((n : ℤ) + 1))) +
      (ckBMArea n)⁻¹ * (2 * -((n : ℝ) + 1) * ckBMRadiusSq p ^ (-((n : ℤ) + 1) - 1) *
      euclideanNormSq p.1 + ((n : ℝ) + 1) * ckBMRadiusSq p ^ (-((n : ℤ) + 1))) =
      (ckBMArea n)⁻¹ * (2 * -((n : ℝ) + 1) * (ckBMRadiusSq p ^ (-((n : ℤ) + 1) - 1) *
        (euclideanNormSq p.2 + euclideanNormSq p.1)) +
        2 * ((n : ℝ) + 1) * ckBMRadiusSq p ^ (-((n : ℤ) + 1))) by ring, h2, h1]
  rw [show 2 * -((n : ℝ) + 1) * ckBMRadiusSq p ^ (-((n : ℤ) + 1)) +
      2 * ((n : ℝ) + 1) * ckBMRadiusSq p ^ (-((n : ℤ) + 1)) = 0 by ring, mul_zero, map_zero]

/-! ## The boundary integrals of [BPbm, §§2–3] -/

/-- A point of `ℝ^{2n+2}` as a pair `(u, v) ∈ ℝ^{n+1} × ℝ^{n+1}`. -/
def ckBMSplit (w : EuclideanSpace ℝ (Fin (n + 1 + (n + 1)))) :
    EuclideanPoint (n + 1) × EuclideanPoint (n + 1) :=
  (fun i => w (Fin.castAdd (n + 1) i), fun i => w (Fin.natAdd (n + 1) i))

/-- **The Bochner–Martinelli boundary integral** over the sphere `|(u, v) − c| = R` of `ℝ^{2n+2}`,
the forms `(−1)^{n+1} du ∧ dσ_v` and `dσ_u ∧ dv` read as `ν̃_v dS` and `ν̃_u dS`, `ν = (ν_u, ν_v)`
the outer normal: `∫ (f(q) ν̃_v K₁(q − z) + K₂(q − z) ν̃_u f(q)) dS(q)`
[BPbm, Theorems 2.3, 3.1]. -/
def ckBMFlux (c : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) (R : ℝ)
    (f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) : EuclideanCliffordCoordinates n :=
  ∫ w, R ^ (n + 1 + n) • 𝔈 n
    (f (c + R • ckBMSplit w) * ckParavectorPoint (ckBMSplit w).2 *
        ckBMKernelOne (c + R • ckBMSplit w - z) +
      ckBMKernelTwo (c + R • ckBMSplit w - z) * ckParavectorPoint (ckBMSplit w).1 *
        f (c + R • ckBMSplit w)) ∂sphereMeasure (n + 1 + (n + 1))

end CliffordAnalysis

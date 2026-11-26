/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HarmonicPotentialValues
public import ClassicalAnalysis.HalfSpace.PotentialDimThree
public import ClassicalAnalysis.HalfSpace.PotentialDimFour

/-!
# The chain of potentials in `ℝ³₊` and `ℝ⁴₊`

[BDeBDeS14b]. The chain of harmonic and monogenic potentials of [BDeBDeS14]
(`Hardy/HarmonicPotentialChain.lean`, `Hardy/HarmonicPotentialValues.lean`) in the low dimensions
`m = 2` (`ℝ³₊`) and `m = 3` (`ℝ⁴₊`), with the constants the paper prints; the explicit upstream
potentials are those of `ClassicalAnalysis/HalfSpace/PotentialDimThree.lean` and
`PotentialDimFour.lean`.

* `sphereAreaHS_two`, `sphereAreaHS_three` — `σ₃ = 4π`, `σ₄ = 2π²`;
* `halfSpacePairC`, `halfSpacePair` — **the `ℂ_{m+1}`-valued function `½f + ½ē₀g`** of a scalar
  `f` and a vector `g = ∑ⱼ gⱼeⱼ`; `cauchyRiemannConjHS_halfSpacePair_eq` — `D̄(½f + ½ē₀g)` for a
  curl-free `g`, with `cauchyRiemannConjHS_smul_one` (`D̄(f · 1)`) and
  `cauchyRiemannConjHS_conjGenZero_vec` (`D̄(ē₀g)`); `cauchyRiemann_halfSpacePair`,
  `potentials_halfSpacePair_ofReal` — from the generalized Cauchy–Riemann system
  `∂_{x₀}f = ∑ⱼ∂ⱼgⱼ = f₁`, `∂_{x₀}gⱼ = −∂ⱼf = g₁ⱼ`, `∂ᵢgⱼ = ∂ⱼgᵢ`:
  `D̄(f · 1) = D̄(ē₀g) = D̄(½f + ½ē₀g) = ½f₁ + ½ē₀g₁` and `D(½f + ½ē₀g) = 0`;
  `isMonogenicHS_halfSpacePair`; `chainKernel_c_eq_halfSpacePair` — `C_k = ½A_k + ½ē₀B_k`;
* the downstream potentials `A_{−k}`, `B_{−k}` in closed form for `k = 1, …, 4` and in Gegenbauer
  form for every `k` with the printed constants (`chainKernelA_neg_gegenbauer_dimThree`, …);
* the boundary values `a_{−2ℓ}`, `b_{−2ℓ−1}` as finite parts `Fp r^λ`, `Fp ω r^λ`
  (`radialFinitePart`, `radialFinitePartCoord`) on test functions with the constants
  `boundaryCoeffA`, `boundaryCoeffB`, `b_{−1} = H` as the principal value, and as iterated
  derivatives `(−∂)ⁿδ`, `(−∂)ⁿH` (`chainDist_neg_eq_iterate`);
* `a₀`, `b₀` (and in `ℝ⁴₊` `a₁`, `b₁`) as functions; Green's function `½A₀`;
* the upstream monogenic potentials: `potentials_one_dimThree`, `potentials_two_dimThree`,
  `potentials_two_dimFour` — `D̄A_k = D̄(ē₀B_k) = D̄C_k = C_{k−1}`, `DC_k = 0`, with
  `halfSpacePair_potential_zero_dimThree`, `halfSpacePair_potential_one_dimFour` identifying
  `C₀`, `C₁` with the chain's; `isMonogenicHS_potential_one_two_dimThree`,
  `isMonogenicHS_potential_two_dimFour`;
* the printed `D̄A_{−1} = D̄(ē₀B_{−1}) = C₀` and, in `ℝ⁴₊`, `∂B₀ = −x₀/(π²(x₀² + ρ²))` refuted.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Module Set ClassicalAnalysis
open scoped SchwartzMap FourierTransform InnerProductSpace LineDeriv Nat ContDiff

namespace CliffordAnalysis

/-! ## The constants -/

/-- **`σ₃ = 4π`**, the area of the unit sphere of `ℝ³`. -/
theorem sphereAreaHS_two : sphereAreaHS 2 = 4 * π := by
  have h := two_div_sphereAreaHS (m := 2)
  rw [poissonConst_two] at h
  have hσ := (sphereAreaHS_pos (m := 2)).ne'
  have := pi_pos
  field_simp at h
  linarith

/-- **`σ₄ = 2π²`**, the area of the unit sphere of `ℝ⁴`. -/
theorem sphereAreaHS_three : sphereAreaHS 3 = 2 * π ^ 2 := by
  rw [sphereAreaHS, show ((3 : ℕ) : ℝ) = 3 by norm_num, show ((3 : ℝ) + 1) / 2 = 2 by norm_num,
    Real.Gamma_two, Real.rpow_two]
  ring

/-! ## The monogenic function `½f + ½ē₀g` -/

variable {m : ℕ}

set_option hygiene false in
local notation "Cl" => EuclideanCliffordAlgebra (m + 1)
set_option hygiene false in
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))
set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin m)

/-- **The `ℂ_{m+1}`-valued function `½a + ½ē₀b`**, `b = ∑ⱼ bⱼeⱼ`, at a point. -/
def halfSpacePairC (a : ℂ) (b : Fin m → ℂ) : CliffordC m :=
  (2⁻¹ : ℂ) • (a • cliffordC (m + 1) 1 +
    ∑ j : Fin m, b j • cliffordC (m + 1) (conjGenZero m * ι (standardBasisVector j.succ)))

/-- **The `ℂ_{m+1}`-valued function `½f + ½ē₀g`** of a scalar `f` and a vector
`g = ∑ⱼ gⱼeⱼ` on `ℝ₊^{m+1}`. -/
def halfSpacePair (f : 𝔼 × ℝ → ℂ) (g : Fin m → 𝔼 × ℝ → ℂ) (q : 𝔼 × ℝ) : CliffordC m :=
  halfSpacePairC (f q) fun j => g j q

theorem cliffordEvalC_halfSpacePairC (ℓ : Module.Dual ℝ Cl) (a : ℂ) (b : Fin m → ℂ) :
    cliffordEvalC ℓ (halfSpacePairC a b) = 2⁻¹ * (a * ℓ 1 +
      ∑ j : Fin m, b j * ℓ (conjGenZero m * ι (standardBasisVector j.succ))) := by
  simp only [halfSpacePairC, map_smul, map_add, map_sum, cliffordEvalC_cliffordC, smul_eq_mul]

theorem fderiv_halfSpacePair {f : 𝔼 × ℝ → ℂ} {g : Fin m → 𝔼 × ℝ → ℂ} {q : 𝔼 × ℝ}
    (hf : DifferentiableAt ℝ f q) (hg : ∀ j, DifferentiableAt ℝ (g j) q) (v : 𝔼 × ℝ) :
    fderiv ℝ (halfSpacePair f g) q v =
      halfSpacePairC (fderiv ℝ f q v) fun j => fderiv ℝ (g j) q v := by
  have h : HasFDerivAt (halfSpacePair f g) ((2⁻¹ : ℂ) •
      ((fderiv ℝ f q).smulRight (cliffordC (m + 1) 1) + ∑ j : Fin m, (fderiv ℝ (g j) q).smulRight
        (cliffordC (m + 1) (conjGenZero m * ι (standardBasisVector j.succ))))) q := by
    exact ((hf.hasFDerivAt.smul_const _).add
      (HasFDerivAt.fun_sum fun j _ => (hg j).hasFDerivAt.smul_const _)).const_smul (2⁻¹ : ℂ)
  rw [h.fderiv]
  simp [halfSpacePairC]

/-- `ēeᵢēeⱼ = eᵢeⱼ`. -/
theorem conjGenZero_mul_ι_mul_conjGenZero (i j : Fin m) :
    conjGenZero m * ι (standardBasisVector i.succ) * (conjGenZero m *
      ι (standardBasisVector j.succ)) =
      ι (standardBasisVector i.succ) * ι (standardBasisVector j.succ) := by
  have h : ι (standardBasisVector i.succ) * conjGenZero m =
      -(conjGenZero m * ι (standardBasisVector i.succ)) := by
    rw [conjGenZero, cliffordConj_ι, mul_neg, neg_mul,
      ι_standardBasisVector_mul_comm (Fin.succ_ne_zero i)]
  rw [show conjGenZero m * ι (standardBasisVector i.succ) * (conjGenZero m *
      ι (standardBasisVector j.succ)) = conjGenZero m * (ι (standardBasisVector i.succ) *
        conjGenZero m) * ι (standardBasisVector j.succ) by simp only [mul_assoc], h, mul_neg,
    neg_mul, ← mul_assoc, conjGenZero_mul_self]
  simp

/-- **The symmetric sum** `∑ᵢⱼ cᵢⱼ ℓ(eᵢeⱼ) = −(∑ᵢ cᵢᵢ) ℓ(1)` for `cᵢⱼ = cⱼᵢ`. -/
theorem sum_symm_mul_dual_ι_mul_ι (ℓ : Module.Dual ℝ Cl) {c : Fin m → Fin m → ℂ}
    (hc : ∀ i j, c i j = c j i) :
    ∑ i : Fin m, ∑ j : Fin m, c i j * (ℓ (ι (standardBasisVector i.succ) *
      ι (standardBasisVector j.succ)) : ℂ) = -(∑ i : Fin m, c i i) * ℓ 1 := by
  set S := ∑ i : Fin m, ∑ j : Fin m, c i j * (ℓ (ι (standardBasisVector i.succ) *
      ι (standardBasisVector j.succ)) : ℂ)
  have hswap : S = ∑ i : Fin m, ∑ j : Fin m, c i j * (ℓ (ι (standardBasisVector j.succ) *
      ι (standardBasisVector i.succ)) : ℂ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hc]
  have hpair : ∀ i j : Fin m, (ℓ (ι (standardBasisVector i.succ) *
      ι (standardBasisVector j.succ)) : ℂ) + ℓ (ι (standardBasisVector j.succ) *
        ι (standardBasisVector i.succ)) = if i = j then -2 * (ℓ 1 : ℂ) else 0 := fun i j => by
    by_cases h : i = j
    · subst h
      rw [CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_standardBasisVector,
        map_neg, map_one, map_neg]
      simp only [↓reduceIte]
      push_cast; ring
    · rw [ι_standardBasisVector_mul_comm (fun h' => h (Fin.succ_injective _ h')), map_neg]
      simp only [h, ↓reduceIte]
      push_cast; ring
  have hT : ∑ i : Fin m, ∑ j : Fin m, c i j * ((ℓ (ι (standardBasisVector i.succ) *
      ι (standardBasisVector j.succ)) : ℂ) + ℓ (ι (standardBasisVector j.succ) *
        ι (standardBasisVector i.succ))) = S + S := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← hswap]
  simp only [hpair, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hT
  have h2 : ∑ i : Fin m, c i i * (-2 * (ℓ 1 : ℂ)) = -2 * ((∑ i : Fin m, c i i) * ℓ 1) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2] at hT
  linear_combination -hT / 2

/-- `ℓ(ē₀∂(½f + ½ē₀g)) = ½(∑ᵢ ∂ᵢf ℓ(ē₀eᵢ) + ∑ᵢⱼ ∂ᵢgⱼ ℓ(eᵢeⱼ))`. -/
theorem cliffordEvalC_conjGenZeroOp_spatialDiracHS_halfSpacePair (ℓ : Module.Dual ℝ Cl)
    {f : 𝔼 × ℝ → ℂ} {g : Fin m → 𝔼 × ℝ → ℂ} {q : 𝔼 × ℝ} (hf : DifferentiableAt ℝ f q)
    (hg : ∀ j, DifferentiableAt ℝ (g j) q) :
    cliffordEvalC ℓ (cliffordLift m (conjGenZeroOp m) (spatialDiracHS (halfSpacePair f g) q)) =
      2⁻¹ * (∑ i : Fin m, fderiv ℝ f q (EuclideanSpace.single i 1, 0) *
        ℓ (conjGenZero m * ι (standardBasisVector i.succ)) +
        ∑ i : Fin m, ∑ j : Fin m, fderiv ℝ (g j) q (EuclideanSpace.single i 1, 0) *
          ℓ (ι (standardBasisVector i.succ) * ι (standardBasisVector j.succ))) := by
  rw [spatialDiracHS, map_sum, map_sum, Finset.sum_add_distrib.symm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cliffordEvalC_cliffordLift, cliffordEvalC_cliffordLift, fderiv_halfSpacePair hf hg,
    cliffordEvalC_halfSpacePairC]
  have hc : ∀ j : Fin m, conjGenZero m * (ι (standardBasisVector i.succ) *
      (conjGenZero m * ι (standardBasisVector j.succ))) =
        ι (standardBasisVector i.succ) * ι (standardBasisVector j.succ) := fun j => by
    rw [← conjGenZero_mul_ι_mul_conjGenZero i j, mul_assoc]
  simp only [LinearMap.comp_apply, show ∀ a : Cl, Algebra.lmul ℝ Cl a = LinearMap.mulLeft ℝ a
    from fun _ => rfl, show conjGenZeroOp m = LinearMap.mulLeft ℝ (conjGenZero m) from rfl,
    LinearMap.mulLeft_apply, mul_one, hc]

/-- **The generalized Cauchy–Riemann system gives `D̄(½f + ½ē₀g) = ½f₁ + ½ē₀g₁` and
`D(½f + ½ē₀g) = 0`**: `∂_{x₀}f = ∑ⱼ∂ⱼgⱼ = f₁`, `∂_{x₀}gⱼ = −∂ⱼf = g₁ⱼ`, `∂ᵢgⱼ = ∂ⱼgᵢ`. -/
theorem cauchyRiemann_halfSpacePair {f : 𝔼 × ℝ → ℂ} {g : Fin m → 𝔼 × ℝ → ℂ} {q : 𝔼 × ℝ}
    {f₁ : ℂ} {g₁ : Fin m → ℂ} (hf : DifferentiableAt ℝ f q)
    (hg : ∀ j, DifferentiableAt ℝ (g j) q) (htf : fderiv ℝ f q (0, 1) = f₁)
    (htg : ∀ j, fderiv ℝ (g j) q (0, 1) = g₁ j)
    (hxf : ∀ j, -fderiv ℝ f q (EuclideanSpace.single j 1, 0) = g₁ j)
    (hdiv : ∑ j : Fin m, fderiv ℝ (g j) q (EuclideanSpace.single j 1, 0) = f₁)
    (hcurl : ∀ i j, fderiv ℝ (g j) q (EuclideanSpace.single i 1, 0) =
      fderiv ℝ (g i) q (EuclideanSpace.single j 1, 0)) :
    cauchyRiemannConjHS (halfSpacePair f g) q = halfSpacePairC f₁ g₁ ∧
      cauchyRiemannHS (halfSpacePair f g) q = 0 := by
  have key := fun ℓ : Module.Dual ℝ Cl =>
    cliffordEvalC_conjGenZeroOp_spatialDiracHS_halfSpacePair ℓ hf hg
  have hsym := fun ℓ : Module.Dual ℝ Cl => sum_symm_mul_dual_ι_mul_ι ℓ
    (c := fun i j => fderiv ℝ (g j) q (EuclideanSpace.single i 1, 0)) hcurl
  have hf' : ∀ i, fderiv ℝ f q (EuclideanSpace.single i 1, 0) = -g₁ i := fun i => by
    rw [← hxf i, neg_neg]
  simp only [hdiv] at hsym
  simp only [hf'] at key
  constructor
  · refine cliffordC_ext fun ℓ => ?_
    rw [cauchyRiemannConjHS, map_smul, map_sub, key, hsym, fderiv_halfSpacePair hf hg, htf,
      cliffordEvalC_halfSpacePairC, cliffordEvalC_halfSpacePairC, smul_eq_mul]
    simp only [htg, neg_mul, Finset.sum_neg_distrib]
    ring
  · refine cliffordC_ext fun ℓ => ?_
    rw [cauchyRiemannHS, map_smul, map_add, key, hsym, fderiv_halfSpacePair hf hg, htf,
      cliffordEvalC_halfSpacePairC, map_zero, smul_eq_mul]
    simp only [htg, neg_mul, Finset.sum_neg_distrib]
    ring

/-- **The generalized Cauchy–Riemann system for real `f`, `gⱼ`**: `∂_{x₀}f = ∑ⱼ∂ⱼgⱼ = f₁`,
`∂_{x₀}gⱼ = −∂ⱼf = g₁ⱼ`, `∂ᵢgⱼ = ∂ⱼgᵢ` give `D̄(½f + ½ē₀g) = ½f₁ + ½ē₀g₁` and
`D(½f + ½ē₀g) = 0`. -/
theorem cauchyRiemann_halfSpacePair_ofReal {f : 𝔼 × ℝ → ℝ} {g : Fin m → 𝔼 × ℝ → ℝ}
    {q : 𝔼 × ℝ} {f₁ : ℝ} {g₁ : Fin m → ℝ} (hf : DifferentiableAt ℝ f q)
    (hg : ∀ j, DifferentiableAt ℝ (g j) q) (htf : fderiv ℝ f q (0, 1) = f₁)
    (htg : ∀ j, fderiv ℝ (g j) q (0, 1) = g₁ j)
    (hxf : ∀ j, -fderiv ℝ f q (EuclideanSpace.single j 1, 0) = g₁ j)
    (hdiv : ∑ j : Fin m, fderiv ℝ (g j) q (EuclideanSpace.single j 1, 0) = f₁)
    (hcurl : ∀ i j, fderiv ℝ (g j) q (EuclideanSpace.single i 1, 0) =
      fderiv ℝ (g i) q (EuclideanSpace.single j 1, 0)) :
    cauchyRiemannConjHS (halfSpacePair (fun q => (f q : ℂ)) fun j q => (g j q : ℂ)) q =
        halfSpacePairC (f₁ : ℂ) (fun j => (g₁ j : ℂ)) ∧
      cauchyRiemannHS (halfSpacePair (fun q => (f q : ℂ)) fun j q => (g j q : ℂ)) q = 0 := by
  have hf' : DifferentiableAt ℝ (fun q => (f q : ℂ)) q :=
    Complex.ofRealCLM.differentiableAt.comp q hf
  have hg' : ∀ j, DifferentiableAt ℝ (fun q => (g j q : ℂ)) q := fun j =>
    Complex.ofRealCLM.differentiableAt.comp q (hg j)
  refine cauchyRiemann_halfSpacePair hf' hg' ?_ (fun j => ?_) (fun j => ?_) ?_ (fun i j => ?_)
  · exact (fderiv_ofReal_comp hf _).trans (by rw [htf])
  · exact (fderiv_ofReal_comp (hg j) _).trans (by rw [htg])
  · rw [fderiv_ofReal_comp hf, ← hxf j, Complex.ofReal_neg]
  · simp only [fun j => fderiv_ofReal_comp (hg j) (EuclideanSpace.single j (1 : ℝ), (0 : ℝ))]
    rw [← hdiv]; push_cast; rfl
  · rw [fderiv_ofReal_comp (hg j), fderiv_ofReal_comp (hg i), hcurl]

/-- **`½f + ½ē₀g` is monogenic** on an open set where `f`, `g` are `C¹` and satisfy the generalized
Cauchy–Riemann system. -/
theorem isMonogenicHS_halfSpacePair {f : 𝔼 × ℝ → ℂ} {g : Fin m → 𝔼 × ℝ → ℂ}
    {S : Set (𝔼 × ℝ)} (hS : IsOpen S) (hf : ContDiffOn ℝ 1 f S)
    (hg : ∀ j, ContDiffOn ℝ 1 (g j) S)
    (hcr : ∀ q ∈ S, (fderiv ℝ f q (0, 1) =
        ∑ j : Fin m, fderiv ℝ (g j) q (EuclideanSpace.single j 1, 0)) ∧
      (∀ j, fderiv ℝ (g j) q (0, 1) = -fderiv ℝ f q (EuclideanSpace.single j 1, 0)) ∧
      ∀ i j, fderiv ℝ (g j) q (EuclideanSpace.single i 1, 0) =
        fderiv ℝ (g i) q (EuclideanSpace.single j 1, 0)) :
    IsMonogenicHS (halfSpacePair f g) S := by
  refine ⟨?_, fun q hq => ?_⟩
  · have h : halfSpacePair f g = fun q => (2⁻¹ : ℂ) • (f q • cliffordC (m + 1) 1 +
        ∑ j : Fin m, g j q • cliffordC (m + 1) (conjGenZero m * ι (standardBasisVector j.succ))) :=
      rfl
    rw [h]
    exact ((hf.smul contDiffOn_const).add (ContDiffOn.sum fun j _ =>
      (hg j).smul contDiffOn_const)).const_smul _
  · have hdf := (hf.differentiableOn one_ne_zero q hq).differentiableAt (hS.mem_nhds hq)
    have hdg := fun j =>
      ((hg j).differentiableOn one_ne_zero q hq).differentiableAt (hS.mem_nhds hq)
    obtain ⟨h1, h2, h3⟩ := hcr q hq
    rw [diracHS_eq_cauchyRiemannHS, (cauchyRiemann_halfSpacePair hdf hdg rfl (fun j => rfl)
      (fun j => (h2 j).symm) h1.symm h3).2, map_zero, smul_zero]

/-- **`C_k = ½A_k + ½ē₀B_k`** as `halfSpacePair`, `k + 1 < m`. -/
theorem chainKernel_c_eq_halfSpacePair {k : ℤ} (hk : k + 1 < m) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    chainKernel m k ChainCoeff.c q = halfSpacePair (chainKernelA k) (chainKernelB k) q := by
  rw [chainKernel_c_eq hk hq, chainKernel_a, chainKernel_vec hk hq (conjGenZero m)
    ChainCoeff.e0b (fun ξ => by simp [chainCoeffC, ChainCoeff.e0b]), halfSpacePair,
    halfSpacePairC, smul_add]

/-- **`D̄(½f + ½ē₀g)`** from the derivatives of `f`, `g`, `g` curl-free:
`½(∂_{x₀}f + ∑ⱼ∂ⱼgⱼ)/2·…`, i.e. `D̄(½f + ½ē₀g) = ½a + ½ē₀b` with
`a = ½(∂_{x₀}f + ∑ⱼ∂ⱼgⱼ)`, `bⱼ = ½(∂_{x₀}gⱼ − ∂ⱼf)`. -/
theorem cauchyRiemannConjHS_halfSpacePair_eq {f : 𝔼 × ℝ → ℂ} {g : Fin m → 𝔼 × ℝ → ℂ}
    {q : 𝔼 × ℝ} (hf : DifferentiableAt ℝ f q) (hg : ∀ j, DifferentiableAt ℝ (g j) q)
    (hcurl : ∀ i j, fderiv ℝ (g j) q (EuclideanSpace.single i 1, 0) =
      fderiv ℝ (g i) q (EuclideanSpace.single j 1, 0)) :
    cauchyRiemannConjHS (halfSpacePair f g) q = halfSpacePairC
      (2⁻¹ * (fderiv ℝ f q (0, 1) + ∑ j : Fin m, fderiv ℝ (g j) q (EuclideanSpace.single j 1, 0)))
      fun j => 2⁻¹ * (fderiv ℝ (g j) q (0, 1) - fderiv ℝ f q (EuclideanSpace.single j 1, 0)) := by
  refine cliffordC_ext fun ℓ => ?_
  have hsym := sum_symm_mul_dual_ι_mul_ι ℓ
    (c := fun i j => fderiv ℝ (g j) q (EuclideanSpace.single i 1, 0)) hcurl
  rw [cauchyRiemannConjHS, map_smul, map_sub,
    cliffordEvalC_conjGenZeroOp_spatialDiracHS_halfSpacePair ℓ hf hg, hsym,
    fderiv_halfSpacePair hf hg, cliffordEvalC_halfSpacePairC, cliffordEvalC_halfSpacePairC,
    smul_eq_mul]
  have hsplit : ∑ j : Fin m, 2⁻¹ * (fderiv ℝ (g j) q (0, 1) -
      fderiv ℝ f q (EuclideanSpace.single j 1, 0)) *
        (ℓ (conjGenZero m * ι (standardBasisVector j.succ)) : ℂ) =
      2⁻¹ * (∑ j : Fin m, fderiv ℝ (g j) q (0, 1) *
        (ℓ (conjGenZero m * ι (standardBasisVector j.succ)) : ℂ) -
        ∑ j : Fin m, fderiv ℝ f q (EuclideanSpace.single j 1, 0) *
          (ℓ (conjGenZero m * ι (standardBasisVector j.succ)) : ℂ)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsplit]
  ring

/-- **`D̄(f · 1) = ½∂_{x₀}f − ½ē₀∑ⱼ∂ⱼf eⱼ`**: the conjugate Cauchy–Riemann operator on a scalar
function. -/
theorem cauchyRiemannConjHS_smul_one {f : 𝔼 × ℝ → ℂ} {q : 𝔼 × ℝ}
    (hf : DifferentiableAt ℝ f q) :
    cauchyRiemannConjHS (fun q => f q • cliffordC (m + 1) 1) q = halfSpacePairC
      (fderiv ℝ f q (0, 1)) fun j => -fderiv ℝ f q (EuclideanSpace.single j 1, 0) := by
  have h : (fun q => f q • cliffordC (m + 1) 1) =
      halfSpacePair (fun q => 2 * f q) fun _ _ => 0 := by
    funext q
    simp only [halfSpacePair, halfSpacePairC, zero_smul, Finset.sum_const_zero, add_zero,
      smul_smul]
    congr 1
    ring
  rw [h, cauchyRiemannConjHS_halfSpacePair_eq (hf.const_mul 2)
    (fun _ => differentiableAt_const _)
    (fun _ _ => by simp only [fderiv_fun_const, Pi.zero_apply, zero_apply])]
  simp only [fderiv_const_mul hf, fderiv_fun_const, Pi.zero_apply, zero_apply,
    Finset.sum_const_zero, add_zero, zero_sub, smul_apply, smul_eq_mul]
  congr 1
  · ring
  · funext j; ring

/-- **`D̄(ē₀g) = ½∑ⱼ∂ⱼgⱼ + ½ē₀∂_{x₀}g`** for a curl-free vector function `g = ∑ⱼgⱼeⱼ`. -/
theorem cauchyRiemannConjHS_conjGenZero_vec {g : Fin m → 𝔼 × ℝ → ℂ} {q : 𝔼 × ℝ}
    (hg : ∀ j, DifferentiableAt ℝ (g j) q)
    (hcurl : ∀ i j, fderiv ℝ (g j) q (EuclideanSpace.single i 1, 0) =
      fderiv ℝ (g i) q (EuclideanSpace.single j 1, 0)) :
    cauchyRiemannConjHS (fun q => ∑ j : Fin m, g j q •
        cliffordC (m + 1) (conjGenZero m * ι (standardBasisVector j.succ))) q =
      halfSpacePairC (∑ j : Fin m, fderiv ℝ (g j) q (EuclideanSpace.single j 1, 0))
        fun j => fderiv ℝ (g j) q (0, 1) := by
  have h : (fun q => ∑ j : Fin m, g j q •
      cliffordC (m + 1) (conjGenZero m * ι (standardBasisVector j.succ))) =
      halfSpacePair (fun _ => 0) fun j q => 2 * g j q := by
    funext q
    simp only [halfSpacePair, halfSpacePairC, zero_smul, zero_add, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ring
  have hg2 : ∀ j, DifferentiableAt ℝ (fun q => 2 * g j q) q := fun j => (hg j).const_mul 2
  rw [h, cauchyRiemannConjHS_halfSpacePair_eq (differentiableAt_const _) hg2 (fun i j => by
    simp only [fderiv_const_mul (hg i), fderiv_const_mul (hg j),
      smul_apply, hcurl i j])]
  simp only [fderiv_const_mul (hg _), fderiv_fun_const, Pi.zero_apply, zero_apply, zero_add,
    sub_zero, smul_apply, smul_eq_mul, ← Finset.mul_sum]
  congr 1
  · ring
  · funext j; ring

/-- **The conjugate harmonic potentials of `½f₁ + ½ē₀g₁`**, for real `f`, `g`: if
`∂_{x₀}f = ∑ⱼ∂ⱼgⱼ = f₁`, `∂_{x₀}gⱼ = −∂ⱼf = g₁ⱼ` and `∂ᵢgⱼ = ∂ⱼgᵢ` at `q`, then
`D̄(f · 1) = D̄(ē₀g) = D̄(½f + ½ē₀g) = ½f₁ + ½ē₀g₁` and `D(½f + ½ē₀g) = 0` at `q`. -/
theorem potentials_halfSpacePair_ofReal {f f₁ : 𝔼 × ℝ → ℝ} {g g₁ : Fin m → 𝔼 × ℝ → ℝ}
    {q : 𝔼 × ℝ} (hf : DifferentiableAt ℝ f q) (hg : ∀ j, DifferentiableAt ℝ (g j) q)
    (htf : fderiv ℝ f q (0, 1) = f₁ q) (htg : ∀ j, fderiv ℝ (g j) q (0, 1) = g₁ j q)
    (hxf : ∀ j, -fderiv ℝ f q (EuclideanSpace.single j 1, 0) = g₁ j q)
    (hdiv : ∑ j : Fin m, fderiv ℝ (g j) q (EuclideanSpace.single j 1, 0) = f₁ q)
    (hcurl : ∀ i j, fderiv ℝ (g j) q (EuclideanSpace.single i 1, 0) =
      fderiv ℝ (g i) q (EuclideanSpace.single j 1, 0)) :
    cauchyRiemannConjHS (fun q => (f q : ℂ) • cliffordC (m + 1) 1) q =
        halfSpacePair (fun q => (f₁ q : ℂ)) (fun j q => (g₁ j q : ℂ)) q ∧
      cauchyRiemannConjHS (fun q => ∑ j : Fin m, (g j q : ℂ) •
        cliffordC (m + 1) (conjGenZero m * ι (standardBasisVector j.succ))) q =
          halfSpacePair (fun q => (f₁ q : ℂ)) (fun j q => (g₁ j q : ℂ)) q ∧
      cauchyRiemannConjHS (halfSpacePair (fun q => (f q : ℂ)) fun j q => (g j q : ℂ)) q =
          halfSpacePair (fun q => (f₁ q : ℂ)) (fun j q => (g₁ j q : ℂ)) q ∧
      cauchyRiemannHS (halfSpacePair (fun q => (f q : ℂ)) fun j q => (g j q : ℂ)) q = 0 := by
  have hf' : DifferentiableAt ℝ (fun q => (f q : ℂ)) q :=
    Complex.ofRealCLM.differentiableAt.comp q hf
  have hg' : ∀ j, DifferentiableAt ℝ (fun q => (g j q : ℂ)) q := fun j =>
    Complex.ofRealCLM.differentiableAt.comp q (hg j)
  have hc' : ∀ i j, fderiv ℝ (fun q => (g j q : ℂ)) q (EuclideanSpace.single i 1, 0) =
      fderiv ℝ (fun q => (g i q : ℂ)) q (EuclideanSpace.single j 1, 0) := fun i j => by
    rw [fderiv_ofReal_comp (hg j), fderiv_ofReal_comp (hg i), hcurl]
  obtain ⟨h1, h2⟩ := cauchyRiemann_halfSpacePair_ofReal hf hg htf htg hxf hdiv hcurl
  refine ⟨?_, ?_, h1, h2⟩
  · rw [cauchyRiemannConjHS_smul_one hf', fderiv_ofReal_comp hf, htf, halfSpacePair]
    congr 1
    funext j
    rw [fderiv_ofReal_comp hf, ← hxf j, Complex.ofReal_neg]
  · rw [cauchyRiemannConjHS_conjGenZero_vec hg' hc', halfSpacePair]
    simp only [fun j => fderiv_ofReal_comp (hg j)]
    rw [← Complex.ofReal_sum, hdiv]
    congr 1
    funext j
    rw [htg]

/-! ## The downstream potentials in `ℝ³₊` and `ℝ⁴₊` -/

set_option hygiene false in
local notation "𝔼₂" => EuclideanSpace ℝ (Fin 2)
set_option hygiene false in
local notation "𝔼₃" => EuclideanSpace ℝ (Fin 3)

/-- **`A_{−1} = (1/2π) x₀/(x₀² + r²)^{3/2}` and `B_{−1} = −(1/2π) x̲/(x₀² + r²)^{3/2}`** in `ℝ³₊`,
`B` in each coordinate. -/
theorem chainKernel_neg_one_dimThree {t : ℝ} (ht : 0 < t) (j : Fin 2) (x : 𝔼₂) :
    chainKernelA (-1) (x, t) = ((1 / (2 * π) * t / (t ^ 2 + ‖x‖ ^ 2) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) ∧
      chainKernelB (-1) j (x, t) =
        ((-(1 / (2 * π)) * x j / (t ^ 2 + ‖x‖ ^ 2) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := chainKernel_neg_one_eq (m := 2) ht j x
  rw [h1, h2, two_div_sphereAreaHS, poissonConst_two,
    show (((2 : ℕ) : ℝ) + 1) / 2 = 3 / 2 by norm_num]
  exact ⟨by congr 1, by congr 1; ring⟩

/-- **`A_{−2} = (1/2π)(−2x₀² + r²)/(x₀² + r²)^{5/2}`, `B_{−2} = (1/2π) 3x₀x̲/(x₀² + r²)^{5/2}`**. -/
theorem chainKernel_neg_two_dimThree {t : ℝ} (ht : 0 < t) (j : Fin 2) (x : 𝔼₂) :
    chainKernelA (-2) (x, t) =
        ((1 / (2 * π) * (-2 * t ^ 2 + ‖x‖ ^ 2) / (t ^ 2 + ‖x‖ ^ 2) ^ ((5 : ℝ) / 2) : ℝ) : ℂ) ∧
      chainKernelB (-2) j (x, t) =
        ((1 / (2 * π) * (3 * t * x j) / (t ^ 2 + ‖x‖ ^ 2) ^ ((5 : ℝ) / 2) : ℝ) : ℂ) := by
  have hs : 0 ≤ t ^ 2 + ‖x‖ ^ 2 := by positivity
  rw [chainKernelA_neg_two_eq (by norm_num) ht x, chainKernelB_neg_two_eq (by norm_num) ht j x,
    poissonConst_two, show -(((2 : ℕ) : ℝ) + 3) / 2 = -(5 / 2) by norm_num, Real.rpow_neg hs]
  constructor <;> congr 1 <;> push_cast <;> ring

/-- **`A_{−3} = (1/2π)(6x₀³ − 9x₀r²)/(x₀² + r²)^{7/2}`,
`B_{−3} = −(1/2π)(12x₀² − 3r²)x̲/(x₀² + r²)^{7/2}`**. -/
theorem chainKernel_neg_three_dimThree {t : ℝ} (ht : 0 < t) (j : Fin 2) (x : 𝔼₂) :
    chainKernelA (-3) (x, t) = ((1 / (2 * π) * (6 * t ^ 3 - 9 * t * ‖x‖ ^ 2) /
        (t ^ 2 + ‖x‖ ^ 2) ^ ((7 : ℝ) / 2) : ℝ) : ℂ) ∧
      chainKernelB (-3) j (x, t) = ((-(1 / (2 * π)) * ((12 * t ^ 2 - 3 * ‖x‖ ^ 2) * x j) /
        (t ^ 2 + ‖x‖ ^ 2) ^ ((7 : ℝ) / 2) : ℝ) : ℂ) := by
  have hs : 0 ≤ t ^ 2 + ‖x‖ ^ 2 := by positivity
  rw [chainKernelA_neg_three_eq (by norm_num) ht x, chainKernelB_neg_three_eq (by norm_num) ht j x,
    poissonConst_two, show -(((2 : ℕ) : ℝ) + 5) / 2 = -(7 / 2) by norm_num, Real.rpow_neg hs]
  constructor <;> congr 1 <;> push_cast <;> ring

/-- **`A_{−4} = (1/2π)(−24x₀⁴ + 72x₀²r² − 9r⁴)/(x₀² + r²)^{9/2}`,
`B_{−4} = (1/2π)(60x₀³ − 45x₀r²)x̲/(x₀² + r²)^{9/2}`**. -/
theorem chainKernel_neg_four_dimThree {t : ℝ} (ht : 0 < t) (j : Fin 2) (x : 𝔼₂) :
    chainKernelA (-4) (x, t) = ((1 / (2 * π) * (-24 * t ^ 4 + 72 * t ^ 2 * ‖x‖ ^ 2 -
        9 * ‖x‖ ^ 4) / (t ^ 2 + ‖x‖ ^ 2) ^ ((9 : ℝ) / 2) : ℝ) : ℂ) ∧
      chainKernelB (-4) j (x, t) = ((1 / (2 * π) * ((60 * t ^ 3 - 45 * t * ‖x‖ ^ 2) * x j) /
        (t ^ 2 + ‖x‖ ^ 2) ^ ((9 : ℝ) / 2) : ℝ) : ℂ) := by
  have hs : 0 ≤ t ^ 2 + ‖x‖ ^ 2 := by positivity
  rw [chainKernelA_neg_four_eq (by norm_num) ht x, chainKernelB_neg_four_eq (by norm_num) ht j x,
    poissonConst_two, show -(((2 : ℕ) : ℝ) + 7) / 2 = -(9 / 2) by norm_num, Real.rpow_neg hs]
  constructor <;> congr 1 <;> push_cast <;> ring

/-- **`A_{−1} = (1/π²) x₀/(x₀² + ρ²)²` and `B_{−1} = −(1/π²) x̲/(x₀² + ρ²)²`** in `ℝ⁴₊`. -/
theorem chainKernel_neg_one_dimFour {t : ℝ} (ht : 0 < t) (j : Fin 3) (x : 𝔼₃) :
    chainKernelA (-1) (x, t) = ((1 / π ^ 2 * t / (t ^ 2 + ‖x‖ ^ 2) ^ 2 : ℝ) : ℂ) ∧
      chainKernelB (-1) j (x, t) = ((-(1 / π ^ 2) * x j / (t ^ 2 + ‖x‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := chainKernel_neg_one_eq (m := 3) ht j x
  rw [h1, h2, two_div_sphereAreaHS, poissonConst_three,
    show (((3 : ℕ) : ℝ) + 1) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact ⟨by congr 1, by congr 1; ring⟩

/-- **`A_{−2} = (1/π²)(−3x₀² + ρ²)/(x₀² + ρ²)³`, `B_{−2} = (4/π²) x₀x̲/(x₀² + ρ²)³`**. -/
theorem chainKernel_neg_two_dimFour {t : ℝ} (ht : 0 < t) (j : Fin 3) (x : 𝔼₃) :
    chainKernelA (-2) (x, t) =
        ((1 / π ^ 2 * (-3 * t ^ 2 + ‖x‖ ^ 2) / (t ^ 2 + ‖x‖ ^ 2) ^ 3 : ℝ) : ℂ) ∧
      chainKernelB (-2) j (x, t) = ((4 / π ^ 2 * (t * x j) / (t ^ 2 + ‖x‖ ^ 2) ^ 3 : ℝ) : ℂ) := by
  have hs : 0 ≤ t ^ 2 + ‖x‖ ^ 2 := by positivity
  rw [chainKernelA_neg_two_eq (by norm_num) ht x, chainKernelB_neg_two_eq (by norm_num) ht j x,
    poissonConst_three, show -(((3 : ℕ) : ℝ) + 3) / 2 = -((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hs, Real.rpow_natCast]
  constructor <;> congr 1 <;> push_cast <;> ring

/-- **`A_{−3} = (1/π²)(12x₀³ − 12x₀ρ²)/(x₀² + ρ²)⁴`,
`B_{−3} = (4/π²)(−5x₀² + ρ²)x̲/(x₀² + ρ²)⁴`**. -/
theorem chainKernel_neg_three_dimFour {t : ℝ} (ht : 0 < t) (j : Fin 3) (x : 𝔼₃) :
    chainKernelA (-3) (x, t) =
        ((1 / π ^ 2 * (12 * t ^ 3 - 12 * t * ‖x‖ ^ 2) / (t ^ 2 + ‖x‖ ^ 2) ^ 4 : ℝ) : ℂ) ∧
      chainKernelB (-3) j (x, t) =
        ((4 / π ^ 2 * ((-5 * t ^ 2 + ‖x‖ ^ 2) * x j) / (t ^ 2 + ‖x‖ ^ 2) ^ 4 : ℝ) : ℂ) := by
  have hs : 0 ≤ t ^ 2 + ‖x‖ ^ 2 := by positivity
  rw [chainKernelA_neg_three_eq (by norm_num) ht x, chainKernelB_neg_three_eq (by norm_num) ht j x,
    poissonConst_three, show -(((3 : ℕ) : ℝ) + 5) / 2 = -((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hs, Real.rpow_natCast]
  constructor <;> congr 1 <;> push_cast <;> ring

/-- **`A_{−4} = (1/π²)(−60x₀⁴ + 120x₀²ρ² − 12ρ⁴)/(x₀² + ρ²)⁵`,
`B_{−4} = (24/π²)(5x₀³ − 3x₀ρ²)x̲/(x₀² + ρ²)⁵`**. -/
theorem chainKernel_neg_four_dimFour {t : ℝ} (ht : 0 < t) (j : Fin 3) (x : 𝔼₃) :
    chainKernelA (-4) (x, t) = ((1 / π ^ 2 * (-60 * t ^ 4 + 120 * t ^ 2 * ‖x‖ ^ 2 -
        12 * ‖x‖ ^ 4) / (t ^ 2 + ‖x‖ ^ 2) ^ 5 : ℝ) : ℂ) ∧
      chainKernelB (-4) j (x, t) =
        ((24 / π ^ 2 * ((5 * t ^ 3 - 3 * t * ‖x‖ ^ 2) * x j) / (t ^ 2 + ‖x‖ ^ 2) ^ 5 : ℝ) : ℂ) := by
  have hs : 0 ≤ t ^ 2 + ‖x‖ ^ 2 := by positivity
  rw [chainKernelA_neg_four_eq (by norm_num) ht x, chainKernelB_neg_four_eq (by norm_num) ht j x,
    poissonConst_three, show -(((3 : ℕ) : ℝ) + 7) / 2 = -((5 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hs, Real.rpow_natCast]
  constructor <;> congr 1 <;> push_cast <;> ring

/-! ### The Gegenbauer forms with the printed constants -/

/-- **`A_{−k} = (−1)^{k+1}(1/2π)((1·3⋯(2k − 1))/((k + 1)(k + 2)⋯(2k))) k!
(r^k/(x₀² + r²)^{k+1/2}) i^k C_k^{−k}(i x₀/r)`** in `ℝ³₊`, `k ≥ 1`, `x̲ ≠ 0`;
`(k + 1)⋯(2k) = (2k)!/k!`. -/
theorem chainKernelA_neg_gegenbauer_dimThree (k : ℕ) (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) {x : 𝔼₂}
    (hx : x ≠ 0) :
    chainKernelA (-(k : ℤ)) (x, t) =
      (((-1) ^ (k + 1) * (1 / (2 * π)) * ((2 * k - 1)‼ / (2 * k).descFactorial k * k.factorial) *
        (‖x‖ ^ k / √(t ^ 2 + ‖x‖ ^ 2) ^ (2 * k + 1)) : ℝ) : ℂ) * Complex.I ^ k *
      ((gegenbauerPolynomial (-(k : ℝ)) k).map (algebraMap ℝ ℂ)).eval
        (Complex.I * (t / ‖x‖ : ℝ)) := by
  rw [chainKernelA_neg_eq_gegenbauer (le_refl 2) k hk ht hx, poissonConst_two,
    show (2 : ℕ) + 2 * k - 1 = 2 * k + 1 by omega,
    show -(k : ℝ) + 1 - ((2 : ℕ) : ℝ) / 2 = -(k : ℝ) by push_cast; ring,
    show (2 : ℝ) - ((2 : ℕ) : ℝ) - 2 * k = -((2 * k : ℕ) : ℝ) by push_cast; ring,
    show (3 / 2 : ℝ) - ((2 : ℕ) : ℝ) / 2 - k = 1 / 2 - k by push_cast; ring,
    ascPochhammer_eval_neg_natCast, ascPochhammer_eval_one_div_two_sub,
    show (k : ℝ) - k + 1 / 2 = 1 / 2 by ring, ascPochhammer_eval_one_div_two]
  congr 3
  have hD : ((2 * k).descFactorial k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.2 (by omega)).ne'
  have hs : (-1 : ℝ) ^ (k * 3) = (-1) ^ k := by
    rw [pow_mul, show ((-1 : ℝ) ^ k) ^ 3 = (-1) ^ k * ((-1) ^ k) ^ 2 by ring, ← pow_mul,
      mul_comm k 2, pow_mul]
    norm_num
  have : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  push_cast
  field_simp
  have hs2 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  linear_combination ((2 : ℝ) ^ k * ((2 * k - 1)‼ : ℕ) * k.factorial) * hs -
    ((2 : ℝ) ^ k * ((2 * k - 1)‼ : ℕ) * k.factorial * (-1) ^ k) * hs2

/-- **`B_{−k} = (−1)^k(1/2π)((3·5⋯(2k − 1))/((k + 2)⋯(2k)))(k − 1)!
(r^{k−1}x̲/(x₀² + r²)^{k+1/2}) i^{k−1} C_{k−1}^{−k}(i x₀/r)`** in `ℝ³₊`, in each coordinate,
`k ≥ 1`, `x̲ ≠ 0`; `(k + 2)⋯(2k) = (2k)!/(k + 1)!`. -/
theorem chainKernelB_neg_gegenbauer_dimThree (k : ℕ) (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t)
    (j : Fin 2) {x : 𝔼₂} (hx : x ≠ 0) :
    chainKernelB (-(k : ℤ)) j (x, t) =
      (((-1) ^ k * (1 / (2 * π)) * ((2 * k - 1)‼ / (2 * k).descFactorial (k - 1) *
        (k - 1).factorial) * (‖x‖ ^ (k - 1) * x j / √(t ^ 2 + ‖x‖ ^ 2) ^ (2 * k + 1)) : ℝ) : ℂ) *
      Complex.I ^ (k - 1) * ((gegenbauerPolynomial (-(k : ℝ)) (k - 1)).map
        (algebraMap ℝ ℂ)).eval (Complex.I * (t / ‖x‖ : ℝ)) := by
  rw [chainKernelB_neg_eq_gegenbauer (le_refl 2) k hk ht j hx, poissonConst_two,
    show (2 : ℕ) + 2 * k - 1 = 2 * k + 1 by omega,
    show -(k : ℝ) + 1 - ((2 : ℕ) : ℝ) / 2 = -(k : ℝ) by push_cast; ring,
    show (2 : ℝ) - ((2 : ℕ) : ℝ) - 2 * k = -((2 * k : ℕ) : ℝ) by push_cast; ring,
    show (3 / 2 : ℝ) - ((2 : ℕ) : ℝ) / 2 - k = 1 / 2 - k by push_cast; ring,
    ascPochhammer_eval_neg_natCast, ascPochhammer_eval_one_div_two_sub,
    show (k : ℝ) - ((k - 1 : ℕ) : ℝ) + 1 / 2 = 3 / 2 by rw [Nat.cast_sub hk]; push_cast; ring,
    ascPochhammer_eval_three_div_two, show 2 * (k - 1) + 1 = 2 * k - 1 by omega]
  congr 3
  have hD : ((2 * k).descFactorial (k - 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.2 (by omega)).ne'
  have : (-1 : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

/-- **`A_{−k} = (−1)^{k+1}(1/π²)(2^{k−1}(k!)²/((k + 2)⋯(2k + 1)))
(ρ^k/(x₀² + ρ²)^{k+1}) i^k C_k^{−k−1/2}(i x₀/ρ)`** in `ℝ⁴₊`, `k ≥ 1`, `x̲ ≠ 0`;
`(k + 2)⋯(2k + 1) = (2k + 1)!/(k + 1)!`. -/
theorem chainKernelA_neg_gegenbauer_dimFour (k : ℕ) (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) {x : 𝔼₃}
    (hx : x ≠ 0) :
    chainKernelA (-(k : ℤ)) (x, t) =
      (((-1) ^ (k + 1) * (1 / π ^ 2) * (2 ^ (k - 1) * k.factorial ^ 2 /
        (2 * k + 1).descFactorial k) * (‖x‖ ^ k / (t ^ 2 + ‖x‖ ^ 2) ^ (k + 1)) : ℝ) : ℂ) *
      Complex.I ^ k * ((gegenbauerPolynomial (-(k : ℝ) - 1 / 2) k).map (algebraMap ℝ ℂ)).eval
        (Complex.I * (t / ‖x‖ : ℝ)) := by
  have hs : 0 ≤ t ^ 2 + ‖x‖ ^ 2 := by positivity
  rw [chainKernelA_neg_eq_gegenbauer (by norm_num : 2 ≤ 3) k hk ht hx, poissonConst_three,
    show (3 : ℕ) + 2 * k - 1 = 2 * (k + 1) by omega, pow_mul, Real.sq_sqrt hs,
    show -(k : ℝ) + 1 - ((3 : ℕ) : ℝ) / 2 = -(k : ℝ) - 1 / 2 by push_cast; ring,
    show (2 : ℝ) - ((3 : ℕ) : ℝ) - 2 * k = -((2 * k + 1 : ℕ) : ℝ) by push_cast; ring,
    show (3 / 2 : ℝ) - ((3 : ℕ) : ℝ) / 2 - k = -((k : ℕ) : ℝ) by push_cast; ring,
    ascPochhammer_eval_neg_natCast, ascPochhammer_eval_neg_natCast, Nat.descFactorial_self]
  congr 3
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hD : ((2 * (n + 1) + 1).descFactorial (n + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.2 (by omega)).ne'
  have : (-1 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

/-- **`B_{−k} = (−1)^k(1/π²)(2^{k−1}(k − 1)!k!/((k + 3)⋯(2k + 1)))
(ρ^{k−1}x̲/(x₀² + ρ²)^{k+1}) i^{k−1} C_{k−1}^{−k−1/2}(i x₀/ρ)`** in `ℝ⁴₊`, in each coordinate,
`k ≥ 1`, `x̲ ≠ 0`; `(k + 3)⋯(2k + 1) = (2k + 1)!/(k + 2)!`. -/
theorem chainKernelB_neg_gegenbauer_dimFour (k : ℕ) (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t)
    (j : Fin 3) {x : 𝔼₃} (hx : x ≠ 0) :
    chainKernelB (-(k : ℤ)) j (x, t) =
      (((-1) ^ k * (1 / π ^ 2) * (2 ^ (k - 1) * (k - 1).factorial * k.factorial /
        (2 * k + 1).descFactorial (k - 1)) * (‖x‖ ^ (k - 1) * x j / (t ^ 2 + ‖x‖ ^ 2) ^ (k + 1)) :
          ℝ) : ℂ) *
      Complex.I ^ (k - 1) * ((gegenbauerPolynomial (-(k : ℝ) - 1 / 2) (k - 1)).map
        (algebraMap ℝ ℂ)).eval (Complex.I * (t / ‖x‖ : ℝ)) := by
  have hs : 0 ≤ t ^ 2 + ‖x‖ ^ 2 := by positivity
  rw [chainKernelB_neg_eq_gegenbauer (by norm_num : 2 ≤ 3) k hk ht j hx, poissonConst_three,
    show (3 : ℕ) + 2 * k - 1 = 2 * (k + 1) by omega, pow_mul, Real.sq_sqrt hs,
    show -(k : ℝ) + 1 - ((3 : ℕ) : ℝ) / 2 = -(k : ℝ) - 1 / 2 by push_cast; ring,
    show (2 : ℝ) - ((3 : ℕ) : ℝ) - 2 * k = -((2 * k + 1 : ℕ) : ℝ) by push_cast; ring,
    show (3 / 2 : ℝ) - ((3 : ℕ) : ℝ) / 2 - k = -((k : ℕ) : ℝ) by push_cast; ring,
    ascPochhammer_eval_neg_natCast, ascPochhammer_eval_neg_natCast]
  congr 3
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hD : ((2 * (n + 1) + 1).descFactorial n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.2 (by omega)).ne'
  have hF : ((n + 1).descFactorial n : ℝ) = (n + 1).factorial := by
    have := Nat.factorial_mul_descFactorial (show n ≤ n + 1 by omega)
    rw [show n + 1 - n = 1 by omega, Nat.factorial_one, one_mul] at this
    exact_mod_cast this
  have : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [Nat.add_sub_cancel]
  rw [hF]
  field_simp

/-! ## The boundary values as finite parts -/

/-- `N(1) = π^{(m+1)/2}/Γ((m + 1)/2) = σ_{m+1}/2` on `ℝᵐ`. -/
theorem radialNormalizer_one_eq_sphereAreaHS :
    radialNormalizer 𝔼 1 = ((sphereAreaHS m / 2 : ℝ) : ℂ) := by
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, radialNormalizer_ofReal, finrank_euclideanSpace_fin,
    sphereAreaHS, add_comm (1 : ℝ)]
  congr 1
  ring

variable (m) in
/-- **The constants of `a_{−2ℓ}`** as a multiple of `Fp r^{1−m−2ℓ}`, `ℓ = n + 1`:
`c₀ = 2/σ_{m+1}`, `c_{n+1} = −(2n + 3)(2n + 1 + m)c_n`. -/
def boundaryCoeffA : ℕ → ℝ
  | 0 => poissonConst m
  | n + 1 => -((2 * n + 3) * (2 * n + 1 + m)) * boundaryCoeffA n

variable (m) in
/-- **The constants of `b_{−2n−1}`** as a multiple of `Fp ω r^{−m−2n}`:
`c₀ = −2/σ_{m+1}`, `c_{n+1} = −(2n + 1)(2n + 1 + m)c_n`. -/
def boundaryCoeffB : ℕ → ℝ
  | 0 => -poissonConst m
  | n + 1 => -((2 * n + 1) * (2 * n + 1 + m)) * boundaryCoeffB n

theorem neg_two_pi_pow_mul_radialNormalizer_A (n : ℕ) :
    ((-(2 * π)) ^ (2 * n + 1) : ℂ) * radialNormalizer 𝔼 (-1 - m - 2 * n) =
      (boundaryCoeffA m n : ℂ) * radialNormalizer 𝔼 (2 * n + 1) := by
  have hrec : ∀ s : ℂ, radialNormalizer 𝔼 (s + 2) * ((s + m) / 2) = π * radialNormalizer 𝔼 s :=
    fun s => by simpa using radialNormalizer_add_two_mul (V := 𝔼) s
  induction n with
  | zero =>
    have h := hrec (-1 - m)
    rw [show (-1 - (m : ℂ)) + 2 = 1 - m by ring, radialNormalizer_one_sub] at h
    have hσ : (sphereAreaHS m : ℂ) ≠ 0 := by exact_mod_cast (sphereAreaHS_pos (m := m)).ne'
    simp only [Nat.cast_zero, mul_zero, sub_zero, zero_add, pow_one]
    rw [boundaryCoeffA, ← two_div_sphereAreaHS, radialNormalizer_one_eq_sphereAreaHS]
    push_cast
    field_simp
    linear_combination (2 : ℂ) * h
  | succ n ih =>
    have h1 := hrec (-1 - m - 2 * n - 2)
    have h2 := hrec (2 * n + 1)
    rw [show (-1 - (m : ℂ) - 2 * n - 2) + 2 = -1 - m - 2 * n by ring] at h1
    rw [show (2 * (n : ℂ) + 1) + 2 = 2 * ((n : ℂ) + 1) + 1 by ring] at h2
    rw [boundaryCoeffA, show -1 - (m : ℂ) - 2 * ((n + 1 : ℕ) : ℂ) = -1 - m - 2 * n - 2 by
      push_cast; ring]
    push_cast
    linear_combination (-4 * π * (-(2 * π)) ^ (2 * n + 1) : ℂ) * h1 +
      (-2 * π * (2 * n + 3) : ℂ) * ih + (2 * (2 * n + 3) * boundaryCoeffA m n : ℂ) * h2

theorem neg_two_pi_pow_mul_radialNormalizer_B (n : ℕ) :
    -((-(2 * π)) ^ (2 * n) : ℂ) * radialNormalizer 𝔼 (1 - m - 2 * n) =
      (boundaryCoeffB m n : ℂ) * radialNormalizer 𝔼 (2 * n + 1) := by
  have hrec : ∀ s : ℂ, radialNormalizer 𝔼 (s + 2) * ((s + m) / 2) = π * radialNormalizer 𝔼 s :=
    fun s => by simpa using radialNormalizer_add_two_mul (V := 𝔼) s
  induction n with
  | zero =>
    have hσ : (sphereAreaHS m : ℂ) ≠ 0 := by exact_mod_cast (sphereAreaHS_pos (m := m)).ne'
    simp only [Nat.cast_zero, mul_zero, sub_zero, zero_add, pow_zero,
      radialNormalizer_one_sub]
    rw [boundaryCoeffB, ← two_div_sphereAreaHS, radialNormalizer_one_eq_sphereAreaHS]
    push_cast
    field_simp
  | succ n ih =>
    have h1 := hrec (1 - m - 2 * n - 2)
    have h2 := hrec (2 * n + 1)
    rw [show (1 - (m : ℂ) - 2 * n - 2) + 2 = 1 - m - 2 * n by ring] at h1
    rw [show (2 * (n : ℂ) + 1) + 2 = 2 * ((n : ℂ) + 1) + 1 by ring] at h2
    rw [boundaryCoeffB, show 1 - (m : ℂ) - 2 * ((n + 1 : ℕ) : ℂ) = 1 - m - 2 * n - 2 by
      push_cast; ring]
    push_cast
    linear_combination (4 * π * (-(2 * π)) ^ (2 * n) : ℂ) * h1 +
      (-2 * π * (2 * n + 1) : ℂ) * ih + (2 * (2 * n + 1) * boundaryCoeffB m n : ℂ) * h2

variable {f : EuclideanPoint m → ℝ}

/-- **`a_{−2ℓ} = c_{ℓ−1} Fp r^{1−m−2ℓ}`** on a real test function, `ℓ = n + 1`, with the constants
`boundaryCoeffA`: the boundary value `((−2π)^{2ℓ−1}/N(2ℓ − 1))T*_{1−m−2ℓ}` read through
`T*_λ = N(λ) Fp r^λ` ([BDeS04b, §3]). -/
theorem chainDistA_neg_two_mul_testSchwartz (hm : 0 < m) (hf : ContDiff ℝ ∞ f)
    (hcs : HasCompactSupport f) (n : ℕ) :
    chainDistA (m := m) (-(2 * ((n : ℤ) + 1))) 0 (testSchwartz hf hcs) =
      (boundaryCoeffA m n : ℂ) * (radialFinitePart m (1 - m - 2 * (n + 1)) f : ℂ) := by
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  obtain ⟨hA, -⟩ := chainDist_zero_eq_tStar_uStar hm (k := -(2 * ((n : ℤ) + 1))) (by omega)
    ⟨0, hm⟩
  have hs : ∀ l : ℕ, (1 - m - 2 * (n + 1) : ℝ) ≠ -(m : ℝ) - 2 * l := fun l h => by
    have h' : ((2 * l : ℕ) : ℝ) = ((2 * n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_injective h'
    omega
  rw [hA, smul_apply, smul_eq_mul,
    show -(m : ℂ) + ((-(2 * ((n : ℤ) + 1)) : ℤ) : ℂ) + 1 = ((1 - m - 2 * (n + 1) : ℝ) : ℂ) by
      push_cast; ring, tStar_testSchwartz_eq_radialFinitePart hm hf hcs hs,
    show -(-(2 * ((n : ℤ) + 1))) - 1 = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have key := neg_two_pi_pow_mul_radialNormalizer_A (m := m) n
  have hN : radialNormalizer 𝔼 (2 * n + 1) ≠ 0 :=
    radialNormalizer_ne_zero_of_re_pos (by simp; positivity)
  rw [show ((1 - m - 2 * (n + 1) : ℝ) : ℂ) = -1 - m - 2 * n by push_cast; ring]
  push_cast at key ⊢
  field_simp
  linear_combination (radialFinitePart m (1 - m - 2 * (n + 1)) f : ℂ) * key

/-- **`b_{−2n−1} = c_n Fp ω r^{−m−2n}`** on a real test function, in each coordinate, with the
constants `boundaryCoeffB`: `−((−2π)^{2n}/N(2n + 1))U*_{−m−2n}` read through
`U*_λ = N(λ + 1) Fp ω r^λ`; at `n = 0`, `b_{−1} = H = −(2/σ_{m+1}) Pv ω/r^m`. -/
theorem chainDistB_neg_two_mul_add_one_testSchwartz (hm : 0 < m) (hf : ContDiff ℝ ∞ f)
    (hcs : HasCompactSupport f) (n : ℕ) (j : Fin m) :
    chainDistB (m := m) (-(2 * (n : ℤ) + 1)) 0 j (testSchwartz hf hcs) =
      (boundaryCoeffB m n : ℂ) * (radialFinitePartCoord m j (-m - 2 * n) f : ℂ) := by
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  obtain ⟨-, hB⟩ := chainDist_zero_eq_tStar_uStar hm (k := -(2 * (n : ℤ) + 1)) (by omega) j
  have hs : ∀ l : ℕ, (-m - 2 * n : ℝ) ≠ -(m : ℝ) - 2 * l - 1 := fun l h => by
    have h' : ((2 * n : ℕ) : ℝ) = ((2 * l + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_injective h'
    omega
  rw [hB, smul_apply, smul_eq_mul,
    show -(m : ℂ) + ((-(2 * (n : ℤ) + 1)) : ℤ) + 1 = ((-m - 2 * n : ℝ) : ℂ) by push_cast; ring,
    uStar_testSchwartz_eq_radialFinitePartCoord hm hf hcs j hs,
    show -(-(2 * (n : ℤ) + 1)) - 1 = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    show ((-(-(2 * (n : ℤ) + 1)) : ℤ) : ℂ) = 2 * n + 1 by push_cast; ring]
  have key := neg_two_pi_pow_mul_radialNormalizer_B (m := m) n
  have hN : radialNormalizer 𝔼 (2 * n + 1) ≠ 0 :=
    radialNormalizer_ne_zero_of_re_pos (by simp; positivity)
  rw [show ((-m - 2 * n : ℝ) : ℂ) + 1 = 1 - m - 2 * n by push_cast; ring]
  push_cast at key ⊢
  field_simp
  linear_combination (radialFinitePartCoord m j (-m - 2 * n) f : ℂ) * key

/-! ### The constants in `ℝ³₊` and `ℝ⁴₊` -/

theorem boundaryCoeffA_two (n : ℕ) :
    boundaryCoeffA 2 n = (-1) ^ n * (1 / (2 * π)) * ((2 * n + 1)‼ : ℝ) ^ 2 := by
  induction n with
  | zero => simp [boundaryCoeffA, poissonConst_two]
  | succ n ih =>
    rw [boundaryCoeffA, ih, show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring,
      Nat.doubleFactorial_add_two]
    push_cast
    ring

theorem boundaryCoeffB_two (n : ℕ) :
    boundaryCoeffB 2 (n + 1) =
      (-1) ^ n * (1 / (2 * π)) * ((2 * n + 1)‼ : ℝ) * ((2 * n + 3)‼ : ℝ) := by
  induction n with
  | zero => simp [boundaryCoeffB, poissonConst_two]; ring
  | succ n ih =>
    rw [boundaryCoeffB, ih, show 2 * (n + 1) + 3 = 2 * n + 3 + 2 by ring,
      Nat.doubleFactorial_add_two (2 * n + 3), show 2 * (n + 1) + 1 = 2 * n + 3 by ring,
      show (2 * n + 3)‼ = (2 * n + 3) * (2 * n + 1)‼ from Nat.doubleFactorial_add_two (2 * n + 1)]
    push_cast
    ring

theorem boundaryCoeffA_three (n : ℕ) :
    boundaryCoeffA 3 n = (-1) ^ n * 2 ^ n * ((2 * n + 1)‼ : ℝ) * (n + 1).factorial / π ^ 2 := by
  induction n with
  | zero => simp [boundaryCoeffA, poissonConst_three]
  | succ n ih =>
    rw [boundaryCoeffA, ih, show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring,
      Nat.doubleFactorial_add_two, Nat.factorial_succ (n + 1)]
    push_cast
    ring

theorem boundaryCoeffB_three (n : ℕ) :
    boundaryCoeffB 3 (n + 1) =
      (-1) ^ n * 2 ^ (n + 1) * ((2 * n + 1)‼ : ℝ) * (n + 2).factorial / π ^ 2 := by
  induction n with
  | zero => simp [boundaryCoeffB, poissonConst_three, Nat.factorial]; ring
  | succ n ih =>
    rw [boundaryCoeffB, ih, show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring,
      Nat.doubleFactorial_add_two, Nat.factorial_succ (n + 2)]
    push_cast
    ring

/-- **`a_{−2ℓ} = (−1)^{ℓ−1}(1/2π)((2ℓ − 1)!!)² Fp 1/r^{2ℓ+1}`** in `ℝ³₊`, `ℓ ≥ 1`, on a real
test function. -/
theorem chainDistA_neg_two_mul_testSchwartz_dimThree {f : EuclideanPoint 2 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    chainDistA (m := 2) (-(2 * (ℓ : ℤ))) 0 (testSchwartz hf hcs) =
      (((-1) ^ (ℓ - 1) * (1 / (2 * π)) * ((2 * ℓ - 1)‼ : ℝ) ^ 2 : ℝ) : ℂ) *
        (radialFinitePart 2 (-(2 * ℓ + 1)) f : ℂ) := by
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
  rw [show -(2 * ((n + 1 : ℕ) : ℤ)) = -(2 * ((n : ℤ) + 1)) by push_cast; ring,
    chainDistA_neg_two_mul_testSchwartz two_pos hf hcs n, boundaryCoeffA_two,
    show 2 * (n + 1) - 1 = 2 * n + 1 by omega, Nat.add_sub_cancel]
  congr 3
  push_cast; ring

/-- **`b_{−2ℓ−1} = (−1)^{ℓ−1}(1/2π)(2ℓ − 1)!!(2ℓ + 1)!! Fp ω/r^{2ℓ+2}`** in `ℝ³₊`, `ℓ ≥ 1`, in
each coordinate, on a real test function. -/
theorem chainDistB_neg_two_mul_add_one_testSchwartz_dimThree {f : EuclideanPoint 2 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (j : Fin 2) :
    chainDistB (m := 2) (-(2 * (ℓ : ℤ) + 1)) 0 j (testSchwartz hf hcs) =
      (((-1) ^ (ℓ - 1) * (1 / (2 * π)) * ((2 * ℓ - 1)‼ : ℝ) * ((2 * ℓ + 1)‼ : ℝ) : ℝ) : ℂ) *
        (radialFinitePartCoord 2 j (-(2 * ℓ + 2)) f : ℂ) := by
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
  rw [chainDistB_neg_two_mul_add_one_testSchwartz two_pos hf hcs (n + 1) j, boundaryCoeffB_two,
    show 2 * (n + 1) - 1 = 2 * n + 1 by omega, Nat.add_sub_cancel,
    show 2 * (n + 1) + 1 = 2 * n + 3 by ring]
  congr 3
  push_cast; ring

/-- **`b_{−1} = H = −(1/2π) Pv ω/r²`** in `ℝ³₊`, in each coordinate, on a real test function
(`U_{−2}` is the principal value, `radialFinitePartCoord_neg_eq_integral`). -/
theorem chainDistB_neg_one_testSchwartz_dimThree {f : EuclideanPoint 2 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) (j : Fin 2) :
    chainDistB (m := 2) (-1) 0 j (testSchwartz hf hcs) =
      (-(1 / (2 * π)) : ℂ) * (radialFinitePartCoord 2 j (-2) f : ℂ) := by
  have h := chainDistB_neg_two_mul_add_one_testSchwartz two_pos hf hcs 0 j
  simp only [Nat.cast_zero, mul_zero, zero_add, sub_zero, boundaryCoeffB, poissonConst_two] at h
  rw [show (-1 : ℤ) = -1 by rfl, h]
  push_cast; ring_nf

/-- **`a_{−2ℓ} = (−1)^{ℓ−1}2^{ℓ−1}(2ℓ − 1)!! ℓ! (1/π²) Fp 1/ρ^{2ℓ+2}`** in `ℝ⁴₊`, `ℓ ≥ 1`, on a
real test function. -/
theorem chainDistA_neg_two_mul_testSchwartz_dimFour {f : EuclideanPoint 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    chainDistA (m := 3) (-(2 * (ℓ : ℤ))) 0 (testSchwartz hf hcs) =
      (((-1) ^ (ℓ - 1) * 2 ^ (ℓ - 1) * ((2 * ℓ - 1)‼ : ℝ) * ℓ.factorial * (1 / π ^ 2) : ℝ) : ℂ) *
        (radialFinitePart 3 (-(2 * ℓ + 2)) f : ℂ) := by
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
  rw [show -(2 * ((n + 1 : ℕ) : ℤ)) = -(2 * ((n : ℤ) + 1)) by push_cast; ring,
    chainDistA_neg_two_mul_testSchwartz (by norm_num) hf hcs n, boundaryCoeffA_three,
    show 2 * (n + 1) - 1 = 2 * n + 1 by omega, Nat.add_sub_cancel]
  congr 3
  · ring
  · push_cast; ring

/-- **`b_{−2ℓ−1} = (−1)^{ℓ−1}2^ℓ(2ℓ − 1)!!(ℓ + 1)! (1/π²) Fp ω/ρ^{2ℓ+3}`** in `ℝ⁴₊`, `ℓ ≥ 1`, in
each coordinate, on a real test function. -/
theorem chainDistB_neg_two_mul_add_one_testSchwartz_dimFour {f : EuclideanPoint 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (j : Fin 3) :
    chainDistB (m := 3) (-(2 * (ℓ : ℤ) + 1)) 0 j (testSchwartz hf hcs) =
      (((-1) ^ (ℓ - 1) * 2 ^ ℓ * ((2 * ℓ - 1)‼ : ℝ) * (ℓ + 1).factorial * (1 / π ^ 2) : ℝ) : ℂ) *
        (radialFinitePartCoord 3 j (-(2 * ℓ + 3)) f : ℂ) := by
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
  rw [chainDistB_neg_two_mul_add_one_testSchwartz (by norm_num) hf hcs (n + 1) j,
    boundaryCoeffB_three, show 2 * (n + 1) - 1 = 2 * n + 1 by omega, Nat.add_sub_cancel]
  congr 3
  · ring
  · push_cast; ring

/-- **`b_{−1} = H = −(1/π²) Pv ω/ρ³`** in `ℝ⁴₊`, in each coordinate, on a real test function. -/
theorem chainDistB_neg_one_testSchwartz_dimFour {f : EuclideanPoint 3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) (j : Fin 3) :
    chainDistB (m := 3) (-1) 0 j (testSchwartz hf hcs) =
      (-(1 / π ^ 2) : ℂ) * (radialFinitePartCoord 3 j (-3) f : ℂ) := by
  have h := chainDistB_neg_two_mul_add_one_testSchwartz (by norm_num) hf hcs 0 j
  simp only [Nat.cast_zero, mul_zero, zero_add, sub_zero, boundaryCoeffB, poissonConst_three] at h
  rw [show (-1 : ℤ) = -1 by rfl, h]
  push_cast; ring_nf

/-! ### The boundary values as iterated derivatives of `δ` and `H` -/

/-- **`(−∂)ⁿ` on the chain**: `(−∂)ⁿD(k, 0, a) = D(k − n, 0, a)` for even `n` and
`D(k − n, 0, b)` for odd `n`, and the same with `a`, `b` exchanged. -/
theorem iterate_neg_chainDiracDist_chainDist (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) (n : ℕ) :
    (fun D (ℓ : Module.Dual ℝ Cl) => -chainDiracDist D ℓ)^[n] (chainDist m k 0 ChainCoeff.a) =
        chainDist m (k - n) 0 (if Even n then ChainCoeff.a else ChainCoeff.b) ∧
      (fun D (ℓ : Module.Dual ℝ Cl) => -chainDiracDist D ℓ)^[n] (chainDist m k 0 ChainCoeff.b) =
        chainDist m (k - n) 0 (if Even n then ChainCoeff.b else ChainCoeff.a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hab := neg_chainDiracDist_chainDist_abc hm (k := k - n) (K := k - ((n + 1 : ℕ) : ℤ))
      (by omega) (by push_cast; ring) le_rfl
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1, ih.2]
    by_cases hn : Even n
    · simp only [hn, ↓reduceIte, Nat.even_add_one, not_true_eq_false]
      exact ⟨hab.1, hab.2.1⟩
    · simp only [hn, ↓reduceIte, Nat.even_add_one, not_false_eq_true]
      exact ⟨hab.2.1, hab.1⟩

/-- **`a_{−2ℓ} = (−∂)^{2ℓ−1}H`, `b_{−2ℓ} = (−∂)^{2ℓ−1}δ`, `a_{−2ℓ−1} = ∂^{2ℓ}δ`,
`b_{−2ℓ−1} = ∂^{2ℓ}H`**, `ℓ ≥ 1`, `δ = a_{−1}`, `H = b_{−1}` (`∂^{2ℓ} = (−∂)^{2ℓ}`). -/
theorem chainDist_neg_eq_iterate (hm : 0 < m) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (chainDist m (-(2 * (ℓ : ℤ))) 0 ChainCoeff.a =
        (fun D (ℓ : Module.Dual ℝ Cl) => -chainDiracDist D ℓ)^[2 * ℓ - 1]
          (chainDist m (-1) 0 ChainCoeff.b) ∧
      chainDist m (-(2 * (ℓ : ℤ))) 0 ChainCoeff.b =
        (fun D (ℓ : Module.Dual ℝ Cl) => -chainDiracDist D ℓ)^[2 * ℓ - 1]
          (chainDist m (-1) 0 ChainCoeff.a)) ∧
    (chainDist m (-(2 * (ℓ : ℤ)) - 1) 0 ChainCoeff.a =
        (fun D (ℓ : Module.Dual ℝ Cl) => -chainDiracDist D ℓ)^[2 * ℓ]
          (chainDist m (-1) 0 ChainCoeff.a) ∧
      chainDist m (-(2 * (ℓ : ℤ)) - 1) 0 ChainCoeff.b =
        (fun D (ℓ : Module.Dual ℝ Cl) => -chainDiracDist D ℓ)^[2 * ℓ]
          (chainDist m (-1) 0 ChainCoeff.b)) := by
  have ho := iterate_neg_chainDiracDist_chainDist hm (k := -1) (by omega) (2 * ℓ - 1)
  have he := iterate_neg_chainDiracDist_chainDist hm (k := -1) (by omega) (2 * ℓ)
  have hodd : ¬ Even (2 * ℓ - 1) := by
    rw [Nat.not_even_iff_odd]; exact ⟨ℓ - 1, by omega⟩
  have hk1 : (-1 : ℤ) - ((2 * ℓ - 1 : ℕ) : ℤ) = -(2 * (ℓ : ℤ)) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hk2 : (-1 : ℤ) - ((2 * ℓ : ℕ) : ℤ) = -(2 * (ℓ : ℤ)) - 1 := by push_cast; ring
  simp only [hodd, even_two_mul, ↓reduceIte, hk1, hk2] at ho he
  exact ⟨⟨ho.2.symm, ho.1.symm⟩, he.1.symm, he.2.symm⟩

/-! ## The boundary values that are functions -/

/-- **`a₀ = −(1/2π)(1/r)`** in `ℝ³₊`. -/
theorem isFunctionDist_chainDistA_zero_zero_dimThree :
    IsFunctionDist (chainDistA (m := 2) 0 0) fun x => ((-(1 / (2 * π)) / ‖x‖ : ℝ) : ℂ) := by
  rw [chainDistA_zero_zero le_rfl, sphereAreaHS_two,
    show -((2 : ℕ) : ℂ) + 1 = ((-1 : ℝ) : ℂ) by push_cast; ring]
  refine isFunctionDist_smul_tStar two_pos (by norm_num) fun x hx => ?_
  rw [show ((-1 : ℝ) : ℂ) = 1 - ((2 : ℕ) : ℂ) by push_cast; ring,
    radialNormalizer_one_sub, show ((1 - ((2 : ℕ) : ℂ)) : ℂ) = ((-1 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_cpow (norm_nonneg x), Real.rpow_neg_one]
  push_cast
  field_simp
  ring

/-- **`a₀ = −(1/2π²)(1/ρ²)`** in `ℝ⁴₊`. -/
theorem isFunctionDist_chainDistA_zero_zero_dimFour :
    IsFunctionDist (chainDistA (m := 3) 0 0) fun x => ((-(1 / (2 * π ^ 2)) / ‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [chainDistA_zero_zero (by norm_num), sphereAreaHS_three,
    show -((3 : ℕ) : ℂ) + 1 = ((-2 : ℝ) : ℂ) by push_cast; ring]
  refine isFunctionDist_smul_tStar (by norm_num) (by norm_num) fun x hx => ?_
  rw [show ((-2 : ℝ) : ℂ) = 1 - ((3 : ℕ) : ℂ) by push_cast; ring,
    radialNormalizer_one_sub, show ((1 - ((3 : ℕ) : ℂ)) : ℂ) = ((-2 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_cpow (norm_nonneg x), Real.rpow_neg (norm_nonneg x),
    Real.rpow_two]
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  push_cast
  field_simp
  ring

/-- **`b₀ = (1/2π) x̲/r²`** in `ℝ³₊`, in each coordinate. -/
theorem isFunctionDist_chainDistB_zero_zero_dimThree (j : Fin 2) :
    IsFunctionDist (chainDistB (m := 2) 0 0 j)
      fun x => ((1 / (2 * π) * (x j / ‖x‖ ^ 2) : ℝ) : ℂ) := by
  rw [chainDistB_zero_zero le_rfl, show -((2 : ℕ) : ℂ) + 1 = ((-1 : ℝ) : ℂ) by push_cast; ring]
  refine isFunctionDist_smul_uStar two_pos (by norm_num) j fun x hx => ?_
  rw [show ((-1 : ℝ) : ℂ) + 1 = ((0 : ℝ) : ℂ) by push_cast; ring, radialNormalizer_ofReal,
    finrank_euclideanSpace_fin, ← Complex.ofReal_cpow (norm_nonneg x), Real.rpow_neg_one]
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  norm_num [Real.Gamma_one]
  field_simp

/-- **`b₀ = (1/4π) x̲/ρ³`** in `ℝ⁴₊`, in each coordinate. -/
theorem isFunctionDist_chainDistB_zero_zero_dimFour (j : Fin 3) :
    IsFunctionDist (chainDistB (m := 3) 0 0 j)
      fun x => ((1 / (4 * π) * (x j / ‖x‖ ^ 3) : ℝ) : ℂ) := by
  rw [chainDistB_zero_zero (by norm_num), show -((3 : ℕ) : ℂ) + 1 = ((-2 : ℝ) : ℂ) by
    push_cast; ring]
  refine isFunctionDist_smul_uStar (by norm_num) (by norm_num) j fun x hx => ?_
  rw [show ((-2 : ℝ) : ℂ) + 1 = ((-1 : ℝ) : ℂ) by push_cast; ring, radialNormalizer_ofReal,
    finrank_euclideanSpace_fin, ← Complex.ofReal_cpow (norm_nonneg x),
    Real.rpow_neg (norm_nonneg x), Real.rpow_two]
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hs : √π * √π = π := Real.mul_self_sqrt pi_pos.le
  have : 0 < √π := Real.sqrt_pos.2 pi_pos
  have hP : π ^ ((3 : ℝ) / 2) = π * √π := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add pi_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hG : Real.Gamma (3 / 2) = √π / 2 := by
    rw [show (3 : ℝ) / 2 = (1 : ℕ) + 1 / 2 by norm_num, Real.Gamma_nat_add_half]; norm_num
  norm_num [Real.Gamma_one, hP, hG]
  field_simp
  linear_combination

/-- **`a₁ = (1/4π)(1/ρ)`** in `ℝ⁴₊`. -/
theorem isFunctionDist_chainDistA_one_zero_dimFour :
    IsFunctionDist (chainDistA (m := 3) 1 0) fun x => ((1 / (4 * π) / ‖x‖ : ℝ) : ℂ) := by
  rw [chainDistA_one_zero le_rfl, show -((3 : ℕ) : ℂ) + 2 = ((-1 : ℝ) : ℂ) by push_cast; ring]
  refine isFunctionDist_smul_tStar (by norm_num) (by norm_num) fun x hx => ?_
  rw [radialNormalizer_ofReal, finrank_euclideanSpace_fin, ← Complex.ofReal_cpow (norm_nonneg x),
    Real.rpow_neg_one]
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hs : √π * √π = π := Real.mul_self_sqrt pi_pos.le
  have : 0 < √π := Real.sqrt_pos.2 pi_pos
  have hP : π ^ ((3 : ℝ) / 2) = π * √π := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add pi_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hG : Real.Gamma (3 / 2) = √π / 2 := by
    rw [show (3 : ℝ) / 2 = (1 : ℕ) + 1 / 2 by norm_num, Real.Gamma_nat_add_half]; norm_num
  norm_num [Real.Gamma_one, hP, hG]
  field_simp
  linear_combination

/-- **`b₁ = −(1/2π²) x̲/ρ²`** in `ℝ⁴₊`, in each coordinate. -/
theorem isFunctionDist_chainDistB_one_zero_dimFour (j : Fin 3) :
    IsFunctionDist (chainDistB (m := 3) 1 0 j)
      fun x => ((-(1 / (2 * π ^ 2)) * (x j / ‖x‖ ^ 2) : ℝ) : ℂ) := by
  rw [chainDistB_one_zero le_rfl, sphereAreaHS_three,
    show -((3 : ℕ) : ℂ) + 2 = ((-1 : ℝ) : ℂ) by push_cast; ring]
  refine isFunctionDist_smul_uStar (by norm_num) (by norm_num) j fun x hx => ?_
  rw [show ((-1 : ℝ) : ℂ) + 1 = ((0 : ℝ) : ℂ) by push_cast; ring, radialNormalizer_ofReal,
    finrank_euclideanSpace_fin, ← Complex.ofReal_cpow (norm_nonneg x), Real.rpow_neg_one]
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hs : √π * √π = π := Real.mul_self_sqrt pi_pos.le
  have : 0 < √π := Real.sqrt_pos.2 pi_pos
  have hP : π ^ ((3 : ℝ) / 2) = π * √π := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add pi_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hG : Real.Gamma (3 / 2) = √π / 2 := by
    rw [show (3 : ℝ) / 2 = (1 : ℕ) + 1 / 2 by norm_num, Real.Gamma_nat_add_half]; norm_num
  norm_num [hP, hG]
  field_simp

/-! ## Green's function -/

/-- **`½A₀ = −(1/4π)(1/(x₀² + r²)^{1/2})`**, Green's function of `ℝ³`, in `ℝ³₊`. -/
theorem half_chainKernelA_zero_dimThree {t : ℝ} (ht : 0 < t) (x : 𝔼₂) :
    (2⁻¹ : ℂ) * chainKernelA 0 (x, t) =
      ((-(1 / (4 * π)) * (1 / √(t ^ 2 + ‖x‖ ^ 2)) : ℝ) : ℂ) := by
  have hs : 0 ≤ t ^ 2 + ‖x‖ ^ 2 := by positivity
  rw [chainKernelA_zero_eq le_rfl ht x, poissonConst_two,
    show -(((2 : ℕ) : ℝ) - 1) / 2 = -(1 / 2) by norm_num, Real.rpow_neg hs, ← Real.sqrt_eq_rpow]
  push_cast
  ring

/-- **`½A₀ = −(1/4π²)(1/(x₀² + ρ²))`**, Green's function of `ℝ⁴`, in `ℝ⁴₊`. -/
theorem half_chainKernelA_zero_dimFour {t : ℝ} (ht : 0 < t) (x : 𝔼₃) :
    (2⁻¹ : ℂ) * chainKernelA 0 (x, t) =
      ((-(1 / (4 * π ^ 2)) * (1 / (t ^ 2 + ‖x‖ ^ 2)) : ℝ) : ℂ) := by
  have hs : 0 ≤ t ^ 2 + ‖x‖ ^ 2 := by positivity
  rw [chainKernelA_zero_eq (by norm_num) ht x, poissonConst_three,
    show -(((3 : ℕ) : ℝ) - 1) / 2 = -1 by norm_num, Real.rpow_neg_one]
  push_cast
  ring

/-! ## Errata -/

theorem cliffordScalarCoord_conjGenZero_mul_ι (j : Fin m) :
    cliffordScalarCoord (m + 1) (conjGenZero m * ι (standardBasisVector j.succ)) = 0 := by
  rw [conjGenZero, cliffordConj_ι, neg_mul, map_neg, cliffordScalarCoord_ι_mul_ι]
  simp [standardBasisVector, Pi.single_apply, Fin.succ_ne_zero]

/-- The scalar part of `½a + ½ē₀b` is `½a`. -/
theorem cliffordEvalC_scalarCoord_halfSpacePairC (a : ℂ) (b : Fin m → ℂ) :
    cliffordEvalC (cliffordScalarCoord (m + 1)) (halfSpacePairC a b) = 2⁻¹ * a := by
  rw [cliffordEvalC_halfSpacePairC]
  simp only [cliffordScalarCoord_one, cliffordScalarCoord_conjGenZero_mul_ι, Complex.ofReal_zero,
    Complex.ofReal_one, mul_zero, Finset.sum_const_zero, add_zero, mul_one]

/-- **The printed `D̄A_{−1} = D̄(ē₀B_{−1}) = C₀` fails** (pp. 8, 14; read
`D̄A₁ = D̄(ē₀B₁) = C₀`), in every dimension `m ≥ 2`: `D̄A_{−1} = D̄(ē₀B_{−1}) = C_{−2}`, whose
scalar part `½A_{−2}` differs from `½A₀` at `(x̲, x₀) = (0, 1)`. -/
theorem not_cauchyRiemannConjHS_chainKernel_neg_one_eq_zero_printed (hm : 2 ≤ m) :
    (¬ ∀ q : 𝔼 × ℝ, 0 < q.2 →
      cauchyRiemannConjHS (chainKernel m (-1) ChainCoeff.a) q = chainKernel m 0 ChainCoeff.c q) ∧
    ¬ ∀ q : 𝔼 × ℝ, 0 < q.2 →
      cauchyRiemannConjHS (chainKernel m (-1) ChainCoeff.e0b) q =
        chainKernel m 0 ChainCoeff.c q := by
  have hq : (0 : ℝ) < ((0 : 𝔼), (1 : ℝ)).2 := one_pos
  have hD := potentials_chainKernel_a_e0b (m := m) (by omega) (k := -1) (K := -2) (by omega)
    (by norm_num) hq
  have hne : chainKernel m (-2) ChainCoeff.c ((0 : 𝔼), 1) ≠
      chainKernel m 0 ChainCoeff.c ((0 : 𝔼), 1) := fun h => by
    have h' := congrArg (cliffordEvalC (cliffordScalarCoord (m + 1))) h
    rw [chainKernel_c_eq_halfSpacePair (by omega) hq, chainKernel_c_eq_halfSpacePair (by omega) hq,
      halfSpacePair, halfSpacePair, cliffordEvalC_scalarCoord_halfSpacePairC,
      cliffordEvalC_scalarCoord_halfSpacePairC, chainKernelA_neg_two_eq (by omega) one_pos,
      chainKernelA_zero_eq hm one_pos] at h'
    have hc := (two_div_sphereAreaHS (m := m)) ▸ div_pos two_pos (sphereAreaHS_pos (m := m))
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    generalize poissonConst m = c at h' hc
    simp only [norm_zero, one_pow, zero_pow two_ne_zero, add_zero, Real.one_rpow, mul_one,
      zero_sub] at h'
    have h2 := mul_left_cancel₀ (inv_ne_zero (two_ne_zero' ℂ)) h'
    have h'' : c * -(m : ℝ) = -(c / ((m : ℝ) - 1)) := by exact_mod_cast h2
    have h1 : (m : ℝ) - 1 ≠ 0 := by linarith
    field_simp at h''
    nlinarith
  exact ⟨fun H => hne (hD.1.symm.trans (H _ hq)), fun H => hne (hD.2.symm.trans (H _ hq))⟩

/-- **The printed `∂B₀ = −(1/π²) x₀/(x₀² + ρ²) = −P` fails** in `ℝ⁴₊` (p. 13): `−∂B₀ = A_{−1} = P =
(1/π²) x₀/(x₀² + ρ²)²`, which differs at `(x̲, x₀) = (0, 2)`. -/
theorem not_spatialDiracHS_chainKernel_zero_b_printed_dimFour :
    ¬ ∀ q : 𝔼₃ × ℝ, 0 < q.2 → spatialDiracHS (chainKernel 3 0 ChainCoeff.b) q =
      ((-(1 / π ^ 2 * q.2 / (q.2 ^ 2 + ‖q.1‖ ^ 2)) : ℝ) : ℂ) • cliffordC (3 + 1) 1 := by
  intro H
  have hq : (0 : ℝ) < ((0 : 𝔼₃), (2 : ℝ)).2 := two_pos
  have h := neg_spatialDiracHS_chainKernel_eq (m := 3) (by norm_num) (k := 0) (K := -1)
    (by norm_num) (by norm_num) ChainCoeff.b_mul_b hq
  rw [H _ hq, chainKernel_a, (chainKernel_neg_one_dimFour two_pos 0 0).1] at h
  have h' := congrArg (cliffordEvalC (cliffordScalarCoord (3 + 1))) h
  simp only [map_neg, map_smul, cliffordEvalC_cliffordC, cliffordScalarCoord_one,
    smul_eq_mul, Complex.ofReal_one, mul_one, norm_zero] at h'
  have hπ := Real.pi_pos
  rw [Complex.ofReal_neg, neg_neg] at h'
  have h'' := Complex.ofReal_injective h'
  field_simp at h''
  norm_num at h''

/-! ## The upstream monogenic potentials in `ℝ³₊` and `ℝ⁴₊` -/

theorem contDiffOn_halfSpacePair_ofReal {f : 𝔼 × ℝ → ℝ} {g : Fin m → 𝔼 × ℝ → ℝ}
    {S : Set (𝔼 × ℝ)} (hf : ContDiffOn ℝ 1 f S) (hg : ∀ j, ContDiffOn ℝ 1 (g j) S) :
    ContDiffOn ℝ 1 (halfSpacePair (fun q => (f q : ℂ)) fun j q => (g j q : ℂ)) S := by
  have h : halfSpacePair (fun q => (f q : ℂ)) (fun j q => (g j q : ℂ)) = fun q =>
      (2⁻¹ : ℂ) • ((f q : ℂ) • cliffordC (m + 1) 1 + ∑ j : Fin m, (g j q : ℂ) •
        cliffordC (m + 1) (conjGenZero m * ι (standardBasisVector j.succ))) := rfl
  rw [h]
  have hc : ∀ {u : 𝔼 × ℝ → ℝ}, ContDiffOn ℝ 1 u S → ContDiffOn ℝ 1 (fun q => (u q : ℂ)) S :=
    fun hu => Complex.ofRealCLM.contDiff.comp_contDiffOn hu
  exact (((hc hf).smul contDiffOn_const).add (ContDiffOn.sum fun j _ =>
    (hc (hg j)).smul contDiffOn_const)).const_smul _

/-- **`A₁` and `ē₀B₁` are conjugate harmonic potentials of `C₀` in `ℝ³₊`, and
`C₁ = ½A₁ + ½ē₀B₁` is a monogenic potential of `C₀`** [BDeBDeS14b, §3.3, p. 8]: `D̄A₁ = D̄(ē₀B₁) = D̄C₁ = ½A₀ + ½ē₀B₀` and
`DC₁ = 0`, `x₀ > 0`. -/
theorem potentials_one_dimThree {q : 𝔼₂ × ℝ} (hq : 0 < q.2) :
    cauchyRiemannConjHS (fun q => (potentialA3 1 q : ℂ) • cliffordC (2 + 1) 1) q =
        halfSpacePair (fun q => (potentialA3 0 q : ℂ)) (fun i q => (potentialB3 0 i q : ℂ)) q ∧
      cauchyRiemannConjHS (fun q => ∑ i : Fin 2, (potentialB3 1 i q : ℂ) •
        cliffordC (2 + 1) (conjGenZero 2 * CliffordAlgebra.ι (euclideanQuadraticForm (2 + 1))
          (standardBasisVector i.succ))) q =
        halfSpacePair (fun q => (potentialA3 0 q : ℂ)) (fun i q => (potentialB3 0 i q : ℂ)) q ∧
      cauchyRiemannConjHS (halfSpacePair (fun q => (potentialA3 1 q : ℂ))
          fun i q => (potentialB3 1 i q : ℂ)) q =
        halfSpacePair (fun q => (potentialA3 0 q : ℂ)) (fun i q => (potentialB3 0 i q : ℂ)) q ∧
      cauchyRiemannHS (halfSpacePair (fun q => (potentialA3 1 q : ℂ))
        fun i q => (potentialB3 1 i q : ℂ)) q = 0 :=
  potentials_halfSpacePair_ofReal ((contDiffAt_potentialA3_one (n := 1) hq).differentiableAt
    one_ne_zero) (fun i => (contDiffAt_potentialB3 (n := 1) 1 i hq).differentiableAt one_ne_zero)
    (fderiv_potentialA3_one_time hq) (fderiv_potentialB3_one_time hq)
    (neg_fderiv_potentialA3_one_coord hq) (sum_fderiv_potentialB3_one hq)
    (fderiv_potentialB3_one_comm hq)

/-- **`C₂ = ½A₂ + ½ē₀B₂` is a monogenic potential of `C₁` in `ℝ³₊`** [BDeBDeS14b, §3.3, p. 8]:
`D̄A₂ = D̄(ē₀B₂) = D̄C₂ = ½A₁ + ½ē₀B₁` and `DC₂ = 0`, `x₀ > 0`. -/
theorem potentials_two_dimThree {q : 𝔼₂ × ℝ} (hq : 0 < q.2) :
    cauchyRiemannConjHS (fun q => (potentialA3 2 q : ℂ) • cliffordC (2 + 1) 1) q =
        halfSpacePair (fun q => (potentialA3 1 q : ℂ)) (fun i q => (potentialB3 1 i q : ℂ)) q ∧
      cauchyRiemannConjHS (fun q => ∑ i : Fin 2, (potentialB3 2 i q : ℂ) •
        cliffordC (2 + 1) (conjGenZero 2 * CliffordAlgebra.ι (euclideanQuadraticForm (2 + 1))
          (standardBasisVector i.succ))) q =
        halfSpacePair (fun q => (potentialA3 1 q : ℂ)) (fun i q => (potentialB3 1 i q : ℂ)) q ∧
      cauchyRiemannConjHS (halfSpacePair (fun q => (potentialA3 2 q : ℂ))
          fun i q => (potentialB3 2 i q : ℂ)) q =
        halfSpacePair (fun q => (potentialA3 1 q : ℂ)) (fun i q => (potentialB3 1 i q : ℂ)) q ∧
      cauchyRiemannHS (halfSpacePair (fun q => (potentialA3 2 q : ℂ))
        fun i q => (potentialB3 2 i q : ℂ)) q = 0 :=
  potentials_halfSpacePair_ofReal ((contDiffAt_potentialA3_two (n := 1) hq).differentiableAt
    one_ne_zero) (fun i => (contDiffAt_potentialB3 (n := 1) 2 i hq).differentiableAt one_ne_zero)
    (fderiv_potentialA3_two_time hq) (fderiv_potentialB3_two_time hq)
    (neg_fderiv_potentialA3_two_coord hq) (sum_fderiv_potentialB3_two hq)
    (fderiv_potentialB3_two_comm hq)

/-- **`½A₀ + ½ē₀B₀` is the Cauchy kernel's monogenic potential `C₀`** of the chain at `m = 2`,
`x̲ ≠ 0`. -/
theorem halfSpacePair_potential_zero_dimThree {q : 𝔼₂ × ℝ} (hq : 0 < q.2) (hx : q.1 ≠ 0) :
    halfSpacePair (fun q => (potentialA3 0 q : ℂ)) (fun i q => (potentialB3 0 i q : ℂ)) q =
      chainKernel 2 0 ChainCoeff.c q := by
  obtain ⟨x, t⟩ := q
  rw [chainKernel_c_eq_halfSpacePair (by norm_num) hq, halfSpacePair, halfSpacePair,
    chainKernelA_zero_eq_potentialA3 hq]
  congr 1
  funext i
  rw [(chainKernelB_zero_eq_potentialB3 hq i hx).1]

/-- **`C₁` and `C₂` are monogenic in `ℝ³₊`**. -/
theorem isMonogenicHS_potential_one_two_dimThree :
    IsMonogenicHS (halfSpacePair (fun q => (potentialA3 1 q : ℂ))
        fun i q => (potentialB3 1 i q : ℂ)) {q : 𝔼₂ × ℝ | 0 < q.2} ∧
      IsMonogenicHS (halfSpacePair (fun q => (potentialA3 2 q : ℂ))
        fun i q => (potentialB3 2 i q : ℂ)) {q : 𝔼₂ × ℝ | 0 < q.2} :=
  ⟨⟨contDiffOn_halfSpacePair_ofReal (contDiffOn_potentialA3 (by norm_num))
      (fun i => contDiffOn_potentialB3 1 i), fun q hq => by
      rw [diracHS_eq_cauchyRiemannHS, (potentials_one_dimThree hq).2.2.2, map_zero, smul_zero]⟩,
    ⟨contDiffOn_halfSpacePair_ofReal (contDiffOn_potentialA3 (by norm_num))
      (fun i => contDiffOn_potentialB3 2 i), fun q hq => by
      rw [diracHS_eq_cauchyRiemannHS, (potentials_two_dimThree hq).2.2.2, map_zero, smul_zero]⟩⟩

/-- **`C₂ = ½A₂ + ½ē₀B₂` is a monogenic potential of `C₁` in `ℝ⁴₊`** [BDeBDeS14b, §4.3, p. 15]:
`D̄A₂ = D̄(ē₀B₂) = D̄C₂ = ½A₁ + ½ē₀B₁` and `DC₂ = 0`, off the axis `x̲ = 0`. -/
theorem potentials_two_dimFour {q : 𝔼₃ × ℝ} (hq : q ∈ offAxis4) :
    cauchyRiemannConjHS (fun q => (potentialA4 2 q : ℂ) • cliffordC (3 + 1) 1) q =
        halfSpacePair (fun q => (potentialA4 1 q : ℂ)) (fun i q => (potentialB4 1 i q : ℂ)) q ∧
      cauchyRiemannConjHS (fun q => ∑ i : Fin 3, (potentialB4 2 i q : ℂ) •
        cliffordC (3 + 1) (conjGenZero 3 * CliffordAlgebra.ι (euclideanQuadraticForm (3 + 1))
          (standardBasisVector i.succ))) q =
        halfSpacePair (fun q => (potentialA4 1 q : ℂ)) (fun i q => (potentialB4 1 i q : ℂ)) q ∧
      cauchyRiemannConjHS (halfSpacePair (fun q => (potentialA4 2 q : ℂ))
          fun i q => (potentialB4 2 i q : ℂ)) q =
        halfSpacePair (fun q => (potentialA4 1 q : ℂ)) (fun i q => (potentialB4 1 i q : ℂ)) q ∧
      cauchyRiemannHS (halfSpacePair (fun q => (potentialA4 2 q : ℂ))
        fun i q => (potentialB4 2 i q : ℂ)) q = 0 :=
  potentials_halfSpacePair_ofReal (differentiableAt_potentialA4_two hq)
    (fun i => (contDiffAt_potentialB4_two hq i).differentiableAt one_ne_zero)
    (fderiv_potentialA4_two_time hq) (fderiv_potentialB4_two_time hq)
    (fun i => by rw [fderiv_potentialA4_two_space hq, neg_neg]) (sum_fderiv_potentialB4_two hq)
    (fderiv_potentialB4_two_comm hq)

/-- **`½A₁ + ½ē₀B₁` is the chain's `C₁` at `m = 3`**, `x̲ ≠ 0`. -/
theorem halfSpacePair_potential_one_dimFour {q : 𝔼₃ × ℝ} (hq : q ∈ offAxis4) :
    halfSpacePair (fun q => (potentialA4 1 q : ℂ)) (fun i q => (potentialB4 1 i q : ℂ)) q =
      chainKernel 3 1 ChainCoeff.c q := by
  obtain ⟨x, t⟩ := q
  rw [chainKernel_c_eq_halfSpacePair (by norm_num) hq.1, halfSpacePair, halfSpacePair,
    chainKernelA_one_dimFour hq.1 hq.2]
  congr 1
  funext i
  rw [chainKernelB_one_dimFour hq.1 i hq.2]

/-- **`C₂` is monogenic in `ℝ⁴₊`** off the axis `x̲ = 0`. -/
theorem isMonogenicHS_potential_two_dimFour :
    IsMonogenicHS (halfSpacePair (fun q => (potentialA4 2 q : ℂ))
      fun i q => (potentialB4 2 i q : ℂ)) offAxis4 :=
  ⟨contDiffOn_halfSpacePair_ofReal contDiffOn_potentialA4_two contDiffOn_potentialB4_two,
    fun q hq => by
      rw [diracHS_eq_cauchyRiemannHS, (potentials_two_dimFour hq).2.2.2, map_zero, smul_zero]⟩

end CliffordAnalysis

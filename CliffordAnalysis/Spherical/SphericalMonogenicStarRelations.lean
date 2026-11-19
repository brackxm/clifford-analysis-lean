/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.SphericalMonogenicWFourier
public import ClassicalAnalysis.DistributionTheory.SolidHarmonicProduct

/-!
# The relations between `T*_{λ,p}`, `U*_{λ,p}`, `V*_{λ,p}` and `W*_{λ,p}`

[BDKDE11]. The multiplication by `x` and the action of `∂` from both sides on the four normalized
families of `Spherical/SphericalMonogenicFourier.lean` and `Spherical/SphericalMonogenicWFourier.lean`
([BDKD06], [BDKD06b]), completing the left-hand formulas proved there with their right-hand twins,
and their relation to the families `T*_λ`, `U*_λ` of `p = 0` ([BDeS04b]). Clifford-valued tempered
distributions are read through every linear functional `ℓ` (`cliffordMulLeftX`, `cliffordMulRightX`,
`cliffordDiracLeft`, `cliffordDiracRight`). For a homogeneous monogenic `P_p = ∑ₖ Pₖbₖ`
(`IsCliffordMonogenicHomogeneous`, `bₖ` linearly independent), for every complex `λ`:

* `IsCliffordMonogenicHomogeneous.cliffordMulRightX_sphericalTStar` — `T*_{λ,p}x =
  ((λ + m)/2 + p)/π V*_{λ+1,p}`; `cliffordMulLeftX_sphericalUStar`, `cliffordMulRightX_sphericalVStar`
  — **`xU*_{λ,p} = V*_{λ,p}x = −T*_{λ+1,p}`**;
* `cliffordDiracLeft_sphericalTStar`, `cliffordDiracRight_sphericalTStar` — **`∂T*_{λ,p} =
  λU*_{λ−1,p}`, `T*_{λ,p}∂ = λV*_{λ−1,p}`**; `cliffordDiracLeft_sphericalUStar`,
  `cliffordDiracRight_sphericalVStar` — **`∂U*_{λ,p} = V*_{λ,p}∂ = −2πT*_{λ−1,p}`**, all through the
  Fourier transform;
* `fourier_sphericalTStarDual` — [BDKD06, Theorem 2] read through `ℓ`;
* `pochC_mul_sphericalTStarCoord`, `pochC_mul_sphericalUStarCoord` — `((λ + m)/2)_p T*_{λ,p} =
  π^p T*_λP_p`, `((λ + m + 1)/2)_p U*_{λ,p} = π^p U*_λP_p`, with [BDeS04b]'s `T*_λ = tStar`,
  `U*_λ = ∑ⱼ eⱼ uStar`; `sphericalTStarCoord_eq_tStar`, `sphericalUStarCoord_eq_uStar` — the same
  divided by the Pochhammer symbol, `π^pΓ(z)/Γ(z + p)`;
* `sphericalVStarCoord_one_eq_U` — `V*_λ = U*_λ` for `P_0 = 1`; `rpow_smul_ι_mul_ι` —
  `W_λ = r^{λ−2}x² = −r^λ`, so `W*_λ = −T*_λ`;

and for a vector-valued `P_p` (`IsVectorMonogenicHomogeneous`):

* `cliffordMulRightX_sphericalWStar` — **`W*_{λ,p}x = −(λ + m + 2p)/(2π) U*_{λ+1,p}`**;
  `cliffordMulLeftX_sphericalVStar` — **`xV*_{λ,p} = W*_{λ+1,p}`**;
* `cliffordDiracRight_sphericalWStar` — **`W*_{λ,p}∂ = −(λ + m + 2p)U*_{λ−1,p} − (m − 2)V*_{λ−1,p}`**;
  `cliffordDiracLeft_sphericalVStar_mul`, `cliffordDiracLeft_sphericalVStar` — **`(λ + m + 2p − 1)
  ∂V*_{λ,p} = 2π((m − 2)T*_{λ−1,p} + (λ − 1)W*_{λ−1,p})`**;
* `pochC_mul_sphericalWStarCoord'`, `sphericalWStarCoord_eq_tStar` — `((λ + m)/2 − 1)_{p+1}
  W*_{λ,p} = π^{p+1} xP_px T*_{λ−2}`, so `W*_{λ,p} = −π^{p+1}Γ((λ+m)/2 − 1)/Γ((λ+m)/2 + p)
  xP_pxW*_{λ−2}`;
* `tendsto_cliffordMulLeftX_sphericalT`, `tendsto_cliffordMulRightX_sphericalT`,
  `tendsto_cliffordMulRightX_sphericalW` — `lim_{λ→−m−2p} xT_{λ,p} = U_{−m−2p+1,p}`,
  `T_{λ,p}x → V_{−m−2p+1,p}`, `W_{λ,p}x → −U_{−m−2p+1,p}`;
  `tendsto_sphericalW_add_sphericalT_cliffordDiracLeft` —
  `∂V_{−m−2p+1,p} = lim ((λ − 1)W_{λ−1,p} + (m − 2)T_{λ−1,p})`;
* `tendsto_finitePartCont_sub_finitePartPow`, `tendsto_weightedFinitePartCont_sub` — **the
  constant Laurent coefficient of `Fp x₊^μ` at `μ = −n − 1` is the monomial pseudofunction
  `Fp x₊^{−n−1}`** (the first in `ClassicalAnalysis/DistributionTheory/FinitePartRemovable.lean`), so the
  distributions of [BDS03] at their poles are the constant coefficients;
  `dual_sphericalMonogenicT` — `ℓ(T_{λ,p})` as a weighted finite part; `radialResidueCoeff_eq` —
  `a_m/((2j)! C(j)) = 2π^{m/2}/(2^{2j} j! Γ(m/2 + j))`;
* `tendsto_sphericalW_add_sphericalT` — `lim_{λ→−m−2p+1} ((λ − 1)W_{λ−1,p} + (m − 2)T_{λ−1,p}) =
  (m − 2)T_{−m−2p,p} − (m + 2p)W_{−m−2p,p} + Res_{λ=−m−2p}W_{λ,p}`, and
  `cliffordDiracRight_sphericalUStar_neg`, `cliffordDiracLeft_sphericalVStar_neg` — **`U*_{−m−2p+1,p}∂ =
  ∂V*_{−m−2p+1,p} = π((m − 2)T_{−m−2p,p} − (m + 2p)W_{−m−2p,p}) + 2πW*_{−m−2p,p}`**, which fills the
  hiatus of [BDKD06b, Remark 4.2].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory Module
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace LineDeriv Laplacian

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "𝐠" => euclideanCliffordGenerator
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

theorem cliffordMulRightX_smul_sub_smul (a b : ℂ)
    (A B : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    cliffordMulRightX (fun ℓ' => a • A ℓ' - b • B ℓ') ℓ =
      a • cliffordMulRightX A ℓ - b • cliffordMulRightX B ℓ := by
  simp only [cliffordMulRightX, map_sub, map_smul, Finset.sum_sub_distrib, Finset.smul_sum]

/-! ## Multiplication by `x` and the Dirac operator for a Clifford-valued `P_p` -/

namespace IsCliffordMonogenicHomogeneous

variable {ι : Type*} [Fintype ι] {p : ℕ} {P : ι → EuclideanPoint m → ℝ}
  {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
  (hb : LinearIndependent ℝ b)
include hP hb

/-- **`T*_{λ,p}x = ((λ + m)/2 + p)/π V*_{λ+1,p}`** for every complex `λ`, read through every `ℓ`:
the right-hand twin of `cliffordMulLeftX_sphericalTStar`. -/
theorem cliffordMulRightX_sphericalTStar (hm : 0 < m) (s : ℂ) :
    cliffordMulRightX (fun ℓ => sphericalTStarDual m p P b ℓ s) = fun ℓ =>
      (((s + m) / 2 + p) / Real.pi) • sphericalVStarCoord m p P b ℓ (s + 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hπ : (Real.pi : ℂ) * (Real.pi : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast Real.pi_ne_zero)
  funext ℓ
  ext φ
  simp only [cliffordMulRightX, sum_apply, innerCoordMul_apply, smul_apply, smul_eq_mul]
  refine eq_of_mul_eq_of_ne_zero_Ioo (c := fun s => pochC ((s + m) / 2) (p + 1))
    (f := fun s => ∑ j, sphericalTStarDual m p P b (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) s
      (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) φ))
    (g := fun s => ((s + m) / 2 + p) / Real.pi * sphericalVStarCoord m p P b ℓ (s + 1) φ)
    (Differentiable.fun_sum fun j _ =>
      (hP.isSolidHarmonic_weightT hb _).differentiable_solidHarmonicTStar _)
    (Differentiable.mul (by fun_prop) (((hP.isSolidHarmonic_weightV hb ℓ).differentiable_solidHarmonicTStar
      φ).comp ((differentiable_id.add_const 1).sub_const 1)))
    (fun x h1 _ => pochC_ne_zero_of_re_pos (by
      rw [show ((x : ℂ) + m) / 2 = (((x + m) / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith) _) (fun s => ?_) s
  have hpoch : pochC ((s + m) / 2) (p + 1) = pochC ((s + m) / 2) p * ((s + m) / 2 + p) :=
    pochC_succ _ _
  have hT : ∀ j, pochC ((s + m) / 2) p *
      sphericalTStarDual m p P b (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) s
        (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) φ) =
      (Real.pi : ℂ) ^ p * tStar (EuclideanSpace ℝ (Fin m)) s
        (schwartzMul (weightT P b (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) ∘ euclideanSpaceEquiv m)
          (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ))
            φ)) := fun j => by
    have h := (hP.isSolidHarmonic_weightT hb (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j))).pochC_mul_solidHarmonicTStar
      s (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) φ)
    simpa only [finrank_euclideanSpace_fin] using h
  have hU := (hP.isSolidHarmonic_weightV hb ℓ).pochC_mul_solidHarmonicTStar s φ
  simp only [finrank_euclideanSpace_fin] at hU
  have hsum : ∑ j, schwartzMul (weightT P b (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) ∘ euclideanSpaceEquiv m)
      (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) φ) =
      schwartzMul (weightV P b ℓ ∘ euclideanSpaceEquiv m) φ := by
    ext x
    rw [sum_apply, schwartzMul_apply (hP.isSolidHarmonic_weightV hb ℓ).hasTemperateGrowth_ofReal]
    simp_rw [schwartzMul_apply (hP.isSolidHarmonic_weightT hb _).hasTemperateGrowth_ofReal,
      smulLeftCLM_inner_apply, inner_single_one_right]
    set y := euclideanSpaceEquiv m x
    have h := sum_coord_mul_dual_mulRight ℓ (∑ k, P k y • b k) y
    have h' : ∑ j, ((y j : ℝ) : ℂ) * (((ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j))
        (∑ k, P k y • b k) : ℝ) : ℂ) = ((ℓ ((∑ k, P k y • b k) * ιₘ y) : ℝ) : ℂ) := by
      rw [← h]; push_cast; rfl
    simp only [Function.comp_apply, weightT, weightV_eq_dual]
    rw [show ∑ j, (((ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) (∑ k, P k y • b k) : ℝ) : ℂ) *
        ((x j : ℂ) * φ x) = (∑ j, ((y j : ℝ) : ℂ) * (((ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j))
          (∑ k, P k y • b k) : ℝ) : ℂ)) * φ x by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simp only [y, euclideanSpaceEquiv_apply_coord]; ring,
      h']
  have hlhs : pochC ((s + m) / 2) (p + 1) *
      ∑ j, sphericalTStarDual m p P b (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) s
        (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) φ) =
      ((s + m) / 2 + p) * (Real.pi : ℂ) ^ p *
        tStar (EuclideanSpace ℝ (Fin m)) s (schwartzMul (weightV P b ℓ ∘ euclideanSpaceEquiv m) φ) := by
    rw [← hsum, map_sum, Finset.mul_sum, Finset.mul_sum, hpoch]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination ((s + m) / 2 + p) * hT j
  rw [hlhs, show sphericalVStarCoord m p P b ℓ (s + 1) φ = solidHarmonicTStar (EuclideanSpace ℝ (Fin m))
    (weightV P b ℓ ∘ euclideanSpaceEquiv m) (p + 1) s φ by
      simp only [sphericalVStarCoord, show s + 1 - 1 = s by ring]]
  linear_combination (-((s + m) / 2 + p) / (Real.pi : ℂ)) * hU +
    (-((s + m) / 2 + p) * (Real.pi : ℂ) ^ p * tStar (EuclideanSpace ℝ (Fin m)) s
      (schwartzMul (weightV P b ℓ ∘ euclideanSpaceEquiv m) φ)) * hπ

/-- **`xU*_{λ,p} = −T*_{λ+1,p}`** for every complex `λ`, read through every `ℓ`: `x · xP_p = −r²P_p`. -/
theorem cliffordMulLeftX_sphericalUStar (hm : 0 < m) (s : ℂ) :
    cliffordMulLeftX (fun ℓ => sphericalUStarCoord m p P b ℓ s) = fun ℓ =>
      -sphericalTStarDual m p P b ℓ (s + 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  funext ℓ
  ext φ
  simp only [cliffordMulLeftX, sum_apply, innerCoordMul_apply, neg_apply]
  refine eq_of_mul_eq_of_ne_zero_Ioo (c := fun s => pochC ((s - 1 + m) / 2) (p + 1))
    (f := fun s => ∑ j, sphericalUStarCoord m p P b (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)) s
      (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) φ))
    (g := fun s => -sphericalTStarDual m p P b ℓ (s + 1) φ)
    (Differentiable.fun_sum fun j _ =>
      ((hP.isSolidHarmonic_weightU hb _).differentiable_solidHarmonicTStar _).comp
        (differentiable_id.sub_const 1))
    (((hP.isSolidHarmonic_weightT hb ℓ).differentiable_solidHarmonicTStar φ).comp
        (differentiable_id.add_const 1)).neg
    (fun x h1 _ => pochC_ne_zero_of_re_pos (by
      rw [show ((x : ℂ) - 1 + m) / 2 = (((x - 1 + m) / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith) _) (fun s => ?_) s
  have hU : ∀ j, pochC ((s - 1 + m) / 2) (p + 1) *
      sphericalUStarCoord m p P b (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)) s
        (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) φ) =
      (Real.pi : ℂ) ^ (p + 1) * tStar (EuclideanSpace ℝ (Fin m)) (s - 1)
        (schwartzMul (weightU P b (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)) ∘ euclideanSpaceEquiv m)
          (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ))
            φ)) := fun j => by
    have h := (hP.isSolidHarmonic_weightU hb (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j))).pochC_mul_solidHarmonicTStar
      (s - 1) (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ))
        φ)
    simpa only [finrank_euclideanSpace_fin] using h
  have hT := (hP.isSolidHarmonic_weightT hb ℓ).pochC_mul_solidHarmonicTStar (s + 1) φ
  simp only [finrank_euclideanSpace_fin] at hT
  have hgT := (hP.isSolidHarmonic_weightT hb ℓ).hasTemperateGrowth_ofReal
  have hgN := hasTemperateGrowth_ofReal_comp (q := 2) (m := m) contDiff_euclideanNormSq
    fun t x => euclideanNormSq_smul t x
  have hsum : ∑ j, schwartzMul (weightU P b (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)) ∘ euclideanSpaceEquiv m)
      (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) φ) =
      (-1 : ℂ) • schwartzMul (euclideanNormSq ∘ euclideanSpaceEquiv m)
        (schwartzMul (weightT P b ℓ ∘ euclideanSpaceEquiv m) φ) := by
    ext x
    rw [sum_apply, smul_apply, smul_eq_mul, schwartzMul_apply hgN, schwartzMul_apply hgT]
    simp_rw [schwartzMul_apply (hP.isSolidHarmonic_weightU hb _).hasTemperateGrowth_ofReal,
      smulLeftCLM_inner_apply, inner_single_one_right]
    set y := euclideanSpaceEquiv m x
    have h : ∑ j, y j * (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)) (ιₘ y * ∑ k, P k y • b k) =
        -euclideanNormSq y * ℓ (∑ k, P k y • b k) := by
      rw [sum_coord_mul_dual_mulLeft, ← mul_assoc, ι_mul_ι_self_eq_neg_sq_euclideanNorm,
        sq_euclideanNorm, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
    have h' : ∑ j, ((y j : ℝ) : ℂ) * (((ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j))
        (ιₘ y * ∑ k, P k y • b k) : ℝ) : ℂ) =
        ((-euclideanNormSq y * ℓ (∑ k, P k y • b k) : ℝ) : ℂ) := by
      rw [← h]; push_cast; rfl
    simp only [Function.comp_apply, weightT, weightU_eq_dual]
    rw [show ∑ j, (((ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)) (ιₘ y * ∑ k, P k y • b k) : ℝ) : ℂ) *
        ((x j : ℂ) * φ x) = (∑ j, ((y j : ℝ) : ℂ) * (((ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j))
          (ιₘ y * ∑ k, P k y • b k) : ℝ) : ℂ)) * φ x by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simp only [y, euclideanSpaceEquiv_apply_coord]; ring,
      h']
    push_cast
    ring
  have hpoch : pochC ((s - 1 + m) / 2) (p + 1) = ((s - 1 + m) / 2) * pochC ((s + 1 + m) / 2) p := by
    rw [pochC_succ', show (s - 1 + m) / 2 + 1 = (s + 1 + m) / 2 by ring]
  rw [Finset.mul_sum]
  simp_rw [hU]
  rw [← Finset.mul_sum, ← map_sum, hsum, map_smul, smul_eq_mul, tStar_schwartzMul_normSq hm,
    show s - 1 + 2 = s + 1 by ring, hpoch]
  rw [show sphericalTStarDual m p P b ℓ (s + 1) φ = solidHarmonicTStar (EuclideanSpace ℝ (Fin m))
    (weightT P b ℓ ∘ euclideanSpaceEquiv m) p (s + 1) φ from rfl]
  set X := tStar (EuclideanSpace ℝ (Fin m)) (s + 1) (schwartzMul (weightT P b ℓ ∘ euclideanSpaceEquiv m) φ)
  set Y := solidHarmonicTStar (EuclideanSpace ℝ (Fin m)) (weightT P b ℓ ∘ euclideanSpaceEquiv m) p (s + 1) φ
  rw [show (Real.pi : ℂ) ^ (p + 1) * (-1 * ((s - 1 + m) / (2 * Real.pi) * X)) =
    -((s - 1 + m) / 2) * ((Real.pi : ℂ) ^ p * X) by field_simp; ring, ← hT]
  ring

/-- **`V*_{λ,p}x = −T*_{λ+1,p}`** for every complex `λ`, read through every `ℓ`: `P_px · x = −r²P_p`. -/
theorem cliffordMulRightX_sphericalVStar (hm : 0 < m) (s : ℂ) :
    cliffordMulRightX (fun ℓ => sphericalVStarCoord m p P b ℓ s) = fun ℓ =>
      -sphericalTStarDual m p P b ℓ (s + 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  funext ℓ
  ext φ
  simp only [cliffordMulRightX, sum_apply, innerCoordMul_apply, neg_apply]
  refine eq_of_mul_eq_of_ne_zero_Ioo (c := fun s => pochC ((s - 1 + m) / 2) (p + 1))
    (f := fun s => ∑ j, sphericalVStarCoord m p P b (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) s
      (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) φ))
    (g := fun s => -sphericalTStarDual m p P b ℓ (s + 1) φ)
    (Differentiable.fun_sum fun j _ =>
      ((hP.isSolidHarmonic_weightV hb _).differentiable_solidHarmonicTStar _).comp
        (differentiable_id.sub_const 1))
    (((hP.isSolidHarmonic_weightT hb ℓ).differentiable_solidHarmonicTStar φ).comp
        (differentiable_id.add_const 1)).neg
    (fun x h1 _ => pochC_ne_zero_of_re_pos (by
      rw [show ((x : ℂ) - 1 + m) / 2 = (((x - 1 + m) / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith) _) (fun s => ?_) s
  have hV : ∀ j, pochC ((s - 1 + m) / 2) (p + 1) *
      sphericalVStarCoord m p P b (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) s
        (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) φ) =
      (Real.pi : ℂ) ^ (p + 1) * tStar (EuclideanSpace ℝ (Fin m)) (s - 1)
        (schwartzMul (weightV P b (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) ∘ euclideanSpaceEquiv m)
          (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ))
            φ)) := fun j => by
    have h := (hP.isSolidHarmonic_weightV hb (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j))).pochC_mul_solidHarmonicTStar
      (s - 1) (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ))
        φ)
    simpa only [finrank_euclideanSpace_fin] using h
  have hT := (hP.isSolidHarmonic_weightT hb ℓ).pochC_mul_solidHarmonicTStar (s + 1) φ
  simp only [finrank_euclideanSpace_fin] at hT
  have hgT := (hP.isSolidHarmonic_weightT hb ℓ).hasTemperateGrowth_ofReal
  have hgN := hasTemperateGrowth_ofReal_comp (q := 2) (m := m) contDiff_euclideanNormSq
    fun t x => euclideanNormSq_smul t x
  have hsum : ∑ j, schwartzMul (weightV P b (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) ∘ euclideanSpaceEquiv m)
      (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) φ) =
      (-1 : ℂ) • schwartzMul (euclideanNormSq ∘ euclideanSpaceEquiv m)
        (schwartzMul (weightT P b ℓ ∘ euclideanSpaceEquiv m) φ) := by
    ext x
    rw [sum_apply, smul_apply, smul_eq_mul, schwartzMul_apply hgN, schwartzMul_apply hgT]
    simp_rw [schwartzMul_apply (hP.isSolidHarmonic_weightV hb _).hasTemperateGrowth_ofReal,
      smulLeftCLM_inner_apply, inner_single_one_right]
    set y := euclideanSpaceEquiv m x
    have h : ∑ j, y j * (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) ((∑ k, P k y • b k) * ιₘ y) =
        -euclideanNormSq y * ℓ (∑ k, P k y • b k) := by
      rw [sum_coord_mul_dual_mulRight, mul_assoc, ι_mul_ι_self_eq_neg_sq_euclideanNorm,
        sq_euclideanNorm, mul_smul_comm, mul_one, map_smul, smul_eq_mul]
    have h' : ∑ j, ((y j : ℝ) : ℂ) * (((ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j))
        ((∑ k, P k y • b k) * ιₘ y) : ℝ) : ℂ) =
        ((-euclideanNormSq y * ℓ (∑ k, P k y • b k) : ℝ) : ℂ) := by
      rw [← h]; push_cast; rfl
    simp only [Function.comp_apply, weightT, weightV_eq_dual]
    rw [show ∑ j, (((ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) ((∑ k, P k y • b k) * ιₘ y) : ℝ) : ℂ) *
        ((x j : ℂ) * φ x) = (∑ j, ((y j : ℝ) : ℂ) * (((ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j))
          ((∑ k, P k y • b k) * ιₘ y) : ℝ) : ℂ)) * φ x by
      rw [Finset.sum_mul _ _ (φ x)]
      refine Finset.sum_congr rfl ?_
      intro j _
      simp only [y, euclideanSpaceEquiv_apply_coord]; ring,
      h']
    push_cast
    ring
  have hpoch : pochC ((s - 1 + m) / 2) (p + 1) = ((s - 1 + m) / 2) * pochC ((s + 1 + m) / 2) p := by
    rw [pochC_succ', show (s - 1 + m) / 2 + 1 = (s + 1 + m) / 2 by ring]
  rw [Finset.mul_sum]
  simp_rw [hV]
  rw [← Finset.mul_sum, ← map_sum, hsum, map_smul, smul_eq_mul, tStar_schwartzMul_normSq hm,
    show s - 1 + 2 = s + 1 by ring, hpoch]
  rw [show sphericalTStarDual m p P b ℓ (s + 1) φ = solidHarmonicTStar (EuclideanSpace ℝ (Fin m))
    (weightT P b ℓ ∘ euclideanSpaceEquiv m) p (s + 1) φ from rfl]
  set X := tStar (EuclideanSpace ℝ (Fin m)) (s + 1) (schwartzMul (weightT P b ℓ ∘ euclideanSpaceEquiv m) φ)
  set Y := solidHarmonicTStar (EuclideanSpace ℝ (Fin m)) (weightT P b ℓ ∘ euclideanSpaceEquiv m) p (s + 1) φ
  rw [show (Real.pi : ℂ) ^ (p + 1) * (-1 * ((s - 1 + m) / (2 * Real.pi) * X)) =
    -((s - 1 + m) / 2) * ((Real.pi : ℂ) ^ p * X) by field_simp; ring, ← hT]
  ring

/-- **[BDKD06, Theorem 2]** for a Clifford-valued `P_p`, read through `ℓ`:
`F[T*_{λ,p}] = i^{−p}T*_{−λ−m−2p,p}`. -/
theorem fourier_sphericalTStarDual (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (s : ℂ) : 𝓕 (sphericalTStarDual m p P b ℓ s) =
      ((-Complex.I) ^ p) • sphericalTStarDual m p P b ℓ (-s - m - 2 * p) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have h := (hP.isSolidHarmonic_weightT hb ℓ).fourier_solidHarmonicTStar s
  simpa using h

/-- **`∂T*_{λ,p} = λU*_{λ−1,p}`** for every complex `λ`, read through every `ℓ`, through the Fourier
transform ([BDS04, §9]'s `∂T_{λ,p} = λU_{λ−1,p}`, normalized). -/
theorem cliffordDiracLeft_sphericalTStar (hm : 0 < m) (s : ℂ) :
    cliffordDiracLeft (fun ℓ => sphericalTStarDual m p P b ℓ s) = fun ℓ =>
      s • sphericalUStarCoord m p P b ℓ (s - 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  funext ℓ
  apply tempered_eq_of_fourier_eq
  rw [fourier_cliffordDiracLeft, FourierTransform.fourier_smul, hP.fourier_sphericalUStarCoord hb hm]
  simp_rw [hP.fourier_sphericalTStarDual hb hm]
  rw [← smul_cliffordMulLeftX, congrFun (hP.cliffordMulLeftX_sphericalTStar hb hm _) ℓ,
    show -(s - 1) - (m : ℂ) - 2 * p = -s - m - 2 * p + 1 by ring, pow_succ]
  ext φ
  simp only [smul_apply, smul_eq_mul]
  field_simp
  ring

/-- **`T*_{λ,p}∂ = λV*_{λ−1,p}`** for every complex `λ`, read through every `ℓ`. -/
theorem cliffordDiracRight_sphericalTStar (hm : 0 < m) (s : ℂ) :
    cliffordDiracRight (fun ℓ => sphericalTStarDual m p P b ℓ s) = fun ℓ =>
      s • sphericalVStarCoord m p P b ℓ (s - 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  funext ℓ
  apply tempered_eq_of_fourier_eq
  rw [fourier_cliffordDiracRight, FourierTransform.fourier_smul,
    hP.fourier_sphericalVStarCoord hb hm]
  simp_rw [hP.fourier_sphericalTStarDual hb hm]
  rw [← smul_cliffordMulRightX, congrFun (hP.cliffordMulRightX_sphericalTStar hb hm _) ℓ,
    show -(s - 1) - (m : ℂ) - 2 * p = -s - m - 2 * p + 1 by ring, pow_succ]
  ext φ
  simp only [smul_apply, smul_eq_mul]
  field_simp
  ring

/-- **`∂U*_{λ,p} = −2πT*_{λ−1,p}`** for every complex `λ`, read through every `ℓ`, through the
Fourier transform. -/
theorem cliffordDiracLeft_sphericalUStar (hm : 0 < m) (s : ℂ) :
    cliffordDiracLeft (fun ℓ => sphericalUStarCoord m p P b ℓ s) = fun ℓ =>
      (-(2 * Real.pi : ℂ)) • sphericalTStarDual m p P b ℓ (s - 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  funext ℓ
  apply tempered_eq_of_fourier_eq
  rw [fourier_cliffordDiracLeft, FourierTransform.fourier_smul, hP.fourier_sphericalTStarDual hb hm]
  simp_rw [hP.fourier_sphericalUStarCoord hb hm]
  rw [← smul_cliffordMulLeftX, congrFun (hP.cliffordMulLeftX_sphericalUStar hb hm _) ℓ,
    show -(s - 1) - (m : ℂ) - 2 * p = -s - m - 2 * p + 1 by ring, pow_succ]
  ext φ
  simp only [smul_apply, neg_apply, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **`V*_{λ,p}∂ = −2πT*_{λ−1,p}`** for every complex `λ`, read through every `ℓ`. -/
theorem cliffordDiracRight_sphericalVStar (hm : 0 < m) (s : ℂ) :
    cliffordDiracRight (fun ℓ => sphericalVStarCoord m p P b ℓ s) = fun ℓ =>
      (-(2 * Real.pi : ℂ)) • sphericalTStarDual m p P b ℓ (s - 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  funext ℓ
  apply tempered_eq_of_fourier_eq
  rw [fourier_cliffordDiracRight, FourierTransform.fourier_smul,
    hP.fourier_sphericalTStarDual hb hm]
  simp_rw [hP.fourier_sphericalVStarCoord hb hm]
  rw [← smul_cliffordMulRightX, congrFun (hP.cliffordMulRightX_sphericalVStar hb hm _) ℓ,
    show -(s - 1) - (m : ℂ) - 2 * p = -s - m - 2 * p + 1 by ring, pow_succ]
  ext φ
  simp only [smul_apply, neg_apply, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ## The relation with `T*_λ` and `U*_λ` -/

/-- **`((λ + m)/2)_p T*_{λ,p} = π^p T*_λP_p`** for every complex `λ`, in each coordinate `bₖ`, with
[BDeS04b]'s `T*_λ = tStar`. -/
theorem pochC_mul_sphericalTStarCoord (hm : 0 < m) (k : ι) (s : ℂ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    pochC ((s + m) / 2) p * sphericalTStarCoord m p P k s φ =
      (Real.pi : ℂ) ^ p * tStar (EuclideanSpace ℝ (Fin m)) s
        (schwartzMul (P k ∘ euclideanSpaceEquiv m) φ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have h := (hP.isSolidHarmonic_coord hb k).pochC_mul_solidHarmonicTStar s φ
  simpa only [finrank_euclideanSpace_fin] using h

/-- **`T*_{λ,p} = π^p Γ((λ + m)/2)/Γ((λ + m)/2 + p) T*_λP_p`** for `λ ≠ −m − 2l`, `l < p`, the
quotient read as `1/((λ + m)/2)_p`, in each coordinate `bₖ`. -/
theorem sphericalTStarCoord_eq_tStar (hm : 0 < m) (k : ι) {s : ℂ}
    (hs : ∀ l : ℕ, l < p → s ≠ -m - 2 * l) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    sphericalTStarCoord m p P k s φ = (Real.pi : ℂ) ^ p / pochC ((s + m) / 2) p *
      tStar (EuclideanSpace ℝ (Fin m)) s (schwartzMul (P k ∘ euclideanSpaceEquiv m) φ) := by
  have hne : pochC ((s + m) / 2) p ≠ 0 :=
    pochC_ne_zero_of_ne fun l hl h => hs l hl (by linear_combination 2 * h)
  rw [div_mul_eq_mul_div, eq_div_iff hne, ← hP.pochC_mul_sphericalTStarCoord hb hm k s φ]
  ring

/-- **`((λ + m + 1)/2)_p U*_{λ,p} = π^p U*_λP_p`** for every complex `λ`, read through every `ℓ`, with
[BDeS04b]'s `U*_λ = ∑ᵢ eᵢ uStar_{eᵢ}`: `ℓ(U*_λP_p) = ∑ᵢₖ ℓ(eᵢbₖ)⟨U*_λ, Pₖφ⟩_{eᵢ}`. -/
theorem pochC_mul_sphericalUStarCoord (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (s : ℂ) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    pochC ((s + m + 1) / 2) p * sphericalUStarCoord m p P b ℓ s φ =
      (Real.pi : ℂ) ^ p * ∑ i, ∑ k, (ℓ (𝐠 i * b k) : ℂ) *
        uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single i 1) s
          (schwartzMul (P k ∘ euclideanSpaceEquiv m) φ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine eq_of_mul_eq_of_ne_zero_Ioo (c := fun s => (s - 1 + m) / 2)
    (f := fun s => pochC ((s + m + 1) / 2) p * sphericalUStarCoord m p P b ℓ s φ)
    (g := fun s => (Real.pi : ℂ) ^ p * ∑ i, ∑ k, (ℓ (𝐠 i * b k) : ℂ) *
      uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single i 1) s
        (schwartzMul (P k ∘ euclideanSpaceEquiv m) φ))
    ((differentiable_pochC_comp (by fun_prop) p).mul
      (((hP.isSolidHarmonic_weightU hb ℓ).differentiable_solidHarmonicTStar φ).comp
        (differentiable_id.sub_const 1)))
    ((Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun k _ =>
      (differentiable_uStar _ _).const_mul _).const_mul _)
    (fun x h1 _ => by
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      have : ((x : ℂ) - 1 + m) / 2 = (((x - 1 + m) / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this]
      exact_mod_cast (show (x - 1 + m) / 2 ≠ 0 by
        have : 0 < (x - 1 + m) / 2 := by linarith
        exact this.ne')) (fun s => ?_) s
  have hU := (hP.isSolidHarmonic_weightU hb ℓ).pochC_mul_solidHarmonicTStar (s - 1) φ
  simp only [finrank_euclideanSpace_fin] at hU
  have hpoch : (s - 1 + m) / 2 * pochC ((s + m + 1) / 2) p = pochC ((s - 1 + m) / 2) (p + 1) := by
    rw [pochC_succ', show (s - 1 + m) / 2 + 1 = (s + m + 1) / 2 by ring]
  have hx : ∀ (i : Fin m) (ψ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)),
      (s - 1 + m) / 2 * uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single i 1) s ψ =
        Real.pi * tStar (EuclideanSpace ℝ (Fin m)) (s - 1)
          (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ : ℝ) : ℂ))
            ψ) := fun i ψ => by
    have h := congrArg (fun T : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ) => T ψ)
      (innerCoordMul_tStar (V := EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single i 1) (s - 1))
    simp only [innerCoordMul_apply, smul_apply, smul_eq_mul, finrank_euclideanSpace_fin,
      show s - 1 + 1 = s by ring] at h
    rw [h]
    field_simp
  have hgU := (hP.isSolidHarmonic_weightU hb ℓ).hasTemperateGrowth_ofReal
  have hsum : schwartzMul (weightU P b ℓ ∘ euclideanSpaceEquiv m) φ =
      ∑ i, ∑ k, (ℓ (𝐠 i * b k) : ℂ) •
        SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ : ℝ) : ℂ))
          (schwartzMul (P k ∘ euclideanSpaceEquiv m) φ) := by
    ext x
    rw [schwartzMul_apply hgU]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    simp_rw [smulLeftCLM_inner_apply, inner_single_one_right,
      schwartzMul_apply ((hP.isSolidHarmonic_coord hb _).hasTemperateGrowth_ofReal)]
    simp only [Function.comp_apply, weightU, map_sum, map_smul, smul_eq_mul,
      euclideanSpaceEquiv_apply_coord]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp only
  rw [← mul_assoc, hpoch, hU, hsum, map_sum]
  simp_rw [map_sum, map_smul, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (s - 1 + m) / 2 * ((Real.pi : ℂ) ^ p * ((ℓ (𝐠 i * b k) : ℂ) *
    uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single i 1) s
      (schwartzMul (P k ∘ euclideanSpaceEquiv m) φ))) = (Real.pi : ℂ) ^ p * (ℓ (𝐠 i * b k) : ℂ) *
    ((s - 1 + m) / 2 * uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single i 1) s
      (schwartzMul (P k ∘ euclideanSpaceEquiv m) φ)) by ring, hx]
  ring

/-- **`U*_{λ,p} = π^p Γ((λ + m + 1)/2)/Γ((λ + m + 1)/2 + p) U*_λP_p`** for `λ ≠ −m − 2l − 1`, `l < p`,
the quotient read as `1/((λ + m + 1)/2)_p`, read through every `ℓ`. -/
theorem sphericalUStarCoord_eq_uStar (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    {s : ℂ} (hs : ∀ l : ℕ, l < p → s ≠ -m - 2 * l - 1) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    sphericalUStarCoord m p P b ℓ s φ = (Real.pi : ℂ) ^ p / pochC ((s + m + 1) / 2) p *
      ∑ i, ∑ k, (ℓ (𝐠 i * b k) : ℂ) *
        uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single i 1) s
          (schwartzMul (P k ∘ euclideanSpaceEquiv m) φ) := by
  have hne : pochC ((s + m + 1) / 2) p ≠ 0 :=
    pochC_ne_zero_of_ne fun l hl h => hs l hl (by linear_combination 2 * h)
  rw [div_mul_eq_mul_div, eq_div_iff hne, ← hP.pochC_mul_sphericalUStarCoord hb hm ℓ s φ]
  ring

end IsCliffordMonogenicHomogeneous

/-- **[BDKD06, §5], `p = 0`, normalized**: for `P_0 = 1`, `V*_λ = U*_λ`. -/
theorem sphericalVStarCoord_one_eq_U (P : Unit → EuclideanPoint m → ℝ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℂ) :
    sphericalVStarCoord m 0 P (fun _ => 1) ℓ s = sphericalUStarCoord m 0 P (fun _ => 1) ℓ s := by
  have h : weightV P (fun _ => 1) ℓ = weightU P (fun _ => 1) ℓ := by
    funext y
    simp only [weightV, weightU, one_mul, mul_one]
  simp only [sphericalVStarCoord, sphericalUStarCoord, h]

/-- **`W_λ = r^{λ−2}x² = −r^λ = −T_λ`** away from the origin, so that `W*_λ = −T*_λ`: `x² = −r²`. -/
theorem rpow_smul_ι_mul_ι {x : EuclideanPoint m} (hx : x ≠ 0) (s : ℝ) :
    euclideanNorm x ^ (s - 2) • (ιₘ x * ιₘ x) = -(euclideanNorm x ^ s • (1 : EuclideanCliffordAlgebra m)) := by
  have hpos : 0 < euclideanNorm x :=
    Real.sqrt_pos.2 (lt_of_le_of_ne (euclideanNormSq_nonneg x) (euclideanNormSq_ne_zero hx).symm)
  rw [ι_mul_ι_self_eq_neg_sq_euclideanNorm, smul_smul, ← neg_smul]
  congr 1
  rw [mul_neg, ← Real.rpow_natCast, ← Real.rpow_add hpos]
  norm_num

/-! ## Multiplication by `x` and the Dirac operator for a vector-valued `P_p` -/

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
include hP

/-- **`W*_{λ,p}x = −(λ + m + 2p)/(2π) U*_{λ+1,p}`** for every complex `λ`, read through every
`ℓ`: `xP_px · x = −r²xP_p`. -/
theorem cliffordMulRightX_sphericalWStar (hm : 0 < m) (s : ℂ) :
    cliffordMulRightX (fun ℓ => sphericalWStarCoord m p P ℓ s) = fun ℓ =>
      (-(s + m + 2 * p) / (2 * Real.pi)) • sphericalUStarCoord m p P 𝐠 ℓ (s + 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hπ0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  funext ℓ
  ext φ
  simp only [cliffordMulRightX, sum_apply, innerCoordMul_apply, smul_apply, smul_eq_mul]
  refine eq_of_mul_eq_of_ne_zero_Ioo (c := fun s => pochC ((s + m) / 2 - 1) (p + 2))
    (f := fun s => ∑ j, sphericalWStarCoord m p P (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) s
      (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) φ))
    (g := fun s => -(s + m + 2 * p) / (2 * Real.pi) * sphericalUStarCoord m p P 𝐠 ℓ (s + 1) φ)
    (Differentiable.fun_sum fun j _ => hP.differentiable_sphericalWStarCoord hm _ _)
    (Differentiable.mul (by fun_prop) (((hP.isSolidHarmonic_weightU' ℓ).differentiable_solidHarmonicTStar
      φ).comp ((differentiable_id.add_const 1).sub_const 1)))
    (fun x h1 _ => pochC_ne_zero_of_re_pos (by simpa using re_div_two_sub_one_add_pos h1 0 le_rfl m) _)
    (fun s => ?_) s
  rw [Finset.mul_sum]
  simp_rw [hP.pochC_mul_sphericalWStarCoord hm]
  rw [← Finset.mul_sum, ← map_sum]
  have hV := (hP.isSolidHarmonic_weightU' ℓ).pochC_mul_solidHarmonicTStar s φ
  simp only [finrank_euclideanSpace_fin] at hV
  have hpoch : pochC ((s + m) / 2 - 1) (p + 2) = ((s + m) / 2 - 1) * pochC ((s + m) / 2) (p + 1) := by
    rw [pochC_succ', show (s + m) / 2 - 1 + 1 = (s + m) / 2 by ring]
  have hgV := (hP.isSolidHarmonic_weightU' ℓ).hasTemperateGrowth_ofReal
  have hgN := hasTemperateGrowth_ofReal_comp (q := 2) (m := m) contDiff_euclideanNormSq
    fun t x => euclideanNormSq_smul t x
  have hsum : ∑ j, schwartzMul (weightW P (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) ∘ euclideanSpaceEquiv m)
      (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) φ) =
      (-1 : ℂ) • schwartzMul (euclideanNormSq ∘ euclideanSpaceEquiv m)
        (schwartzMul (weightU P 𝐠 ℓ ∘ euclideanSpaceEquiv m) φ) := by
    ext x
    rw [sum_apply, smul_apply, smul_eq_mul, schwartzMul_apply hgN, schwartzMul_apply hgV]
    simp_rw [schwartzMul_apply (hasTemperateGrowth_ofReal_comp (hP.contDiff_weightW _)
      (hP.weightW_homogeneous _)), smulLeftCLM_inner_apply, inner_single_one_right]
    set y := euclideanSpaceEquiv m x
    have h : ∑ j, y j * (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) (ιₘ y * (∑ k, P k y • 𝐠 k) * ιₘ y) =
        -euclideanNormSq y * ℓ (ιₘ y * ∑ k, P k y • 𝐠 k) := by
      rw [sum_coord_mul_dual_mulRight, show ιₘ y * (∑ k, P k y • 𝐠 k) * ιₘ y * ιₘ y =
        (ιₘ y * ∑ k, P k y • 𝐠 k) * (ιₘ y * ιₘ y) by noncomm_ring,
        ι_mul_ι_self_eq_neg_sq_euclideanNorm, sq_euclideanNorm, mul_smul_comm, mul_one, map_smul,
        smul_eq_mul]
    have h' : ∑ j, ((y j : ℝ) : ℂ) * (((ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j))
        (ιₘ y * (∑ k, P k y • 𝐠 k) * ιₘ y) : ℝ) : ℂ) =
        ((-euclideanNormSq y * ℓ (ιₘ y * ∑ k, P k y • 𝐠 k) : ℝ) : ℂ) := by
      rw [← h]; push_cast; rfl
    simp only [Function.comp_apply, weightW, weightU_eq_dual]
    rw [show ∑ j, (((ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) (ιₘ y * (∑ k, P k y • 𝐠 k) * ιₘ y) : ℝ) : ℂ) *
        ((x j : ℂ) * φ x) = (∑ j, ((y j : ℝ) : ℂ) * (((ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j))
          (ιₘ y * (∑ k, P k y • 𝐠 k) * ιₘ y) : ℝ) : ℂ)) * φ x by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simp only [y, euclideanSpaceEquiv_apply_coord]; ring,
      h']
    push_cast
    ring
  rw [hsum, map_smul, smul_eq_mul, tStar_schwartzMul_normSq hm, show s - 2 + 2 = s by ring,
    hpoch]
  rw [show sphericalUStarCoord m p P 𝐠 ℓ (s + 1) φ = solidHarmonicTStar (EuclideanSpace ℝ (Fin m))
    (weightU P 𝐠 ℓ ∘ euclideanSpaceEquiv m) (p + 1) s φ by
      simp only [sphericalUStarCoord, show s + 1 - 1 = s by ring]]
  linear_combination ((s + m + 2 * p) / (2 * Real.pi) * ((s + m) / 2 - 1)) * hV

/-- **`xV*_{λ,p} = W*_{λ+1,p}`** for every complex `λ`, read through every `ℓ`: `x · P_px = xP_px`. -/
theorem cliffordMulLeftX_sphericalVStar (hm : 0 < m) (s : ℂ) :
    cliffordMulLeftX (fun ℓ => sphericalVStarCoord m p P 𝐠 ℓ s) = fun ℓ =>
      sphericalWStarCoord m p P ℓ (s + 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  funext ℓ
  ext φ
  simp only [cliffordMulLeftX, sum_apply, innerCoordMul_apply]
  refine eq_of_mul_eq_of_ne_zero_Ioo (c := fun s => pochC ((s + 1 + m) / 2 - 1) (p + 2))
    (f := fun s => ∑ j, sphericalVStarCoord m p P 𝐠 (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)) s
      (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) φ))
    (g := fun s => sphericalWStarCoord m p P ℓ (s + 1) φ)
    (Differentiable.fun_sum fun j _ =>
      ((hP.isSolidHarmonic_weightV' _).differentiable_solidHarmonicTStar _).comp
        (differentiable_id.sub_const 1))
    ((hP.differentiable_sphericalWStarCoord hm ℓ φ).comp (differentiable_id.add_const 1))
    (fun x h1 _ => pochC_ne_zero_of_re_pos (by
      rw [show ((x : ℂ) + 1 + m) / 2 - 1 = (((x + 1 + m) / 2 - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith) _) (fun s => ?_) s
  rw [hP.pochC_mul_sphericalWStarCoord hm, Finset.mul_sum]
  have hpoch : pochC ((s + 1 + m) / 2 - 1) (p + 2) =
      pochC ((s - 1 + m) / 2) (p + 1) * ((s - 1 + m) / 2 + (p + 1 : ℕ)) := by
    rw [pochC_succ, show (s + 1 + m) / 2 - 1 = (s - 1 + m) / 2 by ring]
  have hU : ∀ j, pochC ((s - 1 + m) / 2) (p + 1) *
      sphericalVStarCoord m p P 𝐠 (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)) s
        (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) φ) =
      (Real.pi : ℂ) ^ (p + 1) * tStar (EuclideanSpace ℝ (Fin m)) (s - 1)
        (schwartzMul (weightV P 𝐠 (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)) ∘ euclideanSpaceEquiv m)
          (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ))
            φ)) := fun j => by
    have h := (hP.isSolidHarmonic_weightV' (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j))).pochC_mul_solidHarmonicTStar
      (s - 1) (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ))
        φ)
    simpa only [finrank_euclideanSpace_fin] using h
  have hsum : ∑ j, schwartzMul (weightV P 𝐠 (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)) ∘ euclideanSpaceEquiv m)
      (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) φ) =
      schwartzMul (weightW P ℓ ∘ euclideanSpaceEquiv m) φ := by
    ext x
    rw [sum_apply, schwartzMul_apply (hasTemperateGrowth_ofReal_comp (hP.contDiff_weightW ℓ)
      (hP.weightW_homogeneous ℓ))]
    simp_rw [schwartzMul_apply (hP.isSolidHarmonic_weightV' _).hasTemperateGrowth_ofReal,
      smulLeftCLM_inner_apply, inner_single_one_right]
    set y := euclideanSpaceEquiv m x
    have h := sum_coord_mul_dual_mulLeft ℓ ((∑ k, P k y • 𝐠 k) * ιₘ y) y
    have h' : ∑ j, ((y j : ℝ) : ℂ) * (((ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j))
        ((∑ k, P k y • 𝐠 k) * ιₘ y) : ℝ) : ℂ) = ((ℓ (ιₘ y * (∑ k, P k y • 𝐠 k) * ιₘ y) : ℝ) : ℂ) := by
      rw [mul_assoc, ← h]; push_cast; rfl
    simp only [Function.comp_apply, weightW, weightV_eq_dual]
    rw [show ∑ j, (((ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)) ((∑ k, P k y • 𝐠 k) * ιₘ y) : ℝ) : ℂ) *
        ((x j : ℂ) * φ x) = (∑ j, ((y j : ℝ) : ℂ) * (((ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j))
          ((∑ k, P k y • 𝐠 k) * ιₘ y) : ℝ) : ℂ)) * φ x by
      rw [Finset.sum_mul _ _ (φ x)]
      refine Finset.sum_congr rfl ?_
      intro j _
      simp only [y, euclideanSpaceEquiv_apply_coord]; ring,
      h']
  have hlhs : pochC ((s + 1 + m) / 2 - 1) (p + 2) *
      ∑ j, sphericalVStarCoord m p P 𝐠 (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)) s
        (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) φ) =
      ((s - 1 + m) / 2 + (p + 1 : ℕ)) * (Real.pi : ℂ) ^ (p + 1) *
        tStar (EuclideanSpace ℝ (Fin m)) (s - 1) (schwartzMul (weightW P ℓ ∘ euclideanSpaceEquiv m) φ) := by
    rw [← hsum, map_sum, Finset.mul_sum, Finset.mul_sum, hpoch]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination ((s - 1 + m) / 2 + (p + 1 : ℕ)) * hU j
  rw [← Finset.mul_sum, hlhs, show s + 1 - 2 = s - 1 by ring]
  push_cast; ring

/-- **`W*_{λ,p}∂ = −(λ + m + 2p)U*_{λ−1,p} − (m − 2)V*_{λ−1,p}`** for every complex `λ`, read
through every `ℓ`, through the Fourier transform: the right-hand twin of [BDKD06b, Proposition 3.7]. -/
theorem cliffordDiracRight_sphericalWStar (hm : 0 < m) (s : ℂ) :
    cliffordDiracRight (fun ℓ => sphericalWStarCoord m p P ℓ s) = fun ℓ =>
      (-(s + m + 2 * p)) • sphericalUStarCoord m p P 𝐠 ℓ (s - 1) -
        ((m : ℂ) - 2) • sphericalVStarCoord m p P 𝐠 ℓ (s - 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  funext ℓ
  have key : ∀ s : ℂ, s • cliffordDiracRight (fun ℓ => sphericalWStarCoord m p P ℓ s) ℓ =
      s • ((-(s + m + 2 * p)) • sphericalUStarCoord m p P 𝐠 ℓ (s - 1) -
        ((m : ℂ) - 2) • sphericalVStarCoord m p P 𝐠 ℓ (s - 1)) := by
    intro s
    apply tempered_eq_of_fourier_eq
    rw [FourierTransform.fourier_smul, FourierTransform.fourier_smul, fourier_cliffordDiracRight,
      smul_comm s, smul_cliffordMulRightX]
    simp_rw [hP.fourier_sphericalWStarCoord_mul hm]
    rw [← smul_cliffordMulRightX, cliffordMulRightX_smul_sub_smul,
      congrFun (hP.cliffordMulRightX_sphericalWStar hm (-s - m - 2 * p)) ℓ,
      congrFun (IsCliffordMonogenicHomogeneous.cliffordMulRightX_sphericalTStar hP
        linearIndependent_euclideanCliffordGenerator hm (-s - m - 2 * p)) ℓ]
    simp only [sub_eq_add_neg, FourierTransform.fourier_add, FourierTransform.fourier_neg,
      FourierTransform.fourier_smul,
      IsCliffordMonogenicHomogeneous.fourier_sphericalUStarCoord hP
        linearIndependent_euclideanCliffordGenerator hm,
      IsCliffordMonogenicHomogeneous.fourier_sphericalVStarCoord hP
        linearIndependent_euclideanCliffordGenerator hm]
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hI : (-Complex.I) ^ (p + 1) = (-Complex.I) ^ p * (-Complex.I) := pow_succ _ _
    rw [show -(s + -1) + -(m : ℂ) + -(2 * p) = -s + -m + -(2 * p) + 1 by ring, hI]
    ext φ
    simp only [smul_apply, add_apply, neg_apply, smul_eq_mul]
    field_simp
    ring_nf
  ext φ
  refine eq_of_mul_eq_of_ne_zero_Ioo (c := fun s => s)
    (f := fun s => cliffordDiracRight (fun ℓ => sphericalWStarCoord m p P ℓ s) ℓ φ)
    (g := fun s => ((-(s + m + 2 * p)) • sphericalUStarCoord m p P 𝐠 ℓ (s - 1) -
        ((m : ℂ) - 2) • sphericalVStarCoord m p P 𝐠 ℓ (s - 1)) φ)
    (differentiable_cliffordDiracRight (A := fun s ℓ => sphericalWStarCoord m p P ℓ s)
      (fun ℓ ψ => hP.differentiable_sphericalWStarCoord hm ℓ ψ) ℓ φ) ?_
    (fun x h1 _ => by exact_mod_cast (show x ≠ 0 by linarith)) (fun s => ?_) s
  · simp only [sub_apply, smul_apply, smul_eq_mul]
    refine Differentiable.sub (Differentiable.mul (by fun_prop) ?_) (Differentiable.const_mul ?_ _)
    · exact ((hP.isSolidHarmonic_weightU' ℓ).differentiable_solidHarmonicTStar φ).comp
        ((differentiable_id.sub_const 1).sub_const 1)
    · exact ((hP.isSolidHarmonic_weightV' ℓ).differentiable_solidHarmonicTStar φ).comp
        ((differentiable_id.sub_const 1).sub_const 1)
  · have := congrArg (fun T : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ) => T φ) (key s)
    simpa only [smul_apply, smul_eq_mul] using this

/-- **`(λ + m + 2p − 1)∂V*_{λ,p} = 2π((m − 2)T*_{λ−1,p} + (λ − 1)W*_{λ−1,p})`** for every complex
`λ`, read through every `ℓ`: the left-hand twin of [BDKD06b, Lemma 4.1 (ii)]. -/
theorem cliffordDiracLeft_sphericalVStar_mul (hm : 0 < m) (s : ℂ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    (s + m + 2 * p - 1) • cliffordDiracLeft (fun ℓ => sphericalVStarCoord m p P 𝐠 ℓ s) ℓ =
      (2 * Real.pi : ℂ) • (((m : ℂ) - 2) • sphericalTStarDual m p P 𝐠 ℓ (s - 1) +
        (s - 1) • sphericalWStarCoord m p P ℓ (s - 1)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  apply tempered_eq_of_fourier_eq
  rw [FourierTransform.fourier_smul, FourierTransform.fourier_smul, fourier_cliffordDiracLeft,
    FourierTransform.fourier_add, FourierTransform.fourier_smul, FourierTransform.fourier_smul,
    hP.fourier_sphericalWStarCoord_mul hm,
    (hP.isSolidHarmonic_weightT ℓ).fourier_solidHarmonicTStar]
  simp only [IsCliffordMonogenicHomogeneous.fourier_sphericalVStarCoord hP
    linearIndependent_euclideanCliffordGenerator hm]
  rw [← smul_cliffordMulLeftX,
    congrFun (hP.cliffordMulLeftX_sphericalVStar hm (-s - m - 2 * p)) ℓ]
  simp only [finrank_euclideanSpace_fin]
  rw [show -(s - 1) - (m : ℂ) - 2 * p = -s - m - 2 * p + 1 by ring]
  have hI : (-Complex.I) ^ (p + 1) = (-Complex.I) ^ p * (-Complex.I) := pow_succ _ _
  rw [hI]
  ext φ
  simp only [smul_apply, add_apply, sub_apply, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- For `λ ≠ −m − 2p + 1`, **`∂V*_{λ,p} = 2π/(λ + m + 2p − 1) ((m − 2)T*_{λ−1,p} +
(λ − 1)W*_{λ−1,p})`**, read through every `ℓ`. -/
theorem cliffordDiracLeft_sphericalVStar (hm : 0 < m) {s : ℂ} (hs : s ≠ -m - 2 * p + 1) :
    cliffordDiracLeft (fun ℓ => sphericalVStarCoord m p P 𝐠 ℓ s) = fun ℓ =>
      (2 * Real.pi / (s + m + 2 * p - 1) : ℂ) •
        (((m : ℂ) - 2) • sphericalTStarDual m p P 𝐠 ℓ (s - 1) +
          (s - 1) • sphericalWStarCoord m p P ℓ (s - 1)) := by
  have hne : s + m + 2 * p - 1 ≠ 0 := fun h => hs (by linear_combination h)
  funext ℓ
  have h := hP.cliffordDiracLeft_sphericalVStar_mul hm s ℓ
  rw [div_eq_mul_inv, mul_comm, ← smul_smul, ← h, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- **`((λ + m)/2 − 1)_{p+1} W*_{λ,p} = π^{p+1} xP_px T*_{λ−2}`** for every complex `λ`, read through
every `ℓ`, applied to `φ`: with [BDKD06b]'s note `W*_λ = −T*_λ`, `W*_{λ,p} = −π^{p+1}
Γ((λ + m)/2 − 1)/Γ((λ + m)/2 + p) xP_px W*_{λ−2}`. -/
theorem pochC_mul_sphericalWStarCoord' (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (s : ℂ) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    pochC ((s + m) / 2 - 1) (p + 1) * sphericalWStarCoord m p P ℓ s φ =
      (Real.pi : ℂ) ^ (p + 1) * tStar (EuclideanSpace ℝ (Fin m)) (s - 2)
        (schwartzMul (weightW P ℓ ∘ euclideanSpaceEquiv m) φ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  refine eq_of_mul_eq_of_ne_zero_Ioo (c := fun s => (s + m) / 2 + p)
    (f := fun s => pochC ((s + m) / 2 - 1) (p + 1) * sphericalWStarCoord m p P ℓ s φ)
    (g := fun s => (Real.pi : ℂ) ^ (p + 1) * tStar (EuclideanSpace ℝ (Fin m)) (s - 2)
        (schwartzMul (weightW P ℓ ∘ euclideanSpaceEquiv m) φ))
    ((differentiable_pochC_comp (by fun_prop) (p + 1)).mul
      (hP.differentiable_sphericalWStarCoord hm ℓ φ))
    (((differentiable_tStar _).comp (differentiable_id.sub_const 2)).const_mul _)
    (fun x h1 _ => by
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      have : (0 : ℝ) ≤ p := p.cast_nonneg
      have : ((x : ℂ) + m) / 2 + p = (((x + m) / 2 + p : ℝ) : ℂ) := by push_cast; ring
      rw [this]
      exact_mod_cast (show (x + m) / 2 + p ≠ 0 by
        have : 0 < (x + m) / 2 + p := by linarith
        exact this.ne')) (fun s => ?_) s
  have h := hP.pochC_mul_sphericalWStarCoord hm ℓ s φ
  have hpoch : pochC ((s + m) / 2 - 1) (p + 2) =
      pochC ((s + m) / 2 - 1) (p + 1) * ((s + m) / 2 + p) := by
    rw [pochC_succ]; push_cast; ring_nf
  rw [hpoch] at h
  linear_combination h

/-- **`W*_{λ,p} = −π^{p+1} Γ((λ + m)/2 − 1)/Γ((λ + m)/2 + p) xP_px W*_{λ−2}`** for `λ ≠ −m − 2l + 2`,
`l ≤ p`, the quotient read as `1/((λ + m)/2 − 1)_{p+1}`, with `W*_{λ−2} = −T*_{λ−2}`, read through
every `ℓ`. -/
theorem sphericalWStarCoord_eq_tStar (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    {s : ℂ} (hs : ∀ l : ℕ, l ≤ p → s ≠ -m - 2 * l + 2) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    sphericalWStarCoord m p P ℓ s φ = -((Real.pi : ℂ) ^ (p + 1) / pochC ((s + m) / 2 - 1) (p + 1)) *
      -tStar (EuclideanSpace ℝ (Fin m)) (s - 2) (schwartzMul (weightW P ℓ ∘ euclideanSpaceEquiv m) φ) := by
  have hne : pochC ((s + m) / 2 - 1) (p + 1) ≠ 0 :=
    pochC_ne_zero_of_ne fun l hl h => hs l (by omega) (by linear_combination 2 * h)
  rw [neg_mul_neg, div_mul_eq_mul_div, eq_div_iff hne, ← hP.pochC_mul_sphericalWStarCoord' hm ℓ s φ]
  ring

/-- `T*_{λ,p}` read through `−ℓ` is `−T*_{λ,p}` read through `ℓ`. -/
theorem sphericalTStarDual_neg (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (s : ℂ) : sphericalTStarDual m p P 𝐠 (-ℓ) s = -sphericalTStarDual m p P 𝐠 ℓ s := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  change solidHarmonicTStar _ _ p s = -solidHarmonicTStar _ _ p s
  rw [← (hP.isSolidHarmonic_weightT ℓ).solidHarmonicTStar_neg]
  congr 1

/-- `U*_{λ,p}` read through `−ℓ` is `−U*_{λ,p}` read through `ℓ`. -/
theorem sphericalUStarCoord_neg (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (s : ℂ) : sphericalUStarCoord m p P 𝐠 (-ℓ) s = -sphericalUStarCoord m p P 𝐠 ℓ s := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  change solidHarmonicTStar _ _ (p + 1) (s - 1) = -solidHarmonicTStar _ _ (p + 1) (s - 1)
  rw [← (hP.isSolidHarmonic_weightU' ℓ).solidHarmonicTStar_neg]
  congr 1

/-- `V*_{λ,p}` read through `−ℓ` is `−V*_{λ,p}` read through `ℓ`. -/
theorem sphericalVStarCoord_neg (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (s : ℂ) : sphericalVStarCoord m p P 𝐠 (-ℓ) s = -sphericalVStarCoord m p P 𝐠 ℓ s := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  change solidHarmonicTStar _ _ (p + 1) (s - 1) = -solidHarmonicTStar _ _ (p + 1) (s - 1)
  rw [← (hP.isSolidHarmonic_weightV' ℓ).solidHarmonicTStar_neg]
  congr 1

/-- `W*_{λ,p}` read through `−ℓ` is `−W*_{λ,p}` read through `ℓ`. -/
theorem sphericalWStarCoord_neg_dual (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (s : ℂ) : sphericalWStarCoord m p P (-ℓ) s = -sphericalWStarCoord m p P ℓ s := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hH : harmonicPartW p P (-ℓ) ∘ euclideanSpaceEquiv m =
      fun x => -(harmonicPartW p P ℓ ∘ euclideanSpaceEquiv m) x := by
    funext x; simp only [Function.comp_apply, harmonicPartW, weightW, weightT, LinearMap.neg_apply]
    ring
  rw [sphericalWStarCoord, sphericalWStarCoord, hP.sphericalTStarDual_neg hm, hH,
    (hP.isSolidHarmonic_harmonicPartW hm ℓ).solidHarmonicTStar_neg, smul_neg, smul_neg, neg_add]

end IsVectorMonogenicHomogeneous

theorem cliffordDiracLeft_comp_neg
    (A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    cliffordDiracLeft (fun ℓ => A (-ℓ)) ℓ = cliffordDiracLeft A (-ℓ) := by
  simp [cliffordDiracLeft, LinearMap.neg_comp]

theorem cliffordDiracRight_comp_neg
    (A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    cliffordDiracRight (fun ℓ => A (-ℓ)) ℓ = cliffordDiracRight A (-ℓ) := by
  simp [cliffordDiracRight, LinearMap.neg_comp]

theorem cliffordMulLeftX_comp_neg
    (A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    cliffordMulLeftX (fun ℓ => A (-ℓ)) ℓ = cliffordMulLeftX A (-ℓ) := by
  simp [cliffordMulLeftX, LinearMap.neg_comp]

theorem cliffordMulRightX_comp_neg
    (A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    cliffordMulRightX (fun ℓ => A (-ℓ)) ℓ = cliffordMulRightX A (-ℓ) := by
  simp [cliffordMulRightX, LinearMap.neg_comp]

/-! ## The limits at `λ = −m − 2p` and `λ = −m − 2p + 1` -/

section Limits

variable {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
include hφ hcs

/-- **The constant Laurent coefficient of the weighted finite part at `ν = −n − 1`** is [BDS04]'s
finite part `⟨Fp r₊^{−n−1}, rᵉM_w[φ]⟩`, the monomial pseudofunction. -/
theorem tendsto_weightedFinitePartCont_sub {w : EuclideanPoint m → ℝ} (hw : Continuous w) (e n : ℕ) :
    Tendsto (fun ν : ℂ => weightedFinitePartCont m e w φ ν -
        ((iteratedDeriv n (fun r => r ^ e * sphereIntegralRadialWeight m w φ r) 0 /
          (n.factorial : ℝ) : ℝ) : ℂ) / (ν + n + 1))
      (𝓝[≠] (-(n : ℂ) - 1)) (𝓝 (weightedFinitePart m e (-((n + 1 : ℕ) : ℝ)) w φ : ℂ)) :=
  tendsto_finitePartCont_sub_finitePartPow (contDiff_pow_mul_sphereIntegralRadialWeight hw hφ e)
    (hasCompactSupport_pow_mul_sphereIntegralRadialWeight w hcs e) n

omit hφ hcs in
/-- `C̃(j) = a_m/((2j)! C(j)) = 2π^{m/2}/(2^{2j} j! Γ(m/2 + j))`. -/
theorem radialResidueCoeff_eq (hm : 0 < m) (j : ℕ) :
    radialResidueCoeff m j =
      2 * (Real.pi ^ ((m : ℝ) / 2) / (2 ^ (2 * j) * (j.factorial : ℝ) * Real.Gamma (m / 2 + j))) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := Real.Gamma_pos_of_pos (show (0 : ℝ) < m / 2 + j by positivity)
  have h2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < m / 2 by positivity)
  have hs : Real.sqrt Real.pi ^ m = Real.pi ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    ring_nf
  rw [radialResidueCoeff, sphericalMeanCoeff, sphereMeasure_real_univ_eq_two_mul, hs]
  have : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
  have : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
include hP

omit hcs in
/-- `ℓ(T_{λ,p}) = ⟨Fp r₊^{λ+m−1+p_e}, rᵉM_{ℓ(P_p)}[φ]⟩`, [BDS04]'s `T_{λ,p}` read by `ℓ`. -/
theorem dual_sphericalMonogenicT (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℝ) :
    ℓ (sphericalMonogenicT m p P s φ) =
      weightedFinitePart m (p % 2) (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) (weightT P 𝐠 ℓ) φ :=
  dual_sum_weightedFinitePart_smul hφ hcs (p % 2) _ P 𝐠 (fun k => (hP.contDiff k).continuous) ℓ

/-- **`∂V_{−m−2p+1,p} = lim_{λ→−m−2p+1} ((λ − 1)W_{λ−1,p} + (m − 2)T_{λ−1,p})`** on test
functions, coordinate `ℓ`, for the continuations in `λ`, `∂V_{−m−2p+1,p} = ∂V*_{−m−2p+1,p}/π`: the
left-hand twin of [BDKD06b, Remark 4.2]. -/
theorem tendsto_sphericalW_add_sphericalT_cliffordDiracLeft (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun z : ℂ => (z - 1) * weightedFinitePartCont m (p % 2) (weightW P ℓ) φ
        (z - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) + ((m : ℂ) - 2) *
          weightedFinitePartCont m (p % 2) (weightT P 𝐠 ℓ) φ
            (z - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - 2 * p + 1))
      (𝓝 (cliffordDiracLeft (fun ℓ => sphericalVStarCoord m p P 𝐠 ℓ (-m - 2 * p + 1)) ℓ
        (testSchwartz hφ hcs) / Real.pi)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hcont : ContinuousAt (fun z : ℂ => cliffordDiracLeft (fun ℓ => sphericalVStarCoord m p P 𝐠 ℓ z)
      ℓ (testSchwartz hφ hcs) / radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p + 1))
      (-(m : ℂ) - 2 * p + 1) := by
    refine ContinuousAt.div ?_ ?_ ?_
    · exact (differentiable_cliffordDiracLeft (A := fun z ℓ => sphericalVStarCoord m p P 𝐠 ℓ z)
        (fun ℓ ψ => ((hP.isSolidHarmonic_weightV' ℓ).differentiable_solidHarmonicTStar ψ).comp
          (differentiable_id.sub_const 1)) ℓ _).continuous.continuousAt
    · exact ((differentiable_radialNormalizer.comp
        ((differentiable_id.add_const _).add_const _)).continuous).continuousAt
    · rw [show -(m : ℂ) - 2 * p + 1 + 2 * p + 1 = 2 - m by ring, radialNormalizer_two_sub]
      exact_mod_cast Real.pi_ne_zero
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(-(m : ℂ) - 2 * p + 1)}ᶜ))
  rw [show -(m : ℂ) - 2 * p + 1 + 2 * p + 1 = 2 - m by ring, radialNormalizer_two_sub] at hlim
  refine hlim.congr' ?_
  have h0 : -(m : ℂ) - 2 * p + 1 + (-1 + (m : ℂ) - 1 + ((2 * (p / 2) : ℕ) : ℂ)) =
      -((2 * p - 2 * (p / 2) + 1 : ℕ) : ℂ) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  filter_upwards [eventually_add_ne_neg_natCast_sub_one h0,
    eventually_radialNormalizer_ne_zero (m := m) (c := -1 + 2 * p) (z₀ := -(m : ℂ) - 2 * p + 1)
      (by ring), self_mem_nhdsWithin] with z hz hN hne
  have hne : z ≠ -(m : ℂ) - 2 * p + 1 := hne
  have hs : ∀ n : ℕ, (z - 1) + m - 1 + ((2 * (p / 2) : ℕ) : ℂ) ≠ -(n : ℂ) - 1 := fun n h =>
    hz n (by linear_combination h)
  have hW := hP.sphericalWStarCoord_testSchwartz hφ hcs hm ℓ hs
  have hT := hP.sphericalTStarDual_testSchwartz hφ hcs hm ℓ hs
  have hU := congrArg (fun T : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ) => T (testSchwartz hφ hcs))
    (hP.cliffordDiracLeft_sphericalVStar_mul hm z ℓ)
  simp only [smul_apply, add_apply, smul_eq_mul, hW, hT] at hU
  have hN2 := radialNormalizer_add_two_mul (V := EuclideanSpace ℝ (Fin m)) (z - 1 + 2 * p)
  simp only [finrank_euclideanSpace_fin] at hN2
  rw [show z - 1 + 2 * p + 2 = z + 2 * p + 1 by ring] at hN2
  rw [show z + (-1 + 2 * (p : ℂ)) = z - 1 + 2 * p by ring] at hN
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hN2' : radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p + 1) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hN2
    exact mul_ne_zero hπ hN hN2.symm
  set N := radialNormalizer (EuclideanSpace ℝ (Fin m)) (z - 1 + 2 * p)
  set N2 := radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p + 1)
  set A := weightedFinitePartCont m (p % 2) (weightW P ℓ) φ (z - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℂ))
  set B := weightedFinitePartCont m (p % 2) (weightT P 𝐠 ℓ) φ (z - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℂ))
  set D := cliffordDiracLeft (fun ℓ => sphericalVStarCoord m p P 𝐠 ℓ z) ℓ (testSchwartz hφ hcs)
  have hzz : z + m + 2 * p - 1 ≠ 0 := fun h => hne (by linear_combination h)
  rw [div_eq_iff hN2']
  apply mul_left_cancel₀ hzz
  linear_combination hU - 2 * ((z - 1) * A + (m - 2) * B) * hN2

@[deprecated (since := "2026-11-18")] alias tendsto_remark_4_2_left :=
  tendsto_sphericalW_add_sphericalT_cliffordDiracLeft

/-- **`lim_{λ→−m−2p} W_{λ,p}x = −U_{−m−2p+1,p}`** on test functions, coordinate `ℓ`, with
`⟨W_{λ,p}x, φ⟩ = ∑ⱼ ⟨W_{λ,p}, xⱼφ⟩eⱼ` for the continuation in `λ` and `U_{−m−2p+1,p} =
U*_{−m−2p+1,p}/π`: the right-hand twin of [BDKD06b, Proposition 3.6 (iii)]. -/
theorem tendsto_cliffordMulRightX_sphericalW (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun z : ℂ => ∑ j, weightedFinitePartCont m (p % 2)
        (weightW P (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j))) (fun y => y j * φ y)
          (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - 2 * p))
      (𝓝 (-(sphericalUStarCoord m p P 𝐠 ℓ (-m - 2 * p + 1) (testSchwartz hφ hcs)) / Real.pi)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hcont : ContinuousAt (fun z : ℂ => -(sphericalUStarCoord m p P 𝐠 ℓ (z + 1)
      (testSchwartz hφ hcs)) / radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p + 2))
      (-(m : ℂ) - 2 * p) := by
    refine ContinuousAt.div (ContinuousAt.neg ?_) ?_ ?_
    · exact ((((hP.isSolidHarmonic_weightU' ℓ).differentiable_solidHarmonicTStar _).comp
        ((differentiable_id.add_const 1).sub_const 1)).continuous).continuousAt
    · exact ((differentiable_radialNormalizer.comp
        ((differentiable_id.add_const _).add_const _)).continuous).continuousAt
    · rw [show -(m : ℂ) - 2 * p + 2 * p + 2 = 2 - m by ring, radialNormalizer_two_sub]
      exact_mod_cast Real.pi_ne_zero
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(-(m : ℂ) - 2 * p)}ᶜ))
  rw [show -(m : ℂ) - 2 * p + 2 * p + 2 = 2 - m by ring, radialNormalizer_two_sub,
    show -(m : ℂ) - 2 * p + 1 = -m - 2 * p + 1 by ring] at hlim
  refine hlim.congr' ?_
  have h0 : -(m : ℂ) - 2 * p + ((m : ℂ) - 1 + ((2 * (p / 2) : ℕ) : ℂ)) =
      -((2 * p - 2 * (p / 2) + 1 : ℕ) : ℂ) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  filter_upwards [eventually_add_ne_neg_natCast_sub_one h0,
    eventually_radialNormalizer_ne_zero (m := m) (c := 2 * p) (z₀ := -(m : ℂ) - 2 * p) (by ring),
    self_mem_nhdsWithin] with z hz hN hne
  have hne : z ≠ -(m : ℂ) - 2 * p := hne
  have hs : ∀ n : ℕ, z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ) ≠ -(n : ℂ) - 1 := fun n h =>
    hz n (by linear_combination h)
  have hW : ∀ j, radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p) *
      weightedFinitePartCont m (p % 2) (weightW P (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)))
        (fun y => y j * φ y) (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) =
      sphericalWStarCoord m p P (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) z
        (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ))
          (testSchwartz hφ hcs)) := fun j => by
    rw [← testSchwartz_coord_mul hφ hcs j,
      hP.sphericalWStarCoord_testSchwartz (contDiff_coord_mul hφ j) (hcs.mul_left) hm _ hs]
  have hx := congrArg (fun T : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ) => T (testSchwartz hφ hcs))
    (congrFun (hP.cliffordMulRightX_sphericalWStar hm z) ℓ)
  simp only [cliffordMulRightX, sum_apply, innerCoordMul_apply, smul_apply, smul_eq_mul] at hx
  simp_rw [← hW] at hx
  have hN2 := radialNormalizer_add_two_mul (V := EuclideanSpace ℝ (Fin m)) (z + 2 * p)
  simp only [finrank_euclideanSpace_fin] at hN2
  have hz0 : z + 2 * p + m ≠ 0 := fun h => hne (by linear_combination h)
  have hN2' : radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p + 2) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hN2
    exact mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) hN hN2.symm
  rw [← Finset.mul_sum] at hx
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  rw [show z + 1 = z + 1 from rfl]
  set S := ∑ j, weightedFinitePartCont m (p % 2) (weightW P (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)))
    (fun y => y j * φ y) (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ))
  set V := sphericalUStarCoord m p P 𝐠 ℓ (z + 1) (testSchwartz hφ hcs)
  set N := radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p)
  set N2 := radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p + 2)
  have key : N * S * (2 * Real.pi) = -(z + m + 2 * p) * V := by
    rw [hx]; field_simp
  have : (2 * Real.pi : ℂ) * N * (S * N2 + V) = 0 := by
    linear_combination N2 * key - V * 2 * hN2
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (mul_ne_zero (mul_ne_zero two_ne_zero hπ) hN)
  · linear_combination -h

/-- **`lim_{λ→−m−2p} xT_{λ,p} = U_{−m−2p+1,p}`** on test functions, coordinate `ℓ`, with
`⟨xT_{λ,p}, φ⟩ = ∑ⱼ eⱼ⟨T_{λ,p}, xⱼφ⟩` for the continuation in `λ` and `U_{−m−2p+1,p} =
U*_{−m−2p+1,p}/π`. -/
theorem tendsto_cliffordMulLeftX_sphericalT (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun z : ℂ => ∑ j, weightedFinitePartCont m (p % 2)
        (weightT P 𝐠 (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j))) (fun y => y j * φ y)
          (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - 2 * p))
      (𝓝 (sphericalUStarCoord m p P 𝐠 ℓ (-m - 2 * p + 1) (testSchwartz hφ hcs) / Real.pi)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hcont : ContinuousAt (fun z : ℂ => sphericalUStarCoord m p P 𝐠 ℓ (z + 1)
      (testSchwartz hφ hcs) / radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p + 2))
      (-(m : ℂ) - 2 * p) := by
    refine ContinuousAt.div ?_ ?_ ?_
    · exact ((((hP.isSolidHarmonic_weightU' ℓ).differentiable_solidHarmonicTStar _).comp
        ((differentiable_id.add_const 1).sub_const 1)).continuous).continuousAt
    · exact ((differentiable_radialNormalizer.comp
        ((differentiable_id.add_const _).add_const _)).continuous).continuousAt
    · rw [show -(m : ℂ) - 2 * p + 2 * p + 2 = 2 - m by ring, radialNormalizer_two_sub]
      exact_mod_cast Real.pi_ne_zero
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(-(m : ℂ) - 2 * p)}ᶜ))
  rw [show -(m : ℂ) - 2 * p + 2 * p + 2 = 2 - m by ring, radialNormalizer_two_sub,
    show -(m : ℂ) - 2 * p + 1 = -m - 2 * p + 1 by ring] at hlim
  refine hlim.congr' ?_
  have h0 : -(m : ℂ) - 2 * p + ((m : ℂ) - 1 + ((2 * (p / 2) : ℕ) : ℂ)) =
      -((2 * p - 2 * (p / 2) + 1 : ℕ) : ℂ) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  filter_upwards [eventually_add_ne_neg_natCast_sub_one h0,
    eventually_radialNormalizer_ne_zero (m := m) (c := 2 * p) (z₀ := -(m : ℂ) - 2 * p) (by ring),
    self_mem_nhdsWithin] with z hz hN hne
  have hne : z ≠ -(m : ℂ) - 2 * p := hne
  have hs : ∀ n : ℕ, z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ) ≠ -(n : ℂ) - 1 := fun n h =>
    hz n (by linear_combination h)
  have hW : ∀ j, radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p) *
      weightedFinitePartCont m (p % 2) (weightT P 𝐠 (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)))
        (fun y => y j * φ y) (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) =
      sphericalTStarDual m p P 𝐠 (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)) z
        (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ))
          (testSchwartz hφ hcs)) := fun j => by
    rw [← testSchwartz_coord_mul hφ hcs j,
      hP.sphericalTStarDual_testSchwartz (contDiff_coord_mul hφ j) (hcs.mul_left) hm _ hs]
  have hx := congrArg (fun T : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ) => T (testSchwartz hφ hcs))
    (congrFun (IsCliffordMonogenicHomogeneous.cliffordMulLeftX_sphericalTStar hP
      linearIndependent_euclideanCliffordGenerator hm z) ℓ)
  simp only [cliffordMulLeftX, sum_apply, innerCoordMul_apply, smul_apply, smul_eq_mul] at hx
  simp_rw [← hW] at hx
  have hN2 := radialNormalizer_add_two_mul (V := EuclideanSpace ℝ (Fin m)) (z + 2 * p)
  simp only [finrank_euclideanSpace_fin] at hN2
  have hz0 : z + 2 * p + m ≠ 0 := fun h => hne (by linear_combination h)
  have hN2' : radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p + 2) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hN2
    exact mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) hN hN2.symm
  rw [← Finset.mul_sum] at hx
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  rw [show z + 1 = z + 1 from rfl]
  set S := ∑ j, weightedFinitePartCont m (p % 2) (weightT P 𝐠 (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)))
    (fun y => y j * φ y) (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ))
  set V := sphericalUStarCoord m p P 𝐠 ℓ (z + 1) (testSchwartz hφ hcs)
  set N := radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p)
  set N2 := radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p + 2)
  have key : N * S * (2 * Real.pi) = (z + m + 2 * p) * V := by
    rw [hx]; field_simp
  have : (2 * Real.pi : ℂ) * N * (S * N2 - V) = 0 := by
    linear_combination N2 * key + V * 2 * hN2
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (mul_ne_zero (mul_ne_zero two_ne_zero hπ) hN)
  · linear_combination (-1 : ℂ) * h

/-- **`lim_{λ→−m−2p} T_{λ,p}x = V_{−m−2p+1,p}`** on test functions, coordinate `ℓ`, with
`⟨T_{λ,p}x, φ⟩ = ∑ⱼ ⟨T_{λ,p}, xⱼφ⟩eⱼ` for the continuation in `λ` and `V_{−m−2p+1,p} =
V*_{−m−2p+1,p}/π`. -/
theorem tendsto_cliffordMulRightX_sphericalT (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun z : ℂ => ∑ j, weightedFinitePartCont m (p % 2)
        (weightT P 𝐠 (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j))) (fun y => y j * φ y)
          (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - 2 * p))
      (𝓝 (sphericalVStarCoord m p P 𝐠 ℓ (-m - 2 * p + 1) (testSchwartz hφ hcs) / Real.pi)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hcont : ContinuousAt (fun z : ℂ => sphericalVStarCoord m p P 𝐠 ℓ (z + 1)
      (testSchwartz hφ hcs) / radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p + 2))
      (-(m : ℂ) - 2 * p) := by
    refine ContinuousAt.div ?_ ?_ ?_
    · exact ((((hP.isSolidHarmonic_weightV' ℓ).differentiable_solidHarmonicTStar _).comp
        ((differentiable_id.add_const 1).sub_const 1)).continuous).continuousAt
    · exact ((differentiable_radialNormalizer.comp
        ((differentiable_id.add_const _).add_const _)).continuous).continuousAt
    · rw [show -(m : ℂ) - 2 * p + 2 * p + 2 = 2 - m by ring, radialNormalizer_two_sub]
      exact_mod_cast Real.pi_ne_zero
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(-(m : ℂ) - 2 * p)}ᶜ))
  rw [show -(m : ℂ) - 2 * p + 2 * p + 2 = 2 - m by ring, radialNormalizer_two_sub,
    show -(m : ℂ) - 2 * p + 1 = -m - 2 * p + 1 by ring] at hlim
  refine hlim.congr' ?_
  have h0 : -(m : ℂ) - 2 * p + ((m : ℂ) - 1 + ((2 * (p / 2) : ℕ) : ℂ)) =
      -((2 * p - 2 * (p / 2) + 1 : ℕ) : ℂ) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  filter_upwards [eventually_add_ne_neg_natCast_sub_one h0,
    eventually_radialNormalizer_ne_zero (m := m) (c := 2 * p) (z₀ := -(m : ℂ) - 2 * p) (by ring),
    self_mem_nhdsWithin] with z hz hN hne
  have hne : z ≠ -(m : ℂ) - 2 * p := hne
  have hs : ∀ n : ℕ, z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ) ≠ -(n : ℂ) - 1 := fun n h =>
    hz n (by linear_combination h)
  have hW : ∀ j, radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p) *
      weightedFinitePartCont m (p % 2) (weightT P 𝐠 (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)))
        (fun y => y j * φ y) (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) =
      sphericalTStarDual m p P 𝐠 (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) z
        (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ))
          (testSchwartz hφ hcs)) := fun j => by
    rw [← testSchwartz_coord_mul hφ hcs j,
      hP.sphericalTStarDual_testSchwartz (contDiff_coord_mul hφ j) (hcs.mul_left) hm _ hs]
  have hx := congrArg (fun T : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ) => T (testSchwartz hφ hcs))
    (congrFun (IsCliffordMonogenicHomogeneous.cliffordMulRightX_sphericalTStar hP
      linearIndependent_euclideanCliffordGenerator hm z) ℓ)
  simp only [cliffordMulRightX, sum_apply, innerCoordMul_apply, smul_apply, smul_eq_mul] at hx
  simp_rw [← hW] at hx
  have hN2 := radialNormalizer_add_two_mul (V := EuclideanSpace ℝ (Fin m)) (z + 2 * p)
  simp only [finrank_euclideanSpace_fin] at hN2
  have hz0 : z + 2 * p + m ≠ 0 := fun h => hne (by linear_combination h)
  have hN2' : radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p + 2) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hN2
    exact mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) hN hN2.symm
  rw [← Finset.mul_sum] at hx
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  rw [show z + 1 = z + 1 from rfl]
  set S := ∑ j, weightedFinitePartCont m (p % 2) (weightT P 𝐠 (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)))
    (fun y => y j * φ y) (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ))
  set V := sphericalVStarCoord m p P 𝐠 ℓ (z + 1) (testSchwartz hφ hcs)
  set N := radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p)
  set N2 := radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p + 2)
  have key : N * S * (2 * Real.pi) = (z + m + 2 * p) * V := by
    rw [hx]; field_simp
  have : (2 * Real.pi : ℂ) * N * (S * N2 - V) = 0 := by
    linear_combination N2 * key + V * 2 * hN2
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (mul_ne_zero (mul_ne_zero two_ne_zero hπ) hN)
  · linear_combination (-1 : ℂ) * h

/-- **The limit of [BDKD06b, Remark 4.2] computed**: as `λ → −m − 2p + 1`,
`(λ − 1)W_{λ−1,p} + (m − 2)T_{λ−1,p} → (m − 2)T_{−m−2p,p} − (m + 2p)W_{−m−2p,p} +
Res_{λ=−m−2p}W_{λ,p}` on test functions, coordinate `ℓ`, the continuations in `λ` on the left and
[BDS03]'s `T_{−m−2p,p}`, `W_{−m−2p,p}` on the right (the monomial pseudofunctions at the pole, the
constant Laurent coefficients, `tendsto_weightedFinitePartCont_sub`), with the residue
`a_m/((2p + 2)! C(p + 1)) xP_pxΔ^{p+1}δ` of [BDKD06b, Proposition 3.5]. -/
theorem tendsto_sphericalW_add_sphericalT (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun z : ℂ => (z - 1) * weightedFinitePartCont m (p % 2) (weightW P ℓ) φ
        (z - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) + ((m : ℂ) - 2) *
          weightedFinitePartCont m (p % 2) (weightT P 𝐠 ℓ) φ
            (z - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - 2 * p + 1))
      (𝓝 (((m : ℂ) - 2) * (ℓ (sphericalMonogenicT m p P (-(m : ℝ) - 2 * p) φ) : ℂ) -
        ((m : ℂ) + 2 * p) * (ℓ (sphericalMonogenicW m p P (-(m : ℝ) - 2 * p) φ) : ℂ) +
        ((radialResidueCoeff m (p + 1) *
          hessianTrace^[p + 1] (fun x => weightW P ℓ x * φ x) 0 : ℝ) : ℂ))) := by
  set z₀ : ℂ := -(m : ℂ) - 2 * p + 1 with hz₀
  set n₀ : ℕ := 2 * p - 2 * (p / 2) with hn₀
  have hn₀c : (n₀ : ℂ) = 2 * p - ((2 * (p / 2) : ℕ) : ℂ) := by
    rw [hn₀, Nat.cast_sub (by omega)]; push_cast; ring
  have hn₀r : (-((n₀ + 1 : ℕ) : ℝ)) = -(m : ℝ) - 2 * p + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) := by
    rw [hn₀, Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  have hsh : Tendsto (fun z : ℂ => z - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) (𝓝[≠] z₀)
      (𝓝[≠] (-(n₀ : ℂ) - 1)) := by
    have := tendsto_add_const_nhdsNE ((m : ℂ) - 2 + ((2 * (p / 2) : ℕ) : ℂ)) z₀
    rw [show z₀ + ((m : ℂ) - 2 + ((2 * (p / 2) : ℕ) : ℂ)) = -(n₀ : ℂ) - 1 by
      rw [hn₀c, hz₀]; ring] at this
    exact this.congr fun z => by ring
  have hA := (tendsto_weightedFinitePartCont_sub hφ hcs (hP.contDiff_weightW ℓ).continuous
    (p % 2) n₀).comp hsh
  have hB := (tendsto_weightedFinitePartCont_sub hφ hcs (hP.contDiff_weightT ℓ).continuous
    (p % 2) n₀).comp hsh
  have hL := hP.tendsto_sphericalW_add_sphericalT_cliffordDiracRight hφ hcs hm ℓ
  have hR := hP.residue_W_pole hφ hcs hm ℓ 0
  simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero] at hR
  have hsh2 : Tendsto (fun z : ℂ => z + -1) (𝓝[≠] z₀) (𝓝[≠] (-(m : ℂ) - 2 * p)) := by
    have := tendsto_add_const_nhdsNE (-1) z₀
    rwa [show z₀ + -1 = -(m : ℂ) - 2 * p by rw [hz₀]; ring] at this
  have hR' := hR.comp hsh2
  have hW0 := hP.dual_sphericalMonogenicW hφ hcs ℓ (-(m : ℝ) - 2 * p)
  have hT0 := hP.dual_sphericalMonogenicT hφ hcs ℓ (-(m : ℝ) - 2 * p)
  rw [← hn₀r] at hW0 hT0
  set a : ℂ := ((iteratedDeriv n₀ (fun r => r ^ (p % 2) *
    sphereIntegralRadialWeight m (weightW P ℓ) φ r) 0 / (n₀.factorial : ℝ) : ℝ) : ℂ) with ha
  set b : ℂ := ((iteratedDeriv n₀ (fun r => r ^ (p % 2) *
    sphereIntegralRadialWeight m (weightT P 𝐠 ℓ) φ r) 0 / (n₀.factorial : ℝ) : ℝ) : ℂ) with hb
  set A : ℂ → ℂ := fun z => weightedFinitePartCont m (p % 2) (weightW P ℓ) φ
    (z - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) with hAdef
  set B : ℂ → ℂ := fun z => weightedFinitePartCont m (p % 2) (weightT P 𝐠 ℓ) φ
    (z - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) with hBdef
  have hδ : ∀ z : ℂ, z - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℂ) + n₀ + 1 = z - z₀ := fun z => by
    rw [hn₀c, hz₀]; ring
  have h0 : Tendsto (fun z : ℂ => z - z₀) (𝓝[≠] z₀) (𝓝 0) := by
    have := ((continuous_sub_right z₀).tendsto z₀).mono_left (nhdsWithin_le_nhds (s := {z₀}ᶜ))
    rwa [sub_self] at this
  have hz1 : Tendsto (fun z : ℂ => z - 1) (𝓝[≠] z₀) (𝓝 (z₀ - 1)) :=
    ((continuous_sub_right (1 : ℂ)).tendsto z₀).mono_left nhdsWithin_le_nhds
  have hmul : ∀ (F : ℂ → ℂ) (c F₀ : ℂ), Tendsto (fun z => F z - c / (z - z₀)) (𝓝[≠] z₀) (𝓝 F₀) →
      Tendsto (fun z => (z - z₀) * F z) (𝓝[≠] z₀) (𝓝 c) := fun F c F₀ hF => by
    have := (h0.mul hF).add_const c
    rw [zero_mul, zero_add] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z - z₀ ≠ 0 := sub_ne_zero.2 hz
    field_simp
    ring
  have hA' : Tendsto (fun z => A z - a / (z - z₀)) (𝓝[≠] z₀)
      (𝓝 (weightedFinitePart m (p % 2) (-((n₀ + 1 : ℕ) : ℝ)) (weightW P ℓ) φ : ℂ)) :=
    hA.congr fun z => by simp only [Function.comp_apply, hδ, hAdef]
  have hB' : Tendsto (fun z => B z - b / (z - z₀)) (𝓝[≠] z₀)
      (𝓝 (weightedFinitePart m (p % 2) (-((n₀ + 1 : ℕ) : ℝ)) (weightT P 𝐠 ℓ) φ : ℂ)) :=
    hB.congr fun z => by simp only [Function.comp_apply, hδ, hBdef]
  have hmA := hmul A a _ hA'
  have hmB := hmul B b _ hB'
  have haR : a = ((radialResidueCoeff m (p + 1) *
      hessianTrace^[p + 1] (fun x => weightW P ℓ x * φ x) 0 : ℝ) : ℂ) := by
    refine tendsto_nhds_unique hmA (hR'.congr fun z => ?_)
    simp only [Function.comp_apply, hAdef, hz₀]
    ring_nf
  have hrel : (z₀ - 1) * a + ((m : ℂ) - 2) * b = 0 := by
    have h1 : Tendsto (fun z => (z - z₀) * ((z - 1) * A z + ((m : ℂ) - 2) * B z)) (𝓝[≠] z₀)
        (𝓝 0) := by
      have := h0.mul hL
      rw [zero_mul] at this
      exact this
    have h2 : Tendsto (fun z => (z - z₀) * ((z - 1) * A z + ((m : ℂ) - 2) * B z)) (𝓝[≠] z₀)
        (𝓝 ((z₀ - 1) * a + ((m : ℂ) - 2) * b)) :=
      ((hz1.mul hmA).add (tendsto_const_nhds.mul hmB)).congr fun z => by ring
    exact tendsto_nhds_unique h2 h1
  have hlim := ((hz1.mul hA').add (tendsto_const_nhds (x := (m : ℂ) - 2) |>.mul hB')).add_const a
  have hval : (z₀ - 1) * (weightedFinitePart m (p % 2) (-((n₀ + 1 : ℕ) : ℝ)) (weightW P ℓ) φ : ℂ) +
      ((m : ℂ) - 2) * (weightedFinitePart m (p % 2) (-((n₀ + 1 : ℕ) : ℝ)) (weightT P 𝐠 ℓ) φ : ℂ) + a =
      ((m : ℂ) - 2) * (ℓ (sphericalMonogenicT m p P (-(m : ℝ) - 2 * p) φ) : ℂ) -
        ((m : ℂ) + 2 * p) * (ℓ (sphericalMonogenicW m p P (-(m : ℝ) - 2 * p) φ) : ℂ) +
        ((radialResidueCoeff m (p + 1) *
          hessianTrace^[p + 1] (fun x => weightW P ℓ x * φ x) 0 : ℝ) : ℂ) := by
    rw [hW0, hT0, ← haR, hz₀]
    ring
  rw [← hval]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z - z₀ ≠ 0 := sub_ne_zero.2 hz
  show (z - 1) * (A z - a / (z - z₀)) + ((m : ℂ) - 2) * (B z - b / (z - z₀)) + a =
    (z - 1) * A z + ((m : ℂ) - 2) * B z
  field_simp
  linear_combination (-1 : ℂ) * hrel

@[deprecated (since := "2026-11-18")] alias tendsto_remark_4_2_eq :=
  tendsto_sphericalW_add_sphericalT

/-- **`U*_{−m−2p+1,p}∂ = π((m − 2)T_{−m−2p,p} − (m + 2p)W_{−m−2p,p}) + 2πW*_{−m−2p,p}`** on test
functions, coordinate `ℓ`, with [BDS03]'s `T_{−m−2p,p}`, `W_{−m−2p,p}` at their pole (the monomial
pseudofunctions): the value the entire family `λ ↦ U*_{λ,p}∂` takes in the hiatus of [BDKD06b,
Lemma 4.1 (ii)], from `tendsto_sphericalW_add_sphericalT_cliffordDiracRight`,
`tendsto_sphericalW_add_sphericalT` and
`Res_{λ=−m−2p}W_{λ,p} = 2W*_{−m−2p,p}`. -/
theorem cliffordDiracRight_sphericalUStar_neg (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    cliffordDiracRight (fun ℓ => sphericalUStarCoord m p P 𝐠 ℓ (-m - 2 * p + 1)) ℓ
        (testSchwartz hφ hcs) =
      Real.pi * (((m : ℂ) - 2) * (ℓ (sphericalMonogenicT m p P (-(m : ℝ) - 2 * p) φ) : ℂ) -
        ((m : ℂ) + 2 * p) * (ℓ (sphericalMonogenicW m p P (-(m : ℝ) - 2 * p) φ) : ℂ)) +
      2 * Real.pi * sphericalWStarCoord m p P ℓ (-m - 2 * p) (testSchwartz hφ hcs) := by
  have h := tendsto_nhds_unique (hP.tendsto_sphericalW_add_sphericalT_cliffordDiracRight hφ hcs hm
      ℓ)
    (hP.tendsto_sphericalW_add_sphericalT hφ hcs hm ℓ)
  have hW := hP.sphericalWStarCoord_testSchwartz_exceptional hφ hcs hm ℓ 0
  simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, one_mul] at hW
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [div_eq_iff hπ] at h
  rw [h, hW, radialResidueCoeff_eq hm]
  push_cast
  ring

/-- **`∂V*_{−m−2p+1,p} = π((m − 2)T_{−m−2p,p} − (m + 2p)W_{−m−2p,p}) + 2πW*_{−m−2p,p}`** on test
functions, coordinate `ℓ`: the left-hand twin of `cliffordDiracRight_sphericalUStar_neg`. -/
theorem cliffordDiracLeft_sphericalVStar_neg (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    cliffordDiracLeft (fun ℓ => sphericalVStarCoord m p P 𝐠 ℓ (-m - 2 * p + 1)) ℓ
        (testSchwartz hφ hcs) =
      Real.pi * (((m : ℂ) - 2) * (ℓ (sphericalMonogenicT m p P (-(m : ℝ) - 2 * p) φ) : ℂ) -
        ((m : ℂ) + 2 * p) * (ℓ (sphericalMonogenicW m p P (-(m : ℝ) - 2 * p) φ) : ℂ)) +
      2 * Real.pi * sphericalWStarCoord m p P ℓ (-m - 2 * p) (testSchwartz hφ hcs) := by
  have h := tendsto_nhds_unique (hP.tendsto_sphericalW_add_sphericalT_cliffordDiracLeft hφ hcs hm ℓ)
    (hP.tendsto_sphericalW_add_sphericalT hφ hcs hm ℓ)
  have hW := hP.sphericalWStarCoord_testSchwartz_exceptional hφ hcs hm ℓ 0
  simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, one_mul] at hW
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [div_eq_iff hπ] at h
  rw [h, hW, radialResidueCoeff_eq hm]
  push_cast
  ring

end IsVectorMonogenicHomogeneous

end Limits

end CliffordAnalysis

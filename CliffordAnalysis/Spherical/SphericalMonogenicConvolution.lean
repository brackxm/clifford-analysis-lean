/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.SphericalMonogenicStarRelations
public import ClassicalAnalysis.DistributionTheory.AlgebraValuedConvolution

/-!
# Convolutions of the families `T*_{λ,p}`, `U*_{λ,p}`

[BDKD05bb, §§3, 5]. Clifford-valued tempered distributions are families `ℓ ↦ ℓ(A)` over the linear
functionals `ℓ` on `R_{0,m}` (as in `Spherical/SphericalMonogenicWFourier.lean`); their convolution
`ℓ(A ∗ B) = ∑_{I,J} ℓ(e_Ie_J) A_I ∗ B_J`, `A_I`, `B_J` the coordinates in the basis `e_A`, is genuine
when each `A_I ∗ B_J` is, through the Fourier transform (`IsTemperedConvolutionSum` of
`ClassicalAnalysis/DistributionTheory/TemperedProduct.lean`): `IsCliffordConvolution A B W`, the case of the basis `e_A`
of `IsBasisConvolution`, the convolution of distributions valued in any real algebra with a finite
basis (`ClassicalAnalysis/DistributionTheory/AlgebraValuedConvolution.lean`; `ℝ_{2,0}` in
`Spherical/PlaneSphericalMonogenic.lean`), genuine by `isBasisConvolution_of_fourier` when the
Fourier transforms are homogeneous functions.

* `polyDerivRight`, `polyDerivLeft` — `A P_p(∂)` and `P_p(∂)A` for `P_p = ∑ₖ Pₖbₖ`, the second, and
  `polyAt`, for constants `bₖ` in any real algebra;
* `isFunctionDist_fourier_tStar`, `…_uStar`, `…_vStar`, `isFunctionDist_sphericalWStarCoord` — the
  Fourier transforms of `T*_{λ,p}`, `U*_{λ,p}`, `V*_{λ,p}` as functions, and `W*_{λ,p}` as a function;
* `polyDerivRight_tStarZero`, `polyDerivRight_uStarZero` — **[BDKD05bb, Lemma 3.2]**,
  `T*_{λ+2p,0}P_p(∂) = (−2)ᵖ(−λ/2 − p)_p T*_{λ,p}` and its `U*` analogue, every `λ`;
* `isCliffordConvolution_tStar_tStarZero` and its siblings — **[BDKD05bb, Lemma 3.3]**;
  `isCliffordConvolution_tStar_tStar`, `…_uStar_tStar`, `…_tStar_uStar`, `…_uStar_uStar` —
  **[BDKD05bb, Proposition 3.4]**, with `c_{m,q}` (`convConstPow`), genuine convolutions, the symbol
  of the first `isFunctionDist_fourier_convConstPow_polyDerivRight`;
* `isCliffordConvolution_hilbertT` — **[BDKD05bb, (5.5)]**, its constant `convConstPow_hilbertT`;
  `cauchyConst` — `a_{n,p}` (5.7) (the constants in
  `ClassicalAnalysis/NormalizedRadial/KernelConstants.lean`);
  `hilbertFamily`, `hilbertPFamily` — `H`, `H_p`; `fourier_hilbertPFamily` — (5.31);
  `polyDerivRight_hilbertFamily` — (5.35), `H P_p(∂) = H_p`;
  `isCliffordConvolution_hilbertFamily_hilbertPFamily` — (5.36), `H ∗ H_p = P_p(∂)δ`;
* `cliffordDiracLeft_fundamentalP` — (5.16), `∂E_p = P_p(∂)δ`; `generalizedCauchyFamily`,
  `cauchyRiemann_generalizedCauchyFamily`, `isFunctionDist_generalizedCauchyFamily_zero` —
  **[BDKD05bb, Proposition 5.1 (ii), (iii)]** in `ℝ^{m+1}`; `cliffordShift`,
  `IsCliffordMonogenicHomogeneous.comp_tail` — a homogeneous monogenic of `ℝ^m` is one of
  `ℝ^{m+1}` not depending on `x₀`, `eⱼ ↦ eⱼ₊₁`;
* `isFunctionDist_fourier_hilbertFamily` — `F[H] = iω`; `not_forall_fourier_hilbertFamily_printed` —
  the printed `F[H] = (2i/a_{m+1})ω` of [BDKD05bb, P(3)] fails.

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

/-! ## Clifford-valued convolution -/

variable (m) in
/-- **`W = A ∗ B` as a genuine convolution of Clifford-valued tempered distributions**, read
through every `ℓ`: `ℓ(W) = ∑_{I,J} ℓ(e_Ie_J) A_I ∗ B_J`, `A_I = A(e_I^*)` the coordinates in the
basis `e_A`. -/
abbrev IsCliffordConvolution
    (A B W : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)) :
    Prop :=
  IsBasisConvolution (euclideanCliffordBasis m) A B W

/-! ## The families and their Fourier transforms as functions -/

/-- `P₀ = 1`, the scalar homogeneous monogenic of degree `0`. -/
def onePoly : Unit → EuclideanPoint m → ℝ := fun _ _ => 1

/-- The coefficient `1` of `P₀ = 1`. -/
def oneCoeff : Unit → EuclideanCliffordAlgebra m := fun _ => 1

theorem isCliffordMonogenicHomogeneous_one :
    IsCliffordMonogenicHomogeneous (m := m) 0 onePoly oneCoeff where
  contDiff _ := contDiff_const
  homogeneous _ _ _ := by simp [onePoly]
  left := by
    funext x
    simp only [onePoly, oneCoeff, one_smul, Finset.univ_unique, Finset.sum_singleton]
    simp [smoothDirac, smoothPartial_const]
  right := by
    funext x
    simp only [onePoly, oneCoeff, one_smul, Finset.univ_unique, Finset.sum_singleton]
    simp [smoothRightDirac, smoothPartial_const]

theorem linearIndependent_oneCoeff : LinearIndependent ℝ (oneCoeff (m := m)) :=
  linearIndependent_unique_iff.2 euclideanClifford_one_ne_zero

variable (m) in
/-- `P_p(ξ) = ∑ₖ Pₖ(ξ)bₖ`, on `EuclideanSpace ℝ (Fin m)`, the constants `bₖ` in any real vector
space. -/
def polyAt {ι : Type*} [Fintype ι] {𝔄 : Type*} [AddCommGroup 𝔄] [Module ℝ 𝔄]
    (P : ι → EuclideanPoint m → ℝ) (b : ι → 𝔄) (ξ : EuclideanSpace ℝ (Fin m)) : 𝔄 :=
  ∑ k, P k (euclideanSpaceEquiv m ξ) • b k

variable (m) in
/-- The vector `ξ = ∑ⱼ ξⱼeⱼ` in `R_{0,m}`. -/
def vecAt (ξ : EuclideanSpace ℝ (Fin m)) : EuclideanCliffordAlgebra m :=
  ιₘ (euclideanSpaceEquiv m ξ)

theorem polyAt_one (ξ : EuclideanSpace ℝ (Fin m)) : polyAt m onePoly (oneCoeff (m := m)) ξ = 1 := by
  simp [polyAt, onePoly, oneCoeff]

theorem vecAt_smul (t : ℝ) (ξ : EuclideanSpace ℝ (Fin m)) : vecAt m (t • ξ) = t • vecAt m ξ := by
  rw [vecAt, vecAt, map_smul, map_smul]

theorem continuous_dual_vecAt (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Continuous fun ξ => ℓ (vecAt m ξ) := by
  have : (fun ξ => ℓ (vecAt m ξ)) = fun ξ => ∑ j, (euclideanSpaceEquiv m ξ) j * ℓ (𝐠 j) := by
    funext ξ
    rw [vecAt, ι_eq_sum_smul_generator, map_sum]
    simp only [map_smul, smul_eq_mul, euclideanCliffordGenerator]
  rw [this]
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp (euclideanSpaceEquiv m).continuous).mul continuous_const

namespace IsCliffordMonogenicHomogeneous

variable {ι : Type*} [Fintype ι] {p : ℕ} {P : ι → EuclideanPoint m → ℝ}
  {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
include hP

theorem polyAt_smul (t : ℝ) (ξ : EuclideanSpace ℝ (Fin m)) :
    polyAt m P b (t • ξ) = t ^ p • polyAt m P b ξ := by
  simp only [polyAt, map_smul, hP.homogeneous, Finset.smul_sum, smul_smul]

theorem continuous_dual_polyAt (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Continuous fun ξ => ℓ (polyAt m P b ξ) := by
  simp only [polyAt, map_sum, map_smul, smul_eq_mul]
  exact continuous_finsetSum _ fun k _ =>
    ((hP.contDiff k).continuous.comp (euclideanSpaceEquiv m).continuous).mul continuous_const

theorem vecAt_mul_polyAt_smul (t : ℝ) (ξ : EuclideanSpace ℝ (Fin m)) :
    vecAt m (t • ξ) * polyAt m P b (t • ξ) = t ^ (p + 1) • (vecAt m ξ * polyAt m P b ξ) := by
  rw [vecAt_smul, hP.polyAt_smul, smul_mul_smul_comm, pow_succ, mul_comm]

variable (hb : LinearIndependent ℝ b)
include hb

theorem continuous_dual_vecAt_mul_polyAt (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Continuous fun ξ => ℓ (vecAt m ξ * polyAt m P b ξ) := by
  have h := (hP.isSolidHarmonic_weightU hb ℓ).contDiff.continuous
  refine h.congr fun ξ => ?_
  simp only [Function.comp_apply, weightU_eq_dual, vecAt, polyAt]

/-- **`F[T*_{λ,p}]` as a function**: `(−i)ᵖ π^{−λ/2}/Γ(−λ/2) |ξ|^{−λ−m−2p} ℓ(P_p(ξ))` for
`Re λ < −p`. -/
theorem isFunctionDist_fourier_tStar (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    {s : ℂ} (hs : s.re < -(p : ℝ)) :
    IsFunctionDist (𝓕 (sphericalTStarDual m p P b ℓ s))
      (fun ξ => ((-Complex.I) ^ p * radialNormalizer (EuclideanSpace ℝ (Fin m)) (-s - m)) *
        ((‖ξ‖ : ℂ) ^ (-s - m - 2 * p) * (ℓ (polyAt m P b ξ) : ℂ))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have h := (hP.isSolidHarmonic_weightT hb ℓ).isFunctionDist_fourier_solidHarmonicTStar hs
  simp only [finrank_euclideanSpace_fin] at h
  refine h.congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [Function.comp_apply, weightT, polyAt]

/-- **`F[U*_{λ,p}]` as a function**: `(−i)^{p+1} π^{(1−λ)/2}/Γ((1−λ)/2) |ξ|^{−λ−m−2p−1}
ℓ(ξP_p(ξ))` for `Re λ < −p`. -/
theorem isFunctionDist_fourier_uStar (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    {s : ℂ} (hs : s.re < -(p : ℝ)) :
    IsFunctionDist (𝓕 (sphericalUStarCoord m p P b ℓ s))
      (fun ξ => ((-Complex.I) ^ (p + 1) *
          radialNormalizer (EuclideanSpace ℝ (Fin m)) (-s - m + 1)) *
        ((‖ξ‖ : ℂ) ^ (-s - m - 2 * p - 1) * (ℓ (vecAt m ξ * polyAt m P b ξ) : ℂ))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have h := (hP.isSolidHarmonic_weightU hb ℓ).isFunctionDist_fourier_solidHarmonicTStar
    (s := s - 1) (by simp only [Complex.sub_re, Complex.one_re]; push_cast; linarith)
  simp only [finrank_euclideanSpace_fin] at h
  refine h.congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [Function.comp_apply, weightU_eq_dual, polyAt, vecAt]
  rw [show -(s - 1) - (m : ℂ) = -s - m + 1 by ring,
    show -s - (m : ℂ) + 1 - 2 * ((p + 1 : ℕ) : ℂ) = -s - m - 2 * p - 1 by push_cast; ring]

/-- **`F[V*_{λ,p}]` as a function**: `(−i)^{p+1} π^{(1−λ)/2}/Γ((1−λ)/2) |ξ|^{−λ−m−2p−1}
ℓ(P_p(ξ)ξ)` for `Re λ < −p`. -/
theorem isFunctionDist_fourier_vStar (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    {s : ℂ} (hs : s.re < -(p : ℝ)) :
    IsFunctionDist (𝓕 (sphericalVStarCoord m p P b ℓ s))
      (fun ξ => ((-Complex.I) ^ (p + 1) *
          radialNormalizer (EuclideanSpace ℝ (Fin m)) (-s - m + 1)) *
        ((‖ξ‖ : ℂ) ^ (-s - m - 2 * p - 1) * (ℓ (polyAt m P b ξ * vecAt m ξ) : ℂ))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have h := (hP.isSolidHarmonic_weightV hb ℓ).isFunctionDist_fourier_solidHarmonicTStar
    (s := s - 1) (by simp only [Complex.sub_re, Complex.one_re]; push_cast; linarith)
  simp only [finrank_euclideanSpace_fin] at h
  refine h.congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [Function.comp_apply, weightV_eq_dual, polyAt, vecAt]
  rw [show -(s - 1) - (m : ℂ) = -s - m + 1 by ring,
    show -s - (m : ℂ) + 1 - 2 * ((p + 1 : ℕ) : ℂ) = -s - m - 2 * p - 1 by push_cast; ring]

end IsCliffordMonogenicHomogeneous

/-! ## `P_p(∂)` on Clifford-valued distributions and [BDKD05bb, Lemma 3.2] -/

variable (m) in
/-- **`A P_p(∂)`**, `P_p = ∑ₖ Pₖbₖ` acting from the right: `ℓ(A P_p(∂)) = ∑ₖ Pₖ(∂) ℓ(Abₖ)`. -/
def polyDerivRight {ι : Type*} [Fintype ι] (P : ι → EuclideanPoint m → ℝ)
    (b : ι → EuclideanCliffordAlgebra m) (p : ℕ)
    (A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ) :=
  ∑ k, polyDerivOp (EuclideanSpace ℝ (Fin m)) (P k ∘ euclideanSpaceEquiv m) p
    (A (ℓ ∘ₗ LinearMap.mulRight ℝ (b k)))

variable (m) in
/-- **`P_p(∂)A`**, `P_p = ∑ₖ Pₖbₖ` acting from the left: `ℓ(P_p(∂)A) = ∑ₖ Pₖ(∂) ℓ(bₖA)`, for
distributions valued in any real algebra. -/
def polyDerivLeft {ι : Type*} [Fintype ι] {𝔄 : Type*} [Ring 𝔄] [Algebra ℝ 𝔄]
    (P : ι → EuclideanPoint m → ℝ) (b : ι → 𝔄) (p : ℕ)
    (A : Module.Dual ℝ 𝔄 → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
    (ℓ : Module.Dual ℝ 𝔄) : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ) :=
  ∑ k, polyDerivOp (EuclideanSpace ℝ (Fin m)) (P k ∘ euclideanSpaceEquiv m) p
    (A (ℓ ∘ₗ LinearMap.mulLeft ℝ (b k)))

/-- `T*_{s,0} = ℓ(1) T*_s`: the family of `P₀ = 1` is [BDeS04b]'s `T*_s`. -/
theorem sphericalTStarDual_one (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (s : ℂ) : sphericalTStarDual m 0 onePoly oneCoeff ℓ s =
      (ℓ 1 : ℂ) • tStar (EuclideanSpace ℝ (Fin m)) s := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  show solidHarmonicTStar _ (weightT onePoly oneCoeff ℓ ∘ euclideanSpaceEquiv m) 0 s = _
  rw [(isCliffordMonogenicHomogeneous_one.isSolidHarmonic_weightT linearIndependent_oneCoeff
    ℓ).solidHarmonicTStar_of_zero]
  simp [weightT, onePoly, oneCoeff]

namespace IsCliffordMonogenicHomogeneous

variable {ι : Type*} [Fintype ι] {p : ℕ} {P : ι → EuclideanPoint m → ℝ}
  {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
  (hb : LinearIndependent ℝ b)
include hP hb

/-- `T*_{s,ℓ(P_p)} = ∑ₖ ℓ(bₖ) T*_{s,Pₖ}`. -/
theorem sphericalTStarDual_eq_sum (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (s : ℂ) : sphericalTStarDual m p P b ℓ s =
      ∑ k, (ℓ (b k) : ℂ) • sphericalTStarCoord m p P k s := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  refine solidHarmonicTStar_sum Finset.univ (fun k => hP.isSolidHarmonic_coord hb k)
    (hP.isSolidHarmonic_weightT hb ℓ) (fun k => ℓ (b k)) (fun x => ?_) s
  simp only [Function.comp_apply, weightT, map_sum, map_smul, smul_eq_mul, mul_comm]

/-- **[BDKD05bb, Lemma 3.2, (3.12)]**: `T*_{λ+2p,0}P_p(∂) = (−2)ᵖ (−λ/2 − p)_p T*_{λ,p}` for every
complex `λ`, `(−λ/2 − p)_p = Γ(−λ/2)/Γ(−λ/2 − p)`. -/
theorem polyDerivRight_tStarZero (hm : 0 < m) (s : ℂ) :
    polyDerivRight m P b p (fun ℓ => sphericalTStarDual m 0 onePoly oneCoeff ℓ (s + 2 * p)) =
      fun ℓ => ((-2 : ℂ) ^ p * pochC (-s / 2 - p) p) • sphericalTStarDual m p P b ℓ s := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  funext ℓ
  simp only [polyDerivRight, sphericalTStarDual_one hm, polyDerivOp_smul]
  rw [hP.sphericalTStarDual_eq_sum hb hm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(hP.isSolidHarmonic_coord hb k).polyDerivOp_tStar, smul_smul, smul_smul,
    show -(s + 2 * (p : ℂ)) / 2 = -s / 2 - p by ring, show s + 2 * (p : ℂ) - 2 * p = s by ring]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply, one_mul]
  ring_nf

/-- `∑ₖ Pₖ T*_{t,ℓ(xbₖ)} = π^{−p}((t + m)/2 + 1)_p T*_{t,ℓ(xP_p)}`, every complex `t`. -/
theorem sum_solidMul_uStarZero (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (t : ℂ) :
    ∑ k, solidMul (EuclideanSpace ℝ (Fin m)) (P k ∘ euclideanSpaceEquiv m)
      (solidHarmonicTStar (EuclideanSpace ℝ (Fin m))
        (weightU onePoly oneCoeff (ℓ ∘ₗ LinearMap.mulRight ℝ (b k)) ∘ euclideanSpaceEquiv m) 1 t) =
      ((Real.pi : ℂ)⁻¹ ^ p * pochC ((t + m) / 2 + 1) p) •
        solidHarmonicTStar (EuclideanSpace ℝ (Fin m)) (weightU P b ℓ ∘ euclideanSpaceEquiv m)
          (p + 1) t := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have h1 := isCliffordMonogenicHomogeneous_one (m := m)
  have hw : ∀ k, IsSolidHarmonic 1
      (weightU onePoly oneCoeff (ℓ ∘ₗ LinearMap.mulRight ℝ (b k)) ∘ euclideanSpaceEquiv m) :=
    fun k => h1.isSolidHarmonic_weightU linearIndependent_oneCoeff _
  have hW := hP.isSolidHarmonic_weightU hb ℓ
  ext φ
  simp only [sum_apply, smul_apply, smul_eq_mul, solidMul_apply]
  refine eq_of_eqOn_real_Ioo
    (f := fun t => ∑ k, solidHarmonicTStar (EuclideanSpace ℝ (Fin m))
      (weightU onePoly oneCoeff (ℓ ∘ₗ LinearMap.mulRight ℝ (b k)) ∘ euclideanSpaceEquiv m) 1 t
        (schwartzMul (P k ∘ euclideanSpaceEquiv m) φ))
    (g := fun t => (Real.pi : ℂ)⁻¹ ^ p * pochC ((t + m) / 2 + 1) p *
      solidHarmonicTStar (EuclideanSpace ℝ (Fin m)) (weightU P b ℓ ∘ euclideanSpaceEquiv m) (p + 1)
        t φ)
    (Differentiable.fun_sum fun k _ => (hw k).differentiable_solidHarmonicTStar _)
    (((differentiable_pochC_comp (by fun_prop) p).const_mul _).mul
      (hW.differentiable_solidHarmonicTStar φ)) (a := 0) (b := 1) one_pos
    (fun x hx _ => ?_) t
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hx1 : -(finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ) - (1 : ℕ) < (x : ℂ).re := by
    simp only [Complex.ofReal_re, finrank_euclideanSpace_fin]; push_cast; linarith
  have hx2 : -(finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ) - ((p + 1 : ℕ) : ℝ) < (x : ℂ).re := by
    simp only [Complex.ofReal_re, finrank_euclideanSpace_fin]; push_cast
    have : (0 : ℝ) ≤ p := p.cast_nonneg
    linarith
  simp only
  simp_rw [(hw _).solidHarmonicTStar_apply_of_lt hx1]
  rw [hW.solidHarmonicTStar_apply_of_lt hx2]
  have hint : ∀ k, Integrable (fun y => (‖y‖ : ℂ) ^ (x : ℂ) *
      ((weightU onePoly oneCoeff (ℓ ∘ₗ LinearMap.mulRight ℝ (b k)) ∘ euclideanSpaceEquiv m) y : ℂ) *
        (schwartzMul (P k ∘ euclideanSpaceEquiv m) φ) y) := fun k => by
    obtain ⟨C, hC0, hC⟩ := (hw k).exists_abs_le
    refine integrable_cpow_norm_mul_of_bound (hw k).contDiff.continuous hC0 hC ?_ _
    simp only [Complex.ofReal_re, finrank_euclideanSpace_fin]; push_cast; linarith
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun k _ => hint k]
  have hpt : ∀ y, ∑ k, (‖y‖ : ℂ) ^ (x : ℂ) *
      ((weightU onePoly oneCoeff (ℓ ∘ₗ LinearMap.mulRight ℝ (b k)) ∘ euclideanSpaceEquiv m) y : ℂ) *
        (schwartzMul (P k ∘ euclideanSpaceEquiv m) φ) y =
      (‖y‖ : ℂ) ^ (x : ℂ) * ((weightU P b ℓ ∘ euclideanSpaceEquiv m) y : ℂ) * φ y := fun y => by
    simp only [schwartzMul_apply (hP.isSolidHarmonic_coord hb _).hasTemperateGrowth_ofReal,
      Function.comp_apply, weightU_eq_dual]
    simp only [onePoly, oneCoeff, one_smul, Finset.univ_unique, Finset.sum_singleton, mul_one,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply, Finset.mul_sum, map_sum,
      mul_smul_comm, map_smul, smul_eq_mul]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [hpt]
  have hN := pochC_mul_radialNormalizer (V := EuclideanSpace ℝ (Fin m)) ((x : ℂ) + 2) p
  simp only [finrank_euclideanSpace_fin] at hN
  rw [show ((x : ℂ) + 2 + m) / 2 = (x + m) / 2 + 1 by ring,
    show (x : ℂ) + 2 + 2 * p = x + 2 * ((p + 1 : ℕ) : ℂ) by push_cast; ring] at hN
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [show (x : ℂ) + 2 * ((1 : ℕ) : ℂ) = x + 2 by push_cast; ring]
  calc _ = (Real.pi : ℂ)⁻¹ ^ p * ((Real.pi : ℂ) ^ p * radialNormalizer (EuclideanSpace ℝ (Fin m))
        (x + 2)) * ∫ y, (‖y‖ : ℂ) ^ (x : ℂ) * ((weightU P b ℓ ∘ euclideanSpaceEquiv m) y : ℂ) *
          φ y := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hπ, one_pow, one_mul]
    _ = _ := by rw [← hN]; ring

/-- **[BDKD05bb, Lemma 3.2, (3.13)]**: `U*_{λ+2p,0}P_p(∂) = (−2)ᵖ (−(λ − 1)/2 − p)_p U*_{λ,p}` for
every complex `λ`, `(−(λ − 1)/2 − p)_p = Γ(−(λ − 1)/2)/Γ(−(λ − 1)/2 − p)`. -/
theorem polyDerivRight_uStarZero (hm : 0 < m) (s : ℂ) :
    polyDerivRight m P b p (fun ℓ => sphericalUStarCoord m 0 onePoly oneCoeff ℓ (s + 2 * p)) =
      fun ℓ => ((-2 : ℂ) ^ p * pochC (-(s - 1) / 2 - p) p) • sphericalUStarCoord m p P b ℓ s := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have h1 := isCliffordMonogenicHomogeneous_one (m := m)
  funext ℓ
  apply tempered_eq_of_fourier_eq
  simp only [polyDerivRight, FourierTransform.fourier_sum, fourier_polyDerivOp,
    FourierTransform.fourier_smul]
  have hU0 : ∀ k, 𝓕 (sphericalUStarCoord m 0 onePoly oneCoeff (ℓ ∘ₗ LinearMap.mulRight ℝ (b k))
      (s + 2 * p)) = (-Complex.I) • solidHarmonicTStar (EuclideanSpace ℝ (Fin m))
        (weightU onePoly oneCoeff (ℓ ∘ₗ LinearMap.mulRight ℝ (b k)) ∘ euclideanSpaceEquiv m) 1
          (-s - m - 2 * p - 1) := fun k => by
    rw [h1.fourier_sphericalUStarCoord linearIndependent_oneCoeff hm]
    simp only [pow_one, zero_add, CharP.cast_eq_zero, mul_zero, sub_zero]
    congr 2
    ring
  simp_rw [hU0, map_smul, ← Finset.smul_sum]
  rw [hP.sum_solidMul_uStarZero hb hm ℓ, hP.fourier_sphericalUStarCoord hb hm, smul_smul,
    smul_smul, smul_smul]
  rw [show (-s - (m : ℂ) - 2 * p - 1 + m) / 2 + 1 = -(s - 1) / 2 - p by ring,
    show -s - (m : ℂ) - 2 * p = -s - m - 2 * p - 1 + 1 by ring]
  congr 1
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h3 : (2 * (Real.pi : ℂ) * Complex.I) ^ p * ((Real.pi : ℂ)⁻¹) ^ p = (2 * Complex.I) ^ p := by
    rw [← mul_pow]; congr 1; field_simp
  have h2 : (-2 : ℂ) ^ p * (-Complex.I) ^ p = (2 * Complex.I) ^ p := by rw [← mul_pow]; ring_nf
  rw [pow_succ]
  linear_combination (-Complex.I * pochC (-(s - 1) / 2 - p) p) * h3 -
    (-Complex.I * pochC (-(s - 1) / 2 - p) p) * h2

end IsCliffordMonogenicHomogeneous

/-! ## [BDKD05bb, Lemma 3.3]: convolutions with `T*_{μ,0}`, `U*_{μ,0}` -/

/-- `F[T*_{μ,0}]` as a function: `π^{−μ/2}/Γ(−μ/2) |ξ|^{−μ−m} ℓ(1)` for `Re μ < 0`. -/
theorem isFunctionDist_fourier_tStarZero (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {s : ℂ} (hs : s.re < 0) :
    IsFunctionDist (𝓕 (sphericalTStarDual m 0 onePoly oneCoeff ℓ s))
      (fun ξ => radialNormalizer (EuclideanSpace ℝ (Fin m)) (-s - m) *
        ((‖ξ‖ : ℂ) ^ (-s - m) * (ℓ ((fun _ => 1 : EuclideanSpace ℝ (Fin m) →
          EuclideanCliffordAlgebra m) ξ) : ℂ))) := by
  have h := isCliffordMonogenicHomogeneous_one.isFunctionDist_fourier_tStar
    linearIndependent_oneCoeff hm ℓ (s := s) (by simpa using hs)
  refine h.congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [polyAt_one, pow_zero, one_mul, CharP.cast_eq_zero, mul_zero, sub_zero]

/-- `F[U*_{μ,0}]` as a function: `−i π^{(1−μ)/2}/Γ((1−μ)/2) |ξ|^{−μ−m−1} ℓ(ξ)` for `Re μ < 0`. -/
theorem isFunctionDist_fourier_uStarZero (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {s : ℂ} (hs : s.re < 0) :
    IsFunctionDist (𝓕 (sphericalUStarCoord m 0 onePoly oneCoeff ℓ s))
      (fun ξ => (-Complex.I * radialNormalizer (EuclideanSpace ℝ (Fin m)) (-s - m + 1)) *
        ((‖ξ‖ : ℂ) ^ (-s - m - 1) * (ℓ (vecAt m ξ) : ℂ))) := by
  have h := isCliffordMonogenicHomogeneous_one.isFunctionDist_fourier_uStar
    linearIndependent_oneCoeff hm ℓ (s := s) (by simpa using hs)
  refine h.congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [polyAt_one, mul_one, zero_add, pow_one, CharP.cast_eq_zero, mul_zero, sub_zero]

theorem continuous_dual_one (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Continuous fun _ : EuclideanSpace ℝ (Fin m) => ℓ (1 : EuclideanCliffordAlgebra m) :=
  continuous_const

theorem one_homogeneous (t : ℝ) (_ξ : EuclideanSpace ℝ (Fin m)) :
    (1 : EuclideanCliffordAlgebra m) = t ^ 0 • (1 : EuclideanCliffordAlgebra m) := by simp

namespace IsCliffordMonogenicHomogeneous

variable {ι : Type*} [Fintype ι] {p : ℕ} {P : ι → EuclideanPoint m → ℝ}
  {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
  (hb : LinearIndependent ℝ b)
include hP hb

/-- **[BDKD05bb, Lemma 3.3 (i)]**: `T*_{λ,p} ∗ T*_{μ,0} = c_m(λ, μ) T*_{λ+μ+m,p}`, a genuine
convolution for `Re λ < −p`, `Re μ < 0`, `Re(λ + μ) < −m − p`. -/
theorem isCliffordConvolution_tStar_tStarZero (hm : 0 < m) {s t : ℂ} (hs : s.re < -(p : ℝ))
    (ht : t.re < 0) (hst : (s + t).re < -(m : ℝ) - p) :
    IsCliffordConvolution m (fun ℓ => sphericalTStarDual m p P b ℓ s)
      (fun ℓ => sphericalTStarDual m 0 onePoly oneCoeff ℓ t)
      (fun ℓ => convConst (EuclideanSpace ℝ (Fin m)) s t •
        sphericalTStarDual m p P b ℓ (s + t + m)) := by
  refine isBasisConvolution_of_fourier (hP.continuous_dual_polyAt) continuous_dual_one
    hP.polyAt_smul one_homogeneous (fun ℓ => hP.isFunctionDist_fourier_tStar hb hm ℓ hs)
    (fun ℓ => isFunctionDist_fourier_tStarZero hm ℓ ht) (fun ℓ => ?_) hm ?_
  · rw [FourierTransform.fourier_smul]
    refine ((hP.isFunctionDist_fourier_tStar hb hm ℓ (s := s + t + m) (by
      simp only [Complex.add_re, Complex.natCast_re] at hst ⊢; linarith)).smul _).congr_ae
      (Eventually.of_forall fun ξ => ?_)
    have hz : Complex.Gamma (-(s + t + finrank ℝ (EuclideanSpace ℝ (Fin m))) / 2) ≠ 0 :=
      Gamma_neg_div_two_ne_zero (by simp only [Complex.add_re, Complex.natCast_re,
        finrank_euclideanSpace_fin] at hst ⊢; have : (0 : ℝ) ≤ p := p.cast_nonneg; linarith)
    have hc := convConst_mul_radialNormalizer hz
    simp only [finrank_euclideanSpace_fin] at hc
    simp only [mul_one]
    rw [show -(s + t + m) - (m : ℂ) - 2 * p = -s - m - 2 * p + (-t - m) by ring,
      show -(s + t + (m : ℂ)) - m = -(s + t + m) - m by ring]
    linear_combination ((-Complex.I) ^ p * ((‖ξ‖ : ℂ) ^ (-s - m - 2 * p + (-t - m)) *
      (ℓ (polyAt m P b ξ) : ℂ))) * hc
  · simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.natCast_re,
      Complex.mul_re] at hst ⊢
    norm_num
    linarith

/-- **[BDKD05bb, Lemma 3.3 (i)]**: `T*_{μ,0} ∗ T*_{λ,p} = c_m(λ, μ) T*_{λ+μ+m,p}`, genuine on the
same region. -/
theorem isCliffordConvolution_tStarZero_tStar (hm : 0 < m) {s t : ℂ} (hs : s.re < -(p : ℝ))
    (ht : t.re < 0) (hst : (s + t).re < -(m : ℝ) - p) :
    IsCliffordConvolution m (fun ℓ => sphericalTStarDual m 0 onePoly oneCoeff ℓ t)
      (fun ℓ => sphericalTStarDual m p P b ℓ s)
      (fun ℓ => convConst (EuclideanSpace ℝ (Fin m)) s t •
        sphericalTStarDual m p P b ℓ (s + t + m)) := by
  refine isBasisConvolution_of_fourier continuous_dual_one (hP.continuous_dual_polyAt)
    one_homogeneous hP.polyAt_smul (fun ℓ => isFunctionDist_fourier_tStarZero hm ℓ ht)
    (fun ℓ => hP.isFunctionDist_fourier_tStar hb hm ℓ hs) (fun ℓ => ?_) hm ?_
  · rw [FourierTransform.fourier_smul]
    refine ((hP.isFunctionDist_fourier_tStar hb hm ℓ (s := s + t + m) (by
      simp only [Complex.add_re, Complex.natCast_re] at hst ⊢; linarith)).smul _).congr_ae
      (Eventually.of_forall fun ξ => ?_)
    have hz : Complex.Gamma (-(s + t + finrank ℝ (EuclideanSpace ℝ (Fin m))) / 2) ≠ 0 :=
      Gamma_neg_div_two_ne_zero (by simp only [Complex.add_re, Complex.natCast_re,
        finrank_euclideanSpace_fin] at hst ⊢; have : (0 : ℝ) ≤ p := p.cast_nonneg; linarith)
    have hc := convConst_mul_radialNormalizer hz
    simp only [finrank_euclideanSpace_fin] at hc
    simp only [one_mul]
    rw [show -(s + t + m) - (m : ℂ) - 2 * p = -t - m + (-s - m - 2 * p) by ring,
      show -(s + t + (m : ℂ)) - m = -(s + t + m) - m by ring]
    linear_combination ((-Complex.I) ^ p * ((‖ξ‖ : ℂ) ^ (-t - m + (-s - m - 2 * p)) *
      (ℓ (polyAt m P b ξ) : ℂ))) * hc
  · simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.natCast_re,
      Complex.mul_re] at hst ⊢
    norm_num
    linarith

end IsCliffordMonogenicHomogeneous

theorem vecAt_homogeneous (t : ℝ) (ξ : EuclideanSpace ℝ (Fin m)) :
    vecAt m (t • ξ) = t ^ 1 • vecAt m ξ := by rw [pow_one]; exact vecAt_smul t ξ

/-- `ξ² = −|ξ|²`. -/
theorem vecAt_mul_vecAt (ξ : EuclideanSpace ℝ (Fin m)) :
    vecAt m ξ * vecAt m ξ = -(‖ξ‖ ^ 2) • (1 : EuclideanCliffordAlgebra m) := by
  rw [vecAt, ι_mul_ι_self_eq_neg_sq_euclideanNorm, euclideanNorm_euclideanSpaceEquiv]

namespace IsCliffordMonogenicHomogeneous

variable {ι : Type*} [Fintype ι] {p : ℕ} {P : ι → EuclideanPoint m → ℝ}
  {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
  (hb : LinearIndependent ℝ b)
include hP hb

/-- **[BDKD05bb, Lemma 3.3 (ii)]**: `T*_{λ,p} ∗ U*_{μ,0} = c_m(λ, μ − 1) V*_{λ+μ+m,p}`, a genuine
convolution for `Re λ < −p`, `Re μ < 0`, `Re(λ + μ) < −m − p`. -/
theorem isCliffordConvolution_tStar_uStarZero (hm : 0 < m) {s t : ℂ} (hs : s.re < -(p : ℝ))
    (ht : t.re < 0) (hst : (s + t).re < -(m : ℝ) - p) :
    IsCliffordConvolution m (fun ℓ => sphericalTStarDual m p P b ℓ s)
      (fun ℓ => sphericalUStarCoord m 0 onePoly oneCoeff ℓ t)
      (fun ℓ => convConst (EuclideanSpace ℝ (Fin m)) s (t - 1) •
        sphericalVStarCoord m p P b ℓ (s + t + m)) := by
  refine isBasisConvolution_of_fourier (hP.continuous_dual_polyAt) continuous_dual_vecAt
    hP.polyAt_smul vecAt_homogeneous (fun ℓ => hP.isFunctionDist_fourier_tStar hb hm ℓ hs)
    (fun ℓ => isFunctionDist_fourier_uStarZero hm ℓ ht) (fun ℓ => ?_) hm ?_
  · rw [FourierTransform.fourier_smul]
    refine ((hP.isFunctionDist_fourier_vStar hb hm ℓ (s := s + t + m) (by
      simp only [Complex.add_re, Complex.natCast_re] at hst ⊢; linarith)).smul _).congr_ae
      (Eventually.of_forall fun ξ => ?_)
    have hz : Complex.Gamma (-(s + (t - 1) + finrank ℝ (EuclideanSpace ℝ (Fin m))) / 2) ≠ 0 :=
      Gamma_neg_div_two_ne_zero (by simp only [Complex.add_re, Complex.sub_re, Complex.one_re,
        Complex.natCast_re, finrank_euclideanSpace_fin] at hst ⊢; have : (0 : ℝ) ≤ p := p.cast_nonneg; linarith)
    have hc := convConst_mul_radialNormalizer hz
    simp only [finrank_euclideanSpace_fin] at hc
    rw [show -(s + t + m) - (m : ℂ) - 2 * p - 1 = -s - m - 2 * p + (-t - m - 1) by ring,
      show -(s + t + (m : ℂ)) - m + 1 = -(s + (t - 1) + m) - m by ring,
      show -t - (m : ℂ) + 1 = -(t - 1) - m by ring, pow_succ]
    linear_combination ((-Complex.I) ^ p * (-Complex.I) * ((‖ξ‖ : ℂ) ^ (-s - m - 2 * p +
      (-t - m - 1)) * (ℓ (polyAt m P b ξ * vecAt m ξ) : ℂ))) * hc
  · simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.natCast_re,
      Complex.mul_re, Complex.one_re] at hst ⊢
    norm_num
    linarith

/-- **[BDKD05bb, Lemma 3.3 (ii)]**: `U*_{μ,0} ∗ T*_{λ,p} = c_m(λ, μ − 1) U*_{λ+μ+m,p}`, genuine on
the same region. -/
theorem isCliffordConvolution_uStarZero_tStar (hm : 0 < m) {s t : ℂ} (hs : s.re < -(p : ℝ))
    (ht : t.re < 0) (hst : (s + t).re < -(m : ℝ) - p) :
    IsCliffordConvolution m (fun ℓ => sphericalUStarCoord m 0 onePoly oneCoeff ℓ t)
      (fun ℓ => sphericalTStarDual m p P b ℓ s)
      (fun ℓ => convConst (EuclideanSpace ℝ (Fin m)) s (t - 1) •
        sphericalUStarCoord m p P b ℓ (s + t + m)) := by
  refine isBasisConvolution_of_fourier continuous_dual_vecAt (hP.continuous_dual_polyAt)
    vecAt_homogeneous hP.polyAt_smul (fun ℓ => isFunctionDist_fourier_uStarZero hm ℓ ht)
    (fun ℓ => hP.isFunctionDist_fourier_tStar hb hm ℓ hs) (fun ℓ => ?_) hm ?_
  · rw [FourierTransform.fourier_smul]
    refine ((hP.isFunctionDist_fourier_uStar hb hm ℓ (s := s + t + m) (by
      simp only [Complex.add_re, Complex.natCast_re] at hst ⊢; linarith)).smul _).congr_ae
      (Eventually.of_forall fun ξ => ?_)
    have hz : Complex.Gamma (-(s + (t - 1) + finrank ℝ (EuclideanSpace ℝ (Fin m))) / 2) ≠ 0 :=
      Gamma_neg_div_two_ne_zero (by simp only [Complex.add_re, Complex.sub_re, Complex.one_re,
        Complex.natCast_re, finrank_euclideanSpace_fin] at hst ⊢; have : (0 : ℝ) ≤ p := p.cast_nonneg; linarith)
    have hc := convConst_mul_radialNormalizer hz
    simp only [finrank_euclideanSpace_fin] at hc
    rw [show -(s + t + m) - (m : ℂ) - 2 * p - 1 = -t - m - 1 + (-s - m - 2 * p) by ring,
      show -(s + t + (m : ℂ)) - m + 1 = -(s + (t - 1) + m) - m by ring,
      show -t - (m : ℂ) + 1 = -(t - 1) - m by ring, pow_succ]
    linear_combination ((-Complex.I) ^ p * (-Complex.I) * ((‖ξ‖ : ℂ) ^ (-t - m - 1 +
      (-s - m - 2 * p)) * (ℓ (vecAt m ξ * polyAt m P b ξ) : ℂ))) * hc
  · simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.natCast_re,
      Complex.mul_re, Complex.one_re] at hst ⊢
    norm_num
    linarith

/-- **[BDKD05bb, Lemma 3.3 (iii)]**: `U*_{λ,p} ∗ T*_{μ,0} = c_m(λ − 1, μ) U*_{λ+μ+m,p}`, a genuine
convolution for `Re λ < −p`, `Re μ < 0`, `Re(λ + μ) < −m − p`. -/
theorem isCliffordConvolution_uStar_tStarZero (hm : 0 < m) {s t : ℂ} (hs : s.re < -(p : ℝ))
    (ht : t.re < 0) (hst : (s + t).re < -(m : ℝ) - p) :
    IsCliffordConvolution m (fun ℓ => sphericalUStarCoord m p P b ℓ s)
      (fun ℓ => sphericalTStarDual m 0 onePoly oneCoeff ℓ t)
      (fun ℓ => convConst (EuclideanSpace ℝ (Fin m)) (s - 1) t •
        sphericalUStarCoord m p P b ℓ (s + t + m)) := by
  refine isBasisConvolution_of_fourier (hP.continuous_dual_vecAt_mul_polyAt hb)
    continuous_dual_one hP.vecAt_mul_polyAt_smul one_homogeneous
    (fun ℓ => hP.isFunctionDist_fourier_uStar hb hm ℓ hs)
    (fun ℓ => isFunctionDist_fourier_tStarZero hm ℓ ht) (fun ℓ => ?_) hm ?_
  · rw [FourierTransform.fourier_smul]
    refine ((hP.isFunctionDist_fourier_uStar hb hm ℓ (s := s + t + m) (by
      simp only [Complex.add_re, Complex.natCast_re] at hst ⊢; linarith)).smul _).congr_ae
      (Eventually.of_forall fun ξ => ?_)
    have hz : Complex.Gamma (-(s - 1 + t + finrank ℝ (EuclideanSpace ℝ (Fin m))) / 2) ≠ 0 :=
      Gamma_neg_div_two_ne_zero (by simp only [Complex.add_re, Complex.sub_re, Complex.one_re,
        Complex.natCast_re, finrank_euclideanSpace_fin] at hst ⊢; have : (0 : ℝ) ≤ p := p.cast_nonneg; linarith)
    have hc := convConst_mul_radialNormalizer hz
    simp only [finrank_euclideanSpace_fin] at hc
    simp only [mul_one]
    rw [show -(s + t + m) - (m : ℂ) - 2 * p - 1 = -s - m - 2 * p - 1 + (-t - m) by ring,
      show -(s + t + (m : ℂ)) - m + 1 = -(s - 1 + t + m) - m by ring,
      show -s - (m : ℂ) + 1 = -(s - 1) - m by ring]
    linear_combination ((-Complex.I) ^ (p + 1) * ((‖ξ‖ : ℂ) ^ (-s - m - 2 * p - 1 +
      (-t - m)) * (ℓ (vecAt m ξ * polyAt m P b ξ) : ℂ))) * hc
  · simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.natCast_re,
      Complex.mul_re, Complex.one_re] at hst ⊢
    norm_num
    linarith

/-- **[BDKD05bb, Lemma 3.3 (iii)]**: `T*_{μ,0} ∗ U*_{λ,p} = c_m(λ − 1, μ) U*_{λ+μ+m,p}`, genuine on
the same region. -/
theorem isCliffordConvolution_tStarZero_uStar (hm : 0 < m) {s t : ℂ} (hs : s.re < -(p : ℝ))
    (ht : t.re < 0) (hst : (s + t).re < -(m : ℝ) - p) :
    IsCliffordConvolution m (fun ℓ => sphericalTStarDual m 0 onePoly oneCoeff ℓ t)
      (fun ℓ => sphericalUStarCoord m p P b ℓ s)
      (fun ℓ => convConst (EuclideanSpace ℝ (Fin m)) (s - 1) t •
        sphericalUStarCoord m p P b ℓ (s + t + m)) := by
  refine isBasisConvolution_of_fourier continuous_dual_one
    (hP.continuous_dual_vecAt_mul_polyAt hb) one_homogeneous hP.vecAt_mul_polyAt_smul
    (fun ℓ => isFunctionDist_fourier_tStarZero hm ℓ ht)
    (fun ℓ => hP.isFunctionDist_fourier_uStar hb hm ℓ hs) (fun ℓ => ?_) hm ?_
  · rw [FourierTransform.fourier_smul]
    refine ((hP.isFunctionDist_fourier_uStar hb hm ℓ (s := s + t + m) (by
      simp only [Complex.add_re, Complex.natCast_re] at hst ⊢; linarith)).smul _).congr_ae
      (Eventually.of_forall fun ξ => ?_)
    have hz : Complex.Gamma (-(s - 1 + t + finrank ℝ (EuclideanSpace ℝ (Fin m))) / 2) ≠ 0 :=
      Gamma_neg_div_two_ne_zero (by simp only [Complex.add_re, Complex.sub_re, Complex.one_re,
        Complex.natCast_re, finrank_euclideanSpace_fin] at hst ⊢; have : (0 : ℝ) ≤ p := p.cast_nonneg; linarith)
    have hc := convConst_mul_radialNormalizer hz
    simp only [finrank_euclideanSpace_fin] at hc
    simp only [one_mul]
    rw [show -(s + t + m) - (m : ℂ) - 2 * p - 1 = -t - m + (-s - m - 2 * p - 1) by ring,
      show -(s + t + (m : ℂ)) - m + 1 = -(s - 1 + t + m) - m by ring,
      show -s - (m : ℂ) + 1 = -(s - 1) - m by ring]
    linear_combination ((-Complex.I) ^ (p + 1) * ((‖ξ‖ : ℂ) ^ (-t - m +
      (-s - m - 2 * p - 1)) * (ℓ (vecAt m ξ * polyAt m P b ξ) : ℂ))) * hc
  · simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.natCast_re,
      Complex.mul_re, Complex.one_re] at hst ⊢
    norm_num
    linarith

/-- **[BDKD05bb, Lemma 3.3 (iv)]**: `U*_{μ,0} ∗ U*_{λ,p} = −2π/(λ + μ + m) c_m(λ − 1, μ − 1)
T*_{λ+μ+m,p}`, a genuine convolution for `Re λ < −p`, `Re μ < 0`, `Re(λ + μ) < −m − p`. -/
theorem isCliffordConvolution_uStarZero_uStar (hm : 0 < m) {s t : ℂ} (hs : s.re < -(p : ℝ))
    (ht : t.re < 0) (hst : (s + t).re < -(m : ℝ) - p) :
    IsCliffordConvolution m (fun ℓ => sphericalUStarCoord m 0 onePoly oneCoeff ℓ t)
      (fun ℓ => sphericalUStarCoord m p P b ℓ s)
      (fun ℓ => (-2 * Real.pi / (s + t + m) *
        convConst (EuclideanSpace ℝ (Fin m)) (s - 1) (t - 1)) •
          sphericalTStarDual m p P b ℓ (s + t + m)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  refine isBasisConvolution_of_fourier continuous_dual_vecAt
    (hP.continuous_dual_vecAt_mul_polyAt hb) vecAt_homogeneous hP.vecAt_mul_polyAt_smul
    (fun ℓ => isFunctionDist_fourier_uStarZero hm ℓ ht)
    (fun ℓ => hP.isFunctionDist_fourier_uStar hb hm ℓ hs) (fun ℓ => ?_) hm ?_
  · rw [FourierTransform.fourier_smul]
    refine ((hP.isFunctionDist_fourier_tStar hb hm ℓ (s := s + t + m) (by
      simp only [Complex.add_re, Complex.natCast_re] at hst ⊢; linarith)).smul _).congr_ae ?_
    filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with ξ hξ
    have hz : Complex.Gamma (-(s + t + finrank ℝ (EuclideanSpace ℝ (Fin m))) / 2) ≠ 0 :=
      Gamma_neg_div_two_ne_zero (by simp only [Complex.add_re, Complex.natCast_re,
        finrank_euclideanSpace_fin] at hst ⊢; have : (0 : ℝ) ≤ p := p.cast_nonneg; linarith)
    have hne : s + t + (finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℂ) ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.natCast_re, finrank_euclideanSpace_fin,
        Complex.zero_re] at this hst
      have : (0 : ℝ) ≤ p := p.cast_nonneg; linarith
    have hc := convConstUU_mul_radialNormalizer (α := s) (β := t) hz
    rw [convConstUU_eq s t hne] at hc
    simp only [finrank_euclideanSpace_fin] at hc
    rw [show vecAt m ξ * (vecAt m ξ * polyAt m P b ξ) = (vecAt m ξ * vecAt m ξ) * polyAt m P b ξ
      from (mul_assoc _ _ _).symm, vecAt_mul_vecAt, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
    push_cast
    rw [show (‖ξ‖ : ℂ) ^ (-t - m - 1 + (-s - m - 2 * p - 1)) * (-(‖ξ‖ : ℂ) ^ 2 *
        (ℓ (polyAt m P b ξ) : ℂ)) = -(((‖ξ‖ : ℂ) ^ (-t - m - 1 + (-s - m - 2 * p - 1)) *
          (‖ξ‖ : ℂ) ^ 2) * (ℓ (polyAt m P b ξ) : ℂ)) by ring,
      cpow_norm_mul_sq hξ, show -t - (m : ℂ) - 1 + (-s - m - 2 * p - 1) + 2 =
        -(s + t + m) - m - 2 * p by ring, show -(s + t + (m : ℂ)) - m = -(s + t + m) - m by ring,
      pow_succ]
    have hI : (-Complex.I) * (-Complex.I) = -1 := by ring_nf; simp
    linear_combination ((-Complex.I) ^ p * ((‖ξ‖ : ℂ) ^ (-(s + t + m) - m - 2 * p) *
      (ℓ (polyAt m P b ξ) : ℂ))) * hc + ((-Complex.I) ^ p * radialNormalizer
        (EuclideanSpace ℝ (Fin m)) (-t - m + 1) * radialNormalizer (EuclideanSpace ℝ (Fin m))
          (-s - m + 1) * ((‖ξ‖ : ℂ) ^ (-(s + t + m) - m - 2 * p) *
            (ℓ (polyAt m P b ξ) : ℂ))) * hI
  · simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.natCast_re,
      Complex.mul_re, Complex.one_re] at hst ⊢
    norm_num
    linarith

end IsCliffordMonogenicHomogeneous

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
include hP

/-- **`W*_{λ,p}` as a function**: `π^{(λ+m)/2+p}/Γ((λ+m)/2+p) |ξ|^{λ−2} ℓ(ξP_p(ξ)ξ)` for
`Re λ > −m − p`. -/
theorem isFunctionDist_sphericalWStarCoord (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {s : ℂ} (hs : -(m : ℝ) - p < s.re) :
    IsFunctionDist (sphericalWStarCoord m p P ℓ s)
      (fun ξ => radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p) *
        ((‖ξ‖ : ℂ) ^ (s - 2) * (ℓ (vecAt m ξ * polyAt m P 𝐠 ξ * vecAt m ξ) : ℂ))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hH := (hP.isSolidHarmonic_harmonicPartW hm ℓ).isFunctionDist_solidHarmonicTStar
    (s := s - 2) (by
      simp only [finrank_euclideanSpace_fin, Complex.sub_re, Complex.re_ofNat]
      push_cast; linarith)
  have hT := (hP.isSolidHarmonic_weightT ℓ).isFunctionDist_solidHarmonicTStar
    (s := s) (by simp only [finrank_euclideanSpace_fin]; linarith)
  unfold sphericalWStarCoord
  refine ((hH.smul _).add (hT.smul _)).congr_ae ?_
  filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with ξ hξ
  have hN := pochC_mul_radialNormalizer (V := EuclideanSpace ℝ (Fin m)) (s + 2 * p) 1
  simp only [finrank_euclideanSpace_fin, pochC_one, pow_one, Nat.cast_one, mul_one] at hN
  have hsq := cpow_norm_mul_sq hξ (s - 2)
  rw [show s - 2 + 2 = s by ring] at hsq
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hmp : ((m : ℂ) + 2 * p) ≠ 0 := by
    have : (0 : ℝ) < (m : ℝ) + 2 * p := by
      have : (0 : ℝ) < m := by exact_mod_cast hm
      positivity
    exact_mod_cast this.ne'
  have hc1 : ((s + m) / 2 + p) / (Real.pi : ℂ) *
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p + 2) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p) := by
    rw [show (s + m) / 2 + (p : ℂ) = (s + 2 * p + m) / 2 by ring, div_mul_eq_mul_div, hN]
    field_simp
  simp only [Function.comp_apply, harmonicPartW, weightW, weightT, polyAt, vecAt,
    ← sq_euclideanNorm, euclideanNorm_euclideanSpaceEquiv]
  rw [show s - 2 + 2 * ((p + 2 : ℕ) : ℂ) = s + 2 * p + 2 by push_cast; ring, ← hsq]
  push_cast
  linear_combination ((‖ξ‖ : ℂ) ^ (s - 2) *
    ((ℓ (ιₘ ((euclideanSpaceEquiv m) ξ) * (∑ k, P k ((euclideanSpaceEquiv m) ξ) • 𝐠 k) *
      ιₘ ((euclideanSpaceEquiv m) ξ)) : ℂ) + -(((m : ℂ) - 2) / ((m : ℂ) + 2 * p)) *
        ((‖ξ‖ : ℂ) ^ 2 * (ℓ (∑ k, P k ((euclideanSpaceEquiv m) ξ) • 𝐠 k) : ℂ)))) * hc1

/-- **[BDKD05bb, Lemma 3.3 (iv)]**: `U*_{λ,p} ∗ U*_{μ,0} = 2π/((λ + μ + 2m + 2p)(λ + μ + m))
c_m(λ − 1, μ − 1) [(m − 2)T*_{λ+μ+m,p} + (λ + μ + m)W*_{λ+μ+m,p}]`, `λ + μ ≠ −2m − 2p`, a
genuine convolution for `Re λ < −p`, `Re μ < 0`, `Re(λ + μ) < −m − p`. -/
theorem isCliffordConvolution_uStar_uStarZero (hm : 0 < m) {s t : ℂ} (hs : s.re < -(p : ℝ))
    (ht : t.re < 0) (hst : (s + t).re < -(m : ℝ) - p) (h2 : s + t ≠ -2 * m - 2 * p) :
    IsCliffordConvolution m (fun ℓ => sphericalUStarCoord m p P 𝐠 ℓ s)
      (fun ℓ => sphericalUStarCoord m 0 onePoly oneCoeff ℓ t)
      (fun ℓ => (2 * Real.pi / ((s + t + 2 * m + 2 * p) * (s + t + m)) *
        convConst (EuclideanSpace ℝ (Fin m)) (s - 1) (t - 1)) •
          (((m : ℂ) - 2) • sphericalTStarDual m p P 𝐠 ℓ (s + t + m) +
            (s + t + m) • sphericalWStarCoord m p P ℓ (s + t + m))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hb := linearIndependent_euclideanCliffordGenerator (m := m)
  refine isBasisConvolution_of_fourier (hP.continuous_dual_vecAt_mul_polyAt hb)
    continuous_dual_vecAt hP.vecAt_mul_polyAt_smul vecAt_homogeneous
    (fun ℓ => hP.isFunctionDist_fourier_uStar hb hm ℓ hs)
    (fun ℓ => isFunctionDist_fourier_uStarZero hm ℓ ht) (fun ℓ => ?_) hm ?_
  · set c : ℂ := s + t + m with hc
    set K : ℂ := 2 * Real.pi / ((s + t + 2 * m + 2 * p) * (s + t + m)) *
      convConst (EuclideanSpace ℝ (Fin m)) (s - 1) (t - 1) with hK
    have hF : 𝓕 (K • (((m : ℂ) - 2) • sphericalTStarDual m p P 𝐠 ℓ c +
        c • sphericalWStarCoord m p P ℓ c)) =
        (K * ((-Complex.I) ^ p * (c + m + 2 * p))) •
          sphericalWStarCoord m p P ℓ (-c - m - 2 * p) := by
      rw [FourierTransform.fourier_smul, FourierTransform.fourier_add,
        FourierTransform.fourier_smul, FourierTransform.fourier_smul,
        hP.fourier_sphericalWStarCoord_mul hm ℓ c,
        IsCliffordMonogenicHomogeneous.fourier_sphericalTStarDual hP hb hm ℓ c]
      ext φ
      simp only [smul_apply, add_apply, sub_apply, smul_eq_mul]
      ring
    rw [hF]
    have hre : -(m : ℝ) - p < (-c - m - 2 * p).re := by
      simp only [hc, Complex.sub_re, Complex.neg_re, Complex.add_re, Complex.natCast_re,
        Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_im] at hst ⊢
      norm_num; linarith
    refine ((hP.isFunctionDist_sphericalWStarCoord hm ℓ hre).smul _).congr_ae
      (Eventually.of_forall fun ξ => ?_)
    have hz : Complex.Gamma (-(s + t + finrank ℝ (EuclideanSpace ℝ (Fin m))) / 2) ≠ 0 :=
      Gamma_neg_div_two_ne_zero (by simp only [Complex.add_re, Complex.natCast_re,
        finrank_euclideanSpace_fin] at hst ⊢; have : (0 : ℝ) ≤ p := p.cast_nonneg; linarith)
    have hne : s + t + (finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℂ) ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.natCast_re, finrank_euclideanSpace_fin,
        Complex.zero_re] at this hst
      have : (0 : ℝ) ≤ p := p.cast_nonneg; linarith
    have hcUU := convConstUU_mul_radialNormalizer (α := s) (β := t) hz
    rw [convConstUU_eq s t hne] at hcUU
    simp only [finrank_euclideanSpace_fin] at hcUU hne
    have h2' : s + t + 2 * m + 2 * p ≠ 0 := fun h => h2 (by linear_combination h)
    rw [show -c - (m : ℂ) - 2 * p + 2 * p = -(s + t + m) - m by rw [hc]; ring,
      show -c - (m : ℂ) - 2 * p - 2 = -s - m - 2 * p - 1 + (-t - m - 1) by rw [hc]; ring,
      show c + (m : ℂ) + 2 * p = s + t + 2 * m + 2 * p by rw [hc]; ring]
    have hI : (-Complex.I) * (-Complex.I) = -1 := by ring_nf; simp
    have hne' : s + t + (m : ℂ) ≠ 0 := hne
    have hK2 : K * (s + t + 2 * m + 2 * p) = 2 * Real.pi / (s + t + m) *
        convConst (EuclideanSpace ℝ (Fin m)) (s - 1) (t - 1) := by
      rw [hK]; field_simp
    have hC : K * ((-Complex.I) ^ p * (s + t + 2 * m + 2 * p)) *
        radialNormalizer (EuclideanSpace ℝ (Fin m)) (-(s + t + m) - m) =
        (-Complex.I) ^ (p + 1) * radialNormalizer (EuclideanSpace ℝ (Fin m)) (-s - m + 1) *
          (-Complex.I * radialNormalizer (EuclideanSpace ℝ (Fin m)) (-t - m + 1)) := by
      rw [show K * ((-Complex.I) ^ p * (s + t + 2 * m + 2 * p)) =
        (-Complex.I) ^ p * (K * (s + t + 2 * m + 2 * p)) by ring, hK2, pow_succ]
      linear_combination (-(-Complex.I) ^ p) * hcUU -
        ((-Complex.I) ^ p * radialNormalizer (EuclideanSpace ℝ (Fin m)) (-s - m + 1) *
          radialNormalizer (EuclideanSpace ℝ (Fin m)) (-t - m + 1)) * hI
    linear_combination ((‖ξ‖ : ℂ) ^ (-s - m - 2 * p - 1 + (-t - m - 1)) *
      (ℓ (vecAt m ξ * polyAt m P 𝐠 ξ * vecAt m ξ) : ℂ)) * hC
  · simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.natCast_re,
      Complex.mul_re, Complex.one_re] at hst ⊢
    norm_num
    linarith

end IsVectorMonogenicHomogeneous

/-! ## [BDKD05bb, Proposition 3.4]: convolutions of `T*_{λ,p}`, `U*_{μ,q}` -/

namespace IsCliffordMonogenicHomogeneous

variable {ι' : Type*} [Fintype ι'] {q : ℕ} {Q : ι' → EuclideanPoint m → ℝ}
  {b' : ι' → EuclideanCliffordAlgebra m} (hQ : IsCliffordMonogenicHomogeneous q Q b')
  (hb' : LinearIndependent ℝ b')
include hQ hb'

/-- **`F[A Q_q(∂)]` as a function**, for `F[ℓ(A)] = c T*_{s,ℓ(R)}` with `ℓ(R)` solid harmonics of
degree `d`: `(2πi)^q c N(s + 2d) |ξ|^s ℓ(R(ξ)Q_q(ξ))` for `Re s > −m − d − q`. -/
theorem isFunctionDist_fourier_polyDerivRight (hm : 0 < m)
    {A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)}
    {c s : ℂ} {d : ℕ} {R : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m}
    (hR : ∀ ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m),
      IsSolidHarmonic d (fun ξ => ℓ (R ξ)))
    (hA : ∀ ℓ, 𝓕 (A ℓ) = c • solidHarmonicTStar (EuclideanSpace ℝ (Fin m)) (fun ξ => ℓ (R ξ)) d s)
    (hs : -(m : ℝ) - d - q < s.re) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsFunctionDist (𝓕 (polyDerivRight m Q b' q A ℓ))
      (fun ξ => ((2 * Real.pi * Complex.I) ^ q * c *
        radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * d)) *
          ((‖ξ‖ : ℂ) ^ s * (ℓ (R ξ * polyAt m Q b' ξ) : ℂ))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  simp only [polyDerivRight, FourierTransform.fourier_sum, fourier_polyDerivOp, hA, map_smul]
  have hk : ∀ k, IsFunctionDist (((2 * Real.pi * Complex.I) ^ q) • c •
      solidMul (EuclideanSpace ℝ (Fin m)) (Q k ∘ euclideanSpaceEquiv m)
        (solidHarmonicTStar (EuclideanSpace ℝ (Fin m))
          (fun ξ => (ℓ ∘ₗ LinearMap.mulRight ℝ (b' k)) (R ξ)) d s))
      (fun ξ => (2 * Real.pi * Complex.I) ^ q * (c * (radialNormalizer
        (EuclideanSpace ℝ (Fin m)) (s + 2 * d) * ((‖ξ‖ : ℂ) ^ s *
          ((ℓ (R ξ * b' k) * Q k (euclideanSpaceEquiv m ξ) : ℝ) : ℂ))))) := fun k =>
    (((hR _).isFunctionDist_solidMul_solidHarmonicTStar (hQ.isSolidHarmonic_coord hb' k)
      (by simp only [finrank_euclideanSpace_fin]; linarith)).smul c).smul _
  refine (IsFunctionDist.sum Finset.univ fun k _ => hk k).congr_ae
    (Eventually.of_forall fun ξ => ?_)
  simp only [polyAt, Finset.mul_sum, map_sum, mul_smul_comm, map_smul, smul_eq_mul]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **`F[Q_q(∂)A]` as a function**, for `F[ℓ(A)] = c T*_{s,ℓ(R)}` with `ℓ(R)` solid harmonics of
degree `d`: `(2πi)^q c N(s + 2d) |ξ|^s ℓ(Q_q(ξ)R(ξ))` for `Re s > −m − d − q`. -/
theorem isFunctionDist_fourier_polyDerivLeft (hm : 0 < m)
    {A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)}
    {c s : ℂ} {d : ℕ} {R : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m}
    (hR : ∀ ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m),
      IsSolidHarmonic d (fun ξ => ℓ (R ξ)))
    (hA : ∀ ℓ, 𝓕 (A ℓ) = c • solidHarmonicTStar (EuclideanSpace ℝ (Fin m)) (fun ξ => ℓ (R ξ)) d s)
    (hs : -(m : ℝ) - d - q < s.re) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsFunctionDist (𝓕 (polyDerivLeft m Q b' q A ℓ))
      (fun ξ => ((2 * Real.pi * Complex.I) ^ q * c *
        radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * d)) *
          ((‖ξ‖ : ℂ) ^ s * (ℓ (polyAt m Q b' ξ * R ξ) : ℂ))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  simp only [polyDerivLeft, FourierTransform.fourier_sum, fourier_polyDerivOp, hA, map_smul]
  have hk : ∀ k, IsFunctionDist (((2 * Real.pi * Complex.I) ^ q) • c •
      solidMul (EuclideanSpace ℝ (Fin m)) (Q k ∘ euclideanSpaceEquiv m)
        (solidHarmonicTStar (EuclideanSpace ℝ (Fin m))
          (fun ξ => (ℓ ∘ₗ LinearMap.mulLeft ℝ (b' k)) (R ξ)) d s))
      (fun ξ => (2 * Real.pi * Complex.I) ^ q * (c * (radialNormalizer
        (EuclideanSpace ℝ (Fin m)) (s + 2 * d) * ((‖ξ‖ : ℂ) ^ s *
          ((ℓ (b' k * R ξ) * Q k (euclideanSpaceEquiv m ξ) : ℝ) : ℂ))))) := fun k =>
    (((hR _).isFunctionDist_solidMul_solidHarmonicTStar (hQ.isSolidHarmonic_coord hb' k)
      (by simp only [finrank_euclideanSpace_fin]; linarith)).smul c).smul _
  refine (IsFunctionDist.sum Finset.univ fun k _ => hk k).congr_ae
    (Eventually.of_forall fun ξ => ?_)
  simp only [polyAt, Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, smul_eq_mul]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end IsCliffordMonogenicHomogeneous

namespace IsCliffordMonogenicHomogeneous

variable {ι : Type*} [Fintype ι] {p : ℕ} {P : ι → EuclideanPoint m → ℝ}
  {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
  (hb : LinearIndependent ℝ b)
include hP hb

/-- `F[T*_{c,p}]` as `(−i)ᵖ T*_{−c−m−2p,ℓ(P_p)}`, in the form of
`isFunctionDist_fourier_polyDerivRight`. -/
theorem fourier_tStar_eq (hm : 0 < m) (c : ℂ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    𝓕 (sphericalTStarDual m p P b ℓ c) = ((-Complex.I) ^ p) •
      solidHarmonicTStar (EuclideanSpace ℝ (Fin m)) (fun ξ => ℓ (polyAt m P b ξ)) p
        (-c - m - 2 * p) :=
  hP.fourier_sphericalTStarDual hb hm ℓ c

/-- `F[U*_{c,p}]` as `(−i)^{p+1} T*_{−c−m−2p−1,ℓ(ξP_p)}`. -/
theorem fourier_uStar_eq (hm : 0 < m) (c : ℂ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    𝓕 (sphericalUStarCoord m p P b ℓ c) = ((-Complex.I) ^ (p + 1)) •
      solidHarmonicTStar (EuclideanSpace ℝ (Fin m)) (fun ξ => ℓ (vecAt m ξ * polyAt m P b ξ))
        (p + 1) (-c - m - 2 * p - 1) := by
  have hw : (weightU P b ℓ ∘ euclideanSpaceEquiv m) = fun ξ => ℓ (vecAt m ξ * polyAt m P b ξ) := by
    funext ξ; simp only [Function.comp_apply, weightU_eq_dual, vecAt, polyAt]
  rw [hP.fourier_sphericalUStarCoord hb hm]
  show _ • solidHarmonicTStar _ (weightU P b ℓ ∘ euclideanSpaceEquiv m) (p + 1) _ = _
  rw [hw]

/-- `F[V*_{c,p}]` as `(−i)^{p+1} T*_{−c−m−2p−1,ℓ(P_pξ)}`. -/
theorem fourier_vStar_eq (hm : 0 < m) (c : ℂ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    𝓕 (sphericalVStarCoord m p P b ℓ c) = ((-Complex.I) ^ (p + 1)) •
      solidHarmonicTStar (EuclideanSpace ℝ (Fin m)) (fun ξ => ℓ (polyAt m P b ξ * vecAt m ξ))
        (p + 1) (-c - m - 2 * p - 1) := by
  have hw : (weightV P b ℓ ∘ euclideanSpaceEquiv m) = fun ξ => ℓ (polyAt m P b ξ * vecAt m ξ) := by
    funext ξ; simp only [Function.comp_apply, weightV_eq_dual, vecAt, polyAt]
  rw [hP.fourier_sphericalVStarCoord hb hm]
  show _ • solidHarmonicTStar _ (weightV P b ℓ ∘ euclideanSpaceEquiv m) (p + 1) _ = _
  rw [hw]

theorem isSolidHarmonic_polyAt (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsSolidHarmonic p (fun ξ => ℓ (polyAt m P b ξ)) :=
  hP.isSolidHarmonic_weightT hb ℓ

theorem isSolidHarmonic_vecAt_mul_polyAt (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsSolidHarmonic (p + 1) (fun ξ => ℓ (vecAt m ξ * polyAt m P b ξ)) := by
  have h := hP.isSolidHarmonic_weightU hb ℓ
  convert h using 1
  funext ξ; simp only [Function.comp_apply, weightU_eq_dual, vecAt, polyAt]

theorem isSolidHarmonic_polyAt_mul_vecAt (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsSolidHarmonic (p + 1) (fun ξ => ℓ (polyAt m P b ξ * vecAt m ξ)) := by
  have h := hP.isSolidHarmonic_weightV hb ℓ
  convert h using 1
  funext ξ; simp only [Function.comp_apply, weightV_eq_dual, vecAt, polyAt]

variable {ι' : Type*} [Fintype ι'] {q : ℕ} {Q : ι' → EuclideanPoint m → ℝ}
  {b' : ι' → EuclideanCliffordAlgebra m} (hQ : IsCliffordMonogenicHomogeneous q Q b')
  (hb' : LinearIndependent ℝ b')
include hQ hb'

/-- **The symbol of `c_{m,q}(λ, μ)T*_{λ+μ+m+2q,p}P_q(∂)`**: `F[T*_{λ,p}]F[T*_{μ,q}]`, the function
`(−i)ᵖN(−λ − m)(−i)^qN(−μ − m)|ξ|^{−λ−μ−2m−2p−2q}ℓ(P_p(ξ)P_q(ξ))`, for `λ + μ ≠ −m − 2q + 2l`,
`Re(λ + μ) < −m − p − q`. -/
theorem isFunctionDist_fourier_convConstPow_polyDerivRight (hm : 0 < m) {s t : ℂ}
    (hst : (s + t).re < -(m : ℝ) - p - q) (hpole : ∀ l : ℕ, s + t ≠ -m - 2 * q + 2 * l)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsFunctionDist (𝓕 (convConstPow m q s t •
        polyDerivRight m Q b' q (fun ℓ => sphericalTStarDual m p P b ℓ (s + t + m + 2 * q)) ℓ))
      (fun ξ => (-Complex.I) ^ p * radialNormalizer (EuclideanSpace ℝ (Fin m)) (-s - m) *
        ((-Complex.I) ^ q * radialNormalizer (EuclideanSpace ℝ (Fin m)) (-t - m)) *
        ((‖ξ‖ : ℂ) ^ (-s - m - 2 * p + (-t - m - 2 * q)) *
          (ℓ (polyAt m P b ξ * polyAt m Q b' ξ) : ℂ))) := by
  rw [FourierTransform.fourier_smul]
  refine ((hQ.isFunctionDist_fourier_polyDerivRight hb' hm (hP.isSolidHarmonic_polyAt hb)
    (hP.fourier_tStar_eq hb hm (s + t + m + 2 * q)) (by
      have := hst
      norm_num at this ⊢
      linarith) ℓ).smul _).congr_ae
    (Eventually.of_forall fun ξ => ?_)
  have hc := convConstPow_mul_radialNormalizer (m := m) q (Gamma_convConstPow_ne_zero hpole)
  rw [show -(s + t + m + 2 * q) - (m : ℂ) - 2 * p + 2 * p = -(s + t + m + 2 * q) - m by ring,
    show -(s + t + m + 2 * q) - (m : ℂ) - 2 * p = -s - m - 2 * p + (-t - m - 2 * q) by ring]
  linear_combination ((-Complex.I) ^ p * ((‖ξ‖ : ℂ) ^ (-s - m - 2 * p + (-t - m - 2 * q)) *
    (ℓ (polyAt m P b ξ * polyAt m Q b' ξ) : ℂ))) * hc

/-- **[BDKD05bb, Proposition 3.4 (i)]**: `T*_{λ,p} ∗ T*_{μ,q} = c_{m,q}(λ, μ) T*_{λ+μ+m+2q,p}
P_q(∂)` for `λ + μ ≠ −m − 2q + 2l`, a genuine convolution for `Re λ < −p`, `Re μ < −q`,
`Re(λ + μ) < −m − p − q`. -/
theorem isCliffordConvolution_tStar_tStar (hm : 0 < m) {s t : ℂ} (hs : s.re < -(p : ℝ))
    (ht : t.re < -(q : ℝ)) (hst : (s + t).re < -(m : ℝ) - p - q)
    (hpole : ∀ l : ℕ, s + t ≠ -m - 2 * q + 2 * l) :
    IsCliffordConvolution m (fun ℓ => sphericalTStarDual m p P b ℓ s)
      (fun ℓ => sphericalTStarDual m q Q b' ℓ t)
      (fun ℓ => convConstPow m q s t •
        polyDerivRight m Q b' q (fun ℓ => sphericalTStarDual m p P b ℓ (s + t + m + 2 * q)) ℓ) := by
  refine isBasisConvolution_of_fourier (hP.continuous_dual_polyAt) (hQ.continuous_dual_polyAt)
    hP.polyAt_smul hQ.polyAt_smul (fun ℓ => hP.isFunctionDist_fourier_tStar hb hm ℓ hs)
    (fun ℓ => hQ.isFunctionDist_fourier_tStar hb' hm ℓ ht)
    (hP.isFunctionDist_fourier_convConstPow_polyDerivRight hb hQ hb' hm hst hpole) hm ?_
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.natCast_re,
    Complex.mul_re] at hst ⊢
  norm_num
  linarith

/-- **[BDKD05bb, Proposition 3.4 (i)]**, second form: `T*_{λ,p} ∗ T*_{μ,q} = c_{m,p}(λ, μ)
P_p(∂)T*_{λ+μ+m+2p,q}` for `λ + μ ≠ −m − 2p + 2l`, a genuine convolution for `Re λ < −p`,
`Re μ < −q`, `Re(λ + μ) < −m − p − q`. -/
theorem isCliffordConvolution_tStar_tStar' (hm : 0 < m) {s t : ℂ} (hs : s.re < -(p : ℝ))
    (ht : t.re < -(q : ℝ)) (hst : (s + t).re < -(m : ℝ) - p - q)
    (hpole : ∀ l : ℕ, s + t ≠ -m - 2 * p + 2 * l) :
    IsCliffordConvolution m (fun ℓ => sphericalTStarDual m p P b ℓ s)
      (fun ℓ => sphericalTStarDual m q Q b' ℓ t)
      (fun ℓ => convConstPow m p s t •
        polyDerivLeft m P b p (fun ℓ => sphericalTStarDual m q Q b' ℓ (s + t + m + 2 * p)) ℓ) := by
  refine isBasisConvolution_of_fourier (hP.continuous_dual_polyAt) (hQ.continuous_dual_polyAt)
    hP.polyAt_smul hQ.polyAt_smul (fun ℓ => hP.isFunctionDist_fourier_tStar hb hm ℓ hs)
    (fun ℓ => hQ.isFunctionDist_fourier_tStar hb' hm ℓ ht) (fun ℓ => ?_) hm ?_
  · rw [FourierTransform.fourier_smul]
    refine ((hP.isFunctionDist_fourier_polyDerivLeft hb hm (hQ.isSolidHarmonic_polyAt hb')
      (hQ.fourier_tStar_eq hb' hm (s + t + m + 2 * p)) (by
        have := hst
        norm_num at this ⊢
        linarith) ℓ).smul _).congr_ae
      (Eventually.of_forall fun ξ => ?_)
    have hc := convConstPow_mul_radialNormalizer (m := m) p (Gamma_convConstPow_ne_zero hpole)
    rw [show -(s + t + m + 2 * p) - (m : ℂ) - 2 * q + 2 * q = -(s + t + m + 2 * p) - m by ring,
      show -(s + t + m + 2 * p) - (m : ℂ) - 2 * q = -s - m - 2 * p + (-t - m - 2 * q) by ring]
    linear_combination ((-Complex.I) ^ q * ((‖ξ‖ : ℂ) ^ (-s - m - 2 * p + (-t - m - 2 * q)) *
      (ℓ (polyAt m P b ξ * polyAt m Q b' ξ) : ℂ))) * hc
  · simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.natCast_re,
      Complex.mul_re] at hst ⊢
    norm_num
    linarith

/-- **[BDKD05bb, Proposition 3.4 (ii)]**: `U*_{λ,p} ∗ T*_{μ,q} = c_{m,q}(λ − 1, μ)
U*_{λ+μ+m+2q,p}P_q(∂)` for `λ + μ ≠ −m − 2q + 2l + 1`, a genuine convolution for `Re λ < −p`,
`Re μ < −q`, `Re(λ + μ) < −m − p − q`. -/
theorem isCliffordConvolution_uStar_tStar (hm : 0 < m) {s t : ℂ} (hs : s.re < -(p : ℝ))
    (ht : t.re < -(q : ℝ)) (hst : (s + t).re < -(m : ℝ) - p - q)
    (hpole : ∀ l : ℕ, s + t ≠ -m - 2 * q + 2 * l + 1) :
    IsCliffordConvolution m (fun ℓ => sphericalUStarCoord m p P b ℓ s)
      (fun ℓ => sphericalTStarDual m q Q b' ℓ t)
      (fun ℓ => convConstPow m q (s - 1) t •
        polyDerivRight m Q b' q (fun ℓ => sphericalUStarCoord m p P b ℓ (s + t + m + 2 * q)) ℓ) := by
  refine isBasisConvolution_of_fourier (hP.continuous_dual_vecAt_mul_polyAt hb)
    (hQ.continuous_dual_polyAt) hP.vecAt_mul_polyAt_smul hQ.polyAt_smul
    (fun ℓ => hP.isFunctionDist_fourier_uStar hb hm ℓ hs)
    (fun ℓ => hQ.isFunctionDist_fourier_tStar hb' hm ℓ ht) (fun ℓ => ?_) hm ?_
  · rw [FourierTransform.fourier_smul]
    refine ((hQ.isFunctionDist_fourier_polyDerivRight hb' hm
      (hP.isSolidHarmonic_vecAt_mul_polyAt hb) (hP.fourier_uStar_eq hb hm (s + t + m + 2 * q))
      (by
        have := hst
        norm_num at this ⊢
        linarith) ℓ).smul _).congr_ae
      (Eventually.of_forall fun ξ => ?_)
    have hc := convConstPow_mul_radialNormalizer (m := m) q (α := s - 1) (β := t)
      (Gamma_convConstPow_ne_zero fun l hl => hpole l (by linear_combination hl))
    rw [show -(s + t + m + 2 * q) - (m : ℂ) - 2 * p - 1 + 2 * ((p + 1 : ℕ) : ℂ) =
        -(s - 1 + t + m + 2 * q) - m by push_cast; ring,
      show -(s + t + m + 2 * q) - (m : ℂ) - 2 * p - 1 = -s - m - 2 * p - 1 + (-t - m - 2 * q) by
        ring, show -s - (m : ℂ) + 1 = -(s - 1) - m by ring]
    linear_combination ((-Complex.I) ^ (p + 1) * ((‖ξ‖ : ℂ) ^ (-s - m - 2 * p - 1 +
      (-t - m - 2 * q)) * (ℓ (vecAt m ξ * polyAt m P b ξ * polyAt m Q b' ξ) : ℂ))) * hc
  · simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.natCast_re,
      Complex.mul_re, Complex.one_re] at hst ⊢
    norm_num
    linarith

/-- **[BDKD05bb, Proposition 3.4 (iii)]**: `T*_{λ,p} ∗ U*_{μ,q} = c_{m,q}(λ, μ − 1)
V*_{λ+μ+m+2q,p}P_q(∂)` for `λ + μ ≠ −m − 2q + 2l + 1`, a genuine convolution for `Re λ < −p`,
`Re μ < −q`, `Re(λ + μ) < −m − p − q`. -/
theorem isCliffordConvolution_tStar_uStar (hm : 0 < m) {s t : ℂ} (hs : s.re < -(p : ℝ))
    (ht : t.re < -(q : ℝ)) (hst : (s + t).re < -(m : ℝ) - p - q)
    (hpole : ∀ l : ℕ, s + t ≠ -m - 2 * q + 2 * l + 1) :
    IsCliffordConvolution m (fun ℓ => sphericalTStarDual m p P b ℓ s)
      (fun ℓ => sphericalUStarCoord m q Q b' ℓ t)
      (fun ℓ => convConstPow m q s (t - 1) •
        polyDerivRight m Q b' q (fun ℓ => sphericalVStarCoord m p P b ℓ (s + t + m + 2 * q)) ℓ) := by
  refine isBasisConvolution_of_fourier (hP.continuous_dual_polyAt)
    (hQ.continuous_dual_vecAt_mul_polyAt hb') hP.polyAt_smul hQ.vecAt_mul_polyAt_smul
    (fun ℓ => hP.isFunctionDist_fourier_tStar hb hm ℓ hs)
    (fun ℓ => hQ.isFunctionDist_fourier_uStar hb' hm ℓ ht) (fun ℓ => ?_) hm ?_
  · rw [FourierTransform.fourier_smul]
    refine ((hQ.isFunctionDist_fourier_polyDerivRight hb' hm
      (hP.isSolidHarmonic_polyAt_mul_vecAt hb) (hP.fourier_vStar_eq hb hm (s + t + m + 2 * q))
      (by
        have := hst
        norm_num at this ⊢
        linarith) ℓ).smul _).congr_ae
      (Eventually.of_forall fun ξ => ?_)
    have hc := convConstPow_mul_radialNormalizer (m := m) q (α := s) (β := t - 1)
      (Gamma_convConstPow_ne_zero fun l hl => hpole l (by linear_combination hl))
    rw [show -(s + t + m + 2 * q) - (m : ℂ) - 2 * p - 1 + 2 * ((p + 1 : ℕ) : ℂ) =
        -(s + (t - 1) + m + 2 * q) - m by push_cast; ring,
      show -(s + t + m + 2 * q) - (m : ℂ) - 2 * p - 1 = -s - m - 2 * p + (-t - m - 2 * q - 1) by
        ring, show -t - (m : ℂ) + 1 = -(t - 1) - m by ring,
      ]
    simp only [mul_assoc (polyAt m P b ξ)]
    rw [pow_succ, pow_succ]
    linear_combination ((-Complex.I) ^ p * (-Complex.I) * ((‖ξ‖ : ℂ) ^ (-s - m - 2 * p +
      (-t - m - 2 * q - 1)) * (ℓ (polyAt m P b ξ * (vecAt m ξ * polyAt m Q b' ξ)) : ℂ))) * hc
  · simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.natCast_re,
      Complex.mul_re, Complex.one_re] at hst ⊢
    norm_num
    linarith

end IsCliffordMonogenicHomogeneous

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
include hP

/-- **`R·W*_{λ,p}` as a function**: `π^{(λ+m)/2+p}/Γ((λ+m)/2+p) |ξ|^{λ−2} ℓ(ξP_p(ξ)ξ)R(ξ)` for a solid
harmonic `R` of degree `r`, `Re λ > −m − p − r`. -/
theorem isFunctionDist_solidMul_sphericalWStarCoord (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {r : ℕ} {R : EuclideanSpace ℝ (Fin m) → ℝ}
    (hR : IsSolidHarmonic r R) {s : ℂ} (hs : -(m : ℝ) - p - r < s.re) :
    IsFunctionDist (solidMul (EuclideanSpace ℝ (Fin m)) R (sphericalWStarCoord m p P ℓ s))
      (fun ξ => radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p) *
        ((‖ξ‖ : ℂ) ^ (s - 2) * ((ℓ (vecAt m ξ * polyAt m P 𝐠 ξ * vecAt m ξ) * R ξ : ℝ) : ℂ))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hH := (hP.isSolidHarmonic_harmonicPartW hm ℓ).isFunctionDist_solidMul_solidHarmonicTStar
    hR (s := s - 2) (by
      simp only [finrank_euclideanSpace_fin, Complex.sub_re, Complex.re_ofNat]
      push_cast; linarith)
  have hT := (hP.isSolidHarmonic_weightT ℓ).isFunctionDist_solidMul_solidHarmonicTStar hR
    (s := s) (by simp only [finrank_euclideanSpace_fin]; linarith)
  unfold sphericalWStarCoord
  rw [map_add, map_smul, map_smul]
  refine ((hH.smul _).add (hT.smul _)).congr_ae ?_
  filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with ξ hξ
  have hN := pochC_mul_radialNormalizer (V := EuclideanSpace ℝ (Fin m)) (s + 2 * p) 1
  simp only [finrank_euclideanSpace_fin, pochC_one, pow_one, Nat.cast_one, mul_one] at hN
  have hsq := cpow_norm_mul_sq hξ (s - 2)
  rw [show s - 2 + 2 = s by ring] at hsq
  have hc1 : ((s + m) / 2 + p) / (Real.pi : ℂ) *
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p + 2) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p) := by
    rw [show (s + m) / 2 + (p : ℂ) = (s + 2 * p + m) / 2 by ring, div_mul_eq_mul_div, hN]
    field_simp
  simp only [Function.comp_apply, harmonicPartW, weightW, weightT, polyAt, vecAt,
    ← sq_euclideanNorm, euclideanNorm_euclideanSpaceEquiv]
  rw [show s - 2 + 2 * ((p + 2 : ℕ) : ℂ) = s + 2 * p + 2 by push_cast; ring, ← hsq]
  push_cast
  linear_combination ((‖ξ‖ : ℂ) ^ (s - 2) * (R ξ : ℂ) *
    ((ℓ (ιₘ ((euclideanSpaceEquiv m) ξ) * (∑ k, P k ((euclideanSpaceEquiv m) ξ) • 𝐠 k) *
      ιₘ ((euclideanSpaceEquiv m) ξ)) : ℂ) + -(((m : ℂ) - 2) / ((m : ℂ) + 2 * p)) *
        ((‖ξ‖ : ℂ) ^ 2 * (ℓ (∑ k, P k ((euclideanSpaceEquiv m) ξ) • 𝐠 k) : ℂ)))) * hc1

variable {ι' : Type*} [Fintype ι'] {q : ℕ} {Q : ι' → EuclideanPoint m → ℝ}
  {b' : ι' → EuclideanCliffordAlgebra m} (hQ : IsCliffordMonogenicHomogeneous q Q b')
  (hb' : LinearIndependent ℝ b')
include hQ hb'

/-- **`F[A Q_q(∂)]` as a function** for `F[ℓ(A)] = C W*_{e,p}`:
`(2πi)^q C N(e + 2p) |ξ|^{e−2} ℓ(ξP_p(ξ)ξQ_q(ξ))` for `Re e > −m − p − q`. -/
theorem isFunctionDist_fourier_polyDerivRight_wStar (hm : 0 < m)
    {A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)}
    {C e : ℂ} (hA : ∀ ℓ, 𝓕 (A ℓ) = C • sphericalWStarCoord m p P ℓ e)
    (he : -(m : ℝ) - p - q < e.re) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsFunctionDist (𝓕 (polyDerivRight m Q b' q A ℓ))
      (fun ξ => ((2 * Real.pi * Complex.I) ^ q * C *
        radialNormalizer (EuclideanSpace ℝ (Fin m)) (e + 2 * p)) *
          ((‖ξ‖ : ℂ) ^ (e - 2) *
            (ℓ (vecAt m ξ * polyAt m P 𝐠 ξ * vecAt m ξ * polyAt m Q b' ξ) : ℂ))) := by
  simp only [polyDerivRight, FourierTransform.fourier_sum, fourier_polyDerivOp, hA, map_smul]
  have hk : ∀ k, IsFunctionDist (((2 * Real.pi * Complex.I) ^ q) • C •
      solidMul (EuclideanSpace ℝ (Fin m)) (Q k ∘ euclideanSpaceEquiv m)
        (sphericalWStarCoord m p P (ℓ ∘ₗ LinearMap.mulRight ℝ (b' k)) e))
      (fun ξ => (2 * Real.pi * Complex.I) ^ q * (C * (radialNormalizer
        (EuclideanSpace ℝ (Fin m)) (e + 2 * p) * ((‖ξ‖ : ℂ) ^ (e - 2) *
          (((ℓ ∘ₗ LinearMap.mulRight ℝ (b' k)) (vecAt m ξ * polyAt m P 𝐠 ξ * vecAt m ξ) *
            (Q k ∘ euclideanSpaceEquiv m) ξ : ℝ) : ℂ))))) := fun k =>
    ((hP.isFunctionDist_solidMul_sphericalWStarCoord hm _ (hQ.isSolidHarmonic_coord hb' k)
      he).smul C).smul _
  refine (IsFunctionDist.sum Finset.univ fun k _ => hk k).congr_ae
    (Eventually.of_forall fun ξ => ?_)
  simp only [polyAt, Finset.mul_sum, map_sum, mul_smul_comm, map_smul, smul_eq_mul,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **[BDKD05bb, Proposition 3.4 (iv)]**: `U*_{λ,p} ∗ U*_{μ,q} = 2π/((λ + μ + 2m + 2p + 2q)
(λ + μ + m + 2q)) c_{m,q}(λ − 1, μ − 1)[(m − 2)T*_{λ+μ+m+2q,p} + (λ + μ + m + 2q)W*_{λ+μ+m+2q,p}]
P_q(∂)` for `λ + μ ≠ −m − 2q + 2l`, `λ + μ ≠ −2m − 2p − 2q`, a genuine convolution for
`Re λ < −p`, `Re μ < −q`, `Re(λ + μ) < −m − p − q`. -/
theorem isCliffordConvolution_uStar_uStar (hm : 0 < m) {s t : ℂ} (hs : s.re < -(p : ℝ))
    (ht : t.re < -(q : ℝ)) (hst : (s + t).re < -(m : ℝ) - p - q)
    (hpole : ∀ l : ℕ, s + t ≠ -m - 2 * q + 2 * l) (h2 : s + t ≠ -2 * m - 2 * p - 2 * q) :
    IsCliffordConvolution m (fun ℓ => sphericalUStarCoord m p P 𝐠 ℓ s)
      (fun ℓ => sphericalUStarCoord m q Q b' ℓ t)
      (fun ℓ => (2 * Real.pi / ((s + t + 2 * m + 2 * p + 2 * q) * (s + t + m + 2 * q)) *
        convConstPow m q (s - 1) (t - 1)) •
          polyDerivRight m Q b' q (fun ℓ =>
            ((m : ℂ) - 2) • sphericalTStarDual m p P 𝐠 ℓ (s + t + m + 2 * q) +
              (s + t + m + 2 * q) • sphericalWStarCoord m p P ℓ (s + t + m + 2 * q)) ℓ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hb := linearIndependent_euclideanCliffordGenerator (m := m)
  refine isBasisConvolution_of_fourier (hP.continuous_dual_vecAt_mul_polyAt hb)
    (hQ.continuous_dual_vecAt_mul_polyAt hb') hP.vecAt_mul_polyAt_smul hQ.vecAt_mul_polyAt_smul
    (fun ℓ => hP.isFunctionDist_fourier_uStar hb hm ℓ hs)
    (fun ℓ => hQ.isFunctionDist_fourier_uStar hb' hm ℓ ht) (fun ℓ => ?_) hm ?_
  · set c : ℂ := s + t + m + 2 * q with hc
    have hF : ∀ ℓ' : Module.Dual ℝ (EuclideanCliffordAlgebra m),
        𝓕 (((m : ℂ) - 2) • sphericalTStarDual m p P 𝐠 ℓ' c + c • sphericalWStarCoord m p P ℓ' c) =
          ((-Complex.I) ^ p * (c + m + 2 * p)) • sphericalWStarCoord m p P ℓ' (-c - m - 2 * p) :=
        fun ℓ' => by
      rw [FourierTransform.fourier_add, FourierTransform.fourier_smul,
        FourierTransform.fourier_smul, hP.fourier_sphericalWStarCoord_mul hm ℓ' c,
        IsCliffordMonogenicHomogeneous.fourier_sphericalTStarDual hP hb hm ℓ' c]
      ext φ
      simp only [smul_apply, add_apply, sub_apply, smul_eq_mul]
      ring
    have hre : -(m : ℝ) - p - q < (-c - m - 2 * p).re := by
      have := hst
      simp only [hc]
      norm_num at this ⊢
      linarith
    rw [FourierTransform.fourier_smul]
    refine ((hP.isFunctionDist_fourier_polyDerivRight_wStar hQ hb' hm hF hre ℓ).smul _).congr_ae
      (Eventually.of_forall fun ξ => ?_)
    have hc0 : c ≠ 0 := fun h => hpole 0 (by rw [hc] at h; linear_combination h)
    have h2' : s + t + 2 * m + 2 * p + 2 * q ≠ 0 := fun h => h2 (by linear_combination h)
    have hcv := convConstPow_mul_radialNormalizer (m := m) q (α := s - 1) (β := t - 1)
      (Gamma_convConstPow_ne_zero fun l hl => hpole (l + 1) (by push_cast; linear_combination hl))
    have hN := pochC_mul_radialNormalizer (V := EuclideanSpace ℝ (Fin m)) (-c - m) 1
    simp only [finrank_euclideanSpace_fin, pochC_one, pow_one, Nat.cast_one, mul_one] at hN
    rw [show (-c - (m : ℂ) + m) / 2 = -c / 2 by ring,
      show -c - (m : ℂ) + 2 = -(s - 1 + (t - 1) + m + 2 * q) - m by rw [hc]; ring] at hN
    rw [show -c - (m : ℂ) - 2 * p + 2 * p = -c - m by ring,
      show -c - (m : ℂ) - 2 * p - 2 = -s - m - 2 * p - 1 + (-t - m - 2 * q - 1) by rw [hc]; ring,
      show -s - (m : ℂ) + 1 = -(s - 1) - m by ring, show -t - (m : ℂ) + 1 = -(t - 1) - m by ring]
    simp only [mul_assoc (vecAt m ξ * polyAt m P 𝐠 ξ)]
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hI : (-Complex.I) * (-Complex.I) = -1 := by ring_nf; simp
    set X : ℂ := (‖ξ‖ : ℂ) ^ (-s - m - 2 * p - 1 + (-t - m - 2 * q - 1)) *
      (ℓ (vecAt m ξ * polyAt m P 𝐠 ξ * (vecAt m ξ * polyAt m Q b' ξ)) : ℂ)
    set Nc := radialNormalizer (EuclideanSpace ℝ (Fin m)) (-c - m)
    set Nc2 := radialNormalizer (EuclideanSpace ℝ (Fin m)) (-(s - 1 + (t - 1) + m + 2 * q) - m)
    have hcm : c + (m : ℂ) + 2 * p = s + t + 2 * m + 2 * p + 2 * q := by rw [hc]; ring
    rw [hcm]
    have hNc : 2 * (Real.pi : ℂ) / c * Nc = -Nc2 := by
      field_simp
      linear_combination (-2) * hN
    rw [pow_succ, pow_succ]
    have hK : 2 * (Real.pi : ℂ) / ((s + t + 2 * m + 2 * p + 2 * q) * c) *
        convConstPow m q (s - 1) (t - 1) * ((2 * Real.pi * Complex.I) ^ q *
          ((-Complex.I) ^ p * (s + t + 2 * m + 2 * p + 2 * q)) * Nc) =
        (-Complex.I) ^ p * (convConstPow m q (s - 1) (t - 1) * (2 * Real.pi * Complex.I) ^ q) *
          (2 * Real.pi / c * Nc) := by
      field_simp
    linear_combination X * hK + (X * (-Complex.I) ^ p * convConstPow m q (s - 1) (t - 1) *
      (2 * Real.pi * Complex.I) ^ q) * hNc + (-X * (-Complex.I) ^ p) * hcv +
      (-(-Complex.I) ^ p * (-Complex.I) ^ q *
        radialNormalizer (EuclideanSpace ℝ (Fin m)) (-(s - 1) - m) *
        radialNormalizer (EuclideanSpace ℝ (Fin m)) (-(t - 1) - m) * X) * hI
  · have := hst
    norm_num at this ⊢
    linarith

end IsVectorMonogenicHomogeneous

/-! ## [BDKD05bb, §5]: the generalized Hilbert kernels -/

variable (m) in
/-- **The Hilbert kernel** `H = (2/a_{m+1}) Pv ω̄/r^m = −(2/a_{m+1})U*_{−m,0}` [BDKD05bb, (4.2)],
read through `ℓ`. -/
def hilbertFamily (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    𝓢'(EuclideanSpace ℝ (Fin m), ℂ) :=
  (-(2 / (cauchyConst (m + 1) 0 : ℂ))) • sphericalUStarCoord m 0 onePoly oneCoeff ℓ (-m)

variable (m) in
/-- **The generalized Hilbert kernel** `H_p = (2/a_{m+1,p}) Fp ω̄P_p(ω)/r^{m+p} =
−(2/a_{m+1,p})U*_{−m−2p,p}` [BDKD05bb, (5.26)], read through `ℓ`. -/
def hilbertPFamily {ι : Type*} [Fintype ι] (p : ℕ) (P : ι → EuclideanPoint m → ℝ)
    (b : ι → EuclideanCliffordAlgebra m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    𝓢'(EuclideanSpace ℝ (Fin m), ℂ) :=
  (-(2 / (cauchyConst (m + 1) p : ℂ))) • sphericalUStarCoord m p P b ℓ (-m - 2 * p)

variable (m) in
/-- **`δ`**, read through `ℓ`: `ℓ(δ) = ℓ(1)δ`. -/
def deltaFamily (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    𝓢'(EuclideanSpace ℝ (Fin m), ℂ) :=
  (ℓ 1 : ℂ) • TemperedDistribution.delta 0

/-- `F[δ] = 1` as a function. -/
theorem isFunctionDist_fourier_delta :
    IsFunctionDist (𝓕 (TemperedDistribution.delta (0 : EuclideanSpace ℝ (Fin m))))
      (fun _ => (1 : ℂ)) := fun φ => by
  refine ⟨by simpa using φ.integrable, ?_⟩
  rw [TemperedDistribution.fourier_delta_zero]
  simp [MeasureTheory.Measure.toTemperedDistribution_apply]

namespace IsCliffordMonogenicHomogeneous

variable {ι : Type*} [Fintype ι] {p : ℕ} {P : ι → EuclideanPoint m → ℝ}
  {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
  (hb : LinearIndependent ℝ b)
include hP hb

/-- **[BDKD05bb, (5.31)]**: `F[H_p] = −(2/a_{m+1,p}) i^{−p−1} U*_{0,p}`. -/
theorem fourier_hilbertPFamily (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    𝓕 (hilbertPFamily m p P b ℓ) =
      (-(2 / (cauchyConst (m + 1) p : ℂ)) * (-Complex.I) ^ (p + 1)) •
        sphericalUStarCoord m p P b ℓ 0 := by
  rw [hilbertPFamily, FourierTransform.fourier_smul, hP.fourier_sphericalUStarCoord hb hm,
    smul_smul, show -(-(m : ℂ) - 2 * p) - m - 2 * p = 0 by ring]

/-- `F[H_p] = −(2/a_{m+1,p}) i^{−p−1} π^{(m+1)/2+p}/Γ((m+1)/2+p) |ξ|^{−1} ℓ(ξP_p(ξ))` as a
function. -/
theorem isFunctionDist_fourier_hilbertPFamily (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsFunctionDist (𝓕 (hilbertPFamily m p P b ℓ))
      (fun ξ => -(2 / (cauchyConst (m + 1) p : ℂ)) * ((-Complex.I) ^ (p + 1) *
        radialNormalizer (EuclideanSpace ℝ (Fin m)) (2 * p + 1)) *
          ((‖ξ‖ : ℂ) ^ (-1 : ℂ) * (ℓ (vecAt m ξ * polyAt m P b ξ) : ℂ))) := by
  rw [hilbertPFamily, FourierTransform.fourier_smul]
  refine ((hP.isFunctionDist_fourier_uStar hb hm ℓ (s := -m - 2 * p) (by
    have : (0 : ℝ) < m := Nat.cast_pos.2 hm; simp; linarith)).smul _).congr_ae
    (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [show -(-(m : ℂ) - 2 * p) - m + 1 = 2 * p + 1 by ring,
    show -(-(m : ℂ) - 2 * p) - m - 2 * p - 1 = -1 by ring]
  ring

/-- **[BDKD05bb, (5.35)]**: `H P_p(∂) = H_p`, the kernel identity of `H[P_p(∂)f] = H_p[f]`. -/
theorem polyDerivRight_hilbertFamily (hm : 0 < m) :
    polyDerivRight m P b p (hilbertFamily m) = hilbertPFamily m p P b := by
  have h := hP.polyDerivRight_uStarZero hb hm (-m - 2 * p)
  rw [show -(m : ℂ) - 2 * p + 2 * p = -m by ring] at h
  funext ℓ
  have h' := congrFun h ℓ
  simp only [polyDerivRight, hilbertFamily, polyDerivOp_smul, ← Finset.smul_sum] at h' ⊢
  rw [h', hilbertPFamily, smul_smul]
  congr 1
  have hc := cauchyConst_div_cauchyConst (m := m) p
  have hne : (cauchyConst (m + 1) p : ℂ) ≠ 0 := by
    exact_mod_cast cauchyConst_ne_zero (Nat.succ_pos m) p
  have hne0 : (cauchyConst (m + 1) 0 : ℂ) ≠ 0 := by
    exact_mod_cast cauchyConst_ne_zero (Nat.succ_pos m) 0
  rw [show -(-(m : ℂ) - 2 * p - 1) / 2 - p = ((m : ℂ) + 1) / 2 by ring, ← hc]
  field_simp

/-- **[BDKD05bb, (5.36)]**: `H ∗ H_p = P_p(∂)δ`, the kernel identity of `H[H_p[f]] = P_p(∂)f`, a
genuine convolution. -/
theorem isCliffordConvolution_hilbertFamily_hilbertPFamily (hm : 0 < m) :
    IsCliffordConvolution m (hilbertFamily m) (hilbertPFamily m p P b)
      (polyDerivLeft m P b p (deltaFamily m)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine isBasisConvolution_of_fourier
    (c₁ := -(2 / (cauchyConst (m + 1) 0 : ℂ)) * (-Complex.I *
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (-(-(m : ℂ)) - m + 1)))
    (a := -(-(m : ℂ)) - m - 1)
    (c₂ := -(2 / (cauchyConst (m + 1) p : ℂ)) * ((-Complex.I) ^ (p + 1) *
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (-(-(m : ℂ) - 2 * p) - m + 1)))
    (b := -(-(m : ℂ) - 2 * p) - m - 2 * p - 1) continuous_dual_vecAt
    (hP.continuous_dual_vecAt_mul_polyAt hb) vecAt_homogeneous hP.vecAt_mul_polyAt_smul
    (fun ℓ => ?_) (fun ℓ => ?_) (fun ℓ => ?_) hm ?_
  · rw [hilbertFamily, FourierTransform.fourier_smul]
    refine ((isFunctionDist_fourier_uStarZero hm ℓ (s := -m) (by simp; linarith)).smul _).congr_ae
      (Eventually.of_forall fun ξ => ?_)
    simp only; ring
  · rw [hilbertPFamily, FourierTransform.fourier_smul]
    refine ((hP.isFunctionDist_fourier_uStar hb hm ℓ (s := -m - 2 * p) (by
      simp; have : (0 : ℝ) ≤ p := p.cast_nonneg; linarith)).smul _).congr_ae
      (Eventually.of_forall fun ξ => ?_)
    simp only; ring
  · simp only [polyDerivLeft, deltaFamily, FourierTransform.fourier_sum, fourier_polyDerivOp,
      FourierTransform.fourier_smul, map_smul]
    have hk : ∀ k, IsFunctionDist (((2 * Real.pi * Complex.I) ^ p) •
        ((ℓ ∘ₗ LinearMap.mulLeft ℝ (b k)) 1 : ℂ) •
          solidMul (EuclideanSpace ℝ (Fin m)) (P k ∘ euclideanSpaceEquiv m)
            (𝓕 (TemperedDistribution.delta (0 : EuclideanSpace ℝ (Fin m)))))
        (fun ξ => (2 * Real.pi * Complex.I) ^ p * (((ℓ ∘ₗ LinearMap.mulLeft ℝ (b k)) 1 : ℂ) *
          (((P k ∘ euclideanSpaceEquiv m) ξ : ℝ) * 1))) := fun k =>
      ((isFunctionDist_fourier_delta.smulLeftCLM
        (hP.isSolidHarmonic_coord hb k).hasTemperateGrowth_ofReal).smul _).smul _
    refine (IsFunctionDist.sum Finset.univ fun k _ => hk k).congr_ae ?_
    filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with ξ hξ
    have hc0 := two_div_cauchyConst_zero_mul_radialNormalizer (m := m)
    have hcp := two_div_cauchyConst_mul_radialNormalizer (m := m) p
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, mul_one]
    rw [show vecAt m ξ * (vecAt m ξ * polyAt m P b ξ) = (vecAt m ξ * vecAt m ξ) * polyAt m P b ξ
      from (mul_assoc _ _ _).symm, vecAt_mul_vecAt, smul_mul_assoc, one_mul, map_smul,
      smul_eq_mul]
    push_cast
    rw [show -(-(m : ℂ)) - m + 1 = 1 by ring, show -(-(m : ℂ) - 2 * p) - m + 1 = 2 * p + 1 by ring,
      show -(-(m : ℂ)) - m - 1 + (-(-(m : ℂ) - 2 * p) - m - 2 * p - 1) = -2 by ring]
    have hsq : (‖ξ‖ : ℂ) ^ (-2 : ℂ) * (‖ξ‖ : ℂ) ^ 2 = 1 := by
      have := cpow_norm_mul_sq hξ (-2)
      rwa [show (-2 : ℂ) + 2 = 0 by ring, Complex.cpow_zero] at this
    have hI2 : Complex.I * (-Complex.I) = 1 := by ring_nf; simp
    have hpow : (2 * (Real.pi : ℂ) * Complex.I) ^ p = (-Complex.I) ^ p * ((-2) ^ p * (Real.pi : ℂ) ^ p) := by
      rw [← mul_pow, ← mul_pow]; ring_nf
    simp only [polyAt, map_sum, map_smul, smul_eq_mul]
    push_cast
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hpow, pow_succ]
    set v : ℂ := (P k (euclideanSpaceEquiv m ξ) : ℂ) * (ℓ (b k) : ℂ)
    set B := 2 / (cauchyConst (m + 1) p : ℂ) * radialNormalizer (EuclideanSpace ℝ (Fin m)) (2 * p + 1)
    set S := (‖ξ‖ : ℂ) ^ (-2 : ℂ) * (‖ξ‖ : ℂ) ^ 2
    set K := (-2 : ℂ) ^ p * (Real.pi : ℂ) ^ p
    linear_combination (-Complex.I * (-Complex.I) * (-Complex.I) ^ p * v * B * S) * hc0 +
      (-Complex.I * (-Complex.I) * (-Complex.I) ^ p * v * S) * hcp +
      (-Complex.I * (-Complex.I) * (-Complex.I) ^ p * v * K) * hsq +
      (-(-Complex.I) ^ p * K * v) * hI2
  · have : (0 : ℝ) ≤ p := p.cast_nonneg
    norm_num
    linarith

end IsCliffordMonogenicHomogeneous

/-! ## [BDKD05bb, (5.5), (5.16)] -/

theorem polyDerivRight_smul {ι : Type*} [Fintype ι] (P : ι → EuclideanPoint m → ℝ)
    (b : ι → EuclideanCliffordAlgebra m) (p : ℕ) (c : ℂ)
    (A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)) :
    polyDerivRight m P b p (fun ℓ => c • A ℓ) = fun ℓ => c • polyDerivRight m P b p A ℓ := by
  funext ℓ
  simp only [polyDerivRight, polyDerivOp_smul, Finset.smul_sum]

theorem cliffordDiracLeft_smul (c : ℂ)
    (A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)) :
    cliffordDiracLeft (fun ℓ => c • A ℓ) = fun ℓ => c • cliffordDiracLeft A ℓ := by
  funext ℓ
  simp only [cliffordDiracLeft, LineDeriv.lineDerivOp_smul, Finset.smul_sum]

/-- `T*_{−m−2p,Q} = (a_{m,p}/2) Q(∂)δ` for a solid harmonic `Q` of degree `p`:
[BDKD05bb, (3.1)] at `l = 0` with (5.13), `P_p∂^{2p}δ = 2ᵖp!P_p(∂)δ`. -/
theorem solidHarmonicTStar_neg_eq_polyDerivOp (hm : 0 < m) {p : ℕ}
    {Q : EuclideanSpace ℝ (Fin m) → ℝ} (hQ : IsSolidHarmonic p Q) :
    solidHarmonicTStar (EuclideanSpace ℝ (Fin m)) Q p (-(m : ℂ) - 2 * p) =
      ((cauchyConst m p / 2 : ℝ) : ℂ) •
        polyDerivOp (EuclideanSpace ℝ (Fin m)) Q p (TemperedDistribution.delta 0) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hδ := hQ.solidMul_negLapPowDelta (l := p) le_rfl
  rw [Nat.sub_self] at hδ
  have h0 : negLapPowDelta (EuclideanSpace ℝ (Fin m)) 0 = TemperedDistribution.delta 0 := by
    ext φ; rw [negLapPowDelta_apply]; simp
  rw [h0] at hδ
  have hc : ((2 : ℂ) ^ p * ((p.factorial : ℂ) / ((0 : ℕ).factorial : ℂ))) ≠ 0 := by
    simp [Nat.factorial_ne_zero]
  rw [show polyDerivOp (EuclideanSpace ℝ (Fin m)) Q p (TemperedDistribution.delta 0) =
    ((2 : ℂ) ^ p * ((p.factorial : ℂ) / ((0 : ℕ).factorial : ℂ)))⁻¹ •
      solidMul (EuclideanSpace ℝ (Fin m)) Q (negLapPowDelta (EuclideanSpace ℝ (Fin m)) p) by
    rw [hδ, smul_smul, inv_mul_cancel₀ hc, one_smul]]
  ext φ
  have he := hQ.solidHarmonicTStar_exceptional 0 φ
  simp only [finrank_euclideanSpace_fin, Nat.cast_zero, mul_zero, sub_zero, add_zero, pow_zero,
    Nat.factorial_zero, Nat.cast_one, one_mul, mul_one] at he
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hG : 0 < Real.Gamma ((m : ℝ) / 2 + p) := Real.Gamma_pos_of_pos (by positivity)
  have hf : (p.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero p
  have h1 : ((-1 : ℝ) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; norm_num
  have key : Real.pi ^ ((m : ℝ) / 2) / (2 ^ (2 * p) * (p.factorial : ℝ) *
      Real.Gamma ((m : ℝ) / 2 + p)) =
      cauchyConst m p / 2 * ((2 ^ p * (p.factorial : ℝ))⁻¹ * (-1) ^ p) := by
    unfold cauchyConst
    rw [pow_mul']
    field_simp
    linear_combination (-1 : ℝ) * h1
  rw [he, smul_apply, smul_apply, solidMul_apply, negLapPowDelta_apply, smul_eq_mul, smul_eq_mul,
    key]
  push_cast
  ring

namespace IsCliffordMonogenicHomogeneous

variable {ι : Type*} [Fintype ι] {p : ℕ} {P : ι → EuclideanPoint m → ℝ}
  {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
  (hb : LinearIndependent ℝ b)
include hP hb

/-- **[BDKD05bb, (5.16)]**: `E_p = (1/a_{m,p}) x̄P_p(x)/|x|^{m+2p} = −(1/(πa_{m,p}))U*_{−m−2p+1,p}`
satisfies `∂E_p = P_p(∂)δ`. -/
theorem cliffordDiracLeft_fundamentalP (hm : 0 < m) :
    cliffordDiracLeft (fun ℓ => (-(1 / (Real.pi * cauchyConst m p : ℂ))) •
      sphericalUStarCoord m p P b ℓ (-m - 2 * p + 1)) = polyDerivLeft m P b p (deltaFamily m) := by
  rw [cliffordDiracLeft_smul, hP.cliffordDiracLeft_sphericalUStar hb hm]
  funext ℓ
  rw [show -(m : ℂ) - 2 * p + 1 - 1 = -m - 2 * p by ring, smul_smul,
    hP.sphericalTStarDual_eq_sum hb hm]
  simp only [polyDerivLeft, deltaFamily, polyDerivOp_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show sphericalTStarCoord m p P k (-(m : ℂ) - 2 * p) = _ from
    solidHarmonicTStar_neg_eq_polyDerivOp hm (hP.isSolidHarmonic_coord hb k), smul_smul,
    smul_smul]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, mul_one]
  congr 1
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ha : (cauchyConst m p : ℂ) ≠ 0 := by exact_mod_cast cauchyConst_ne_zero hm p
  push_cast
  field_simp

/-- **[BDKD05bb, (5.5)]**: `T_{−m−p,p} ∗ T_{−m−p,p} = (−1)ᵖ/2ᵖ π^{m/2} Γ(m/2)/Γ(p)
[Γ(p/2)/Γ((m + p)/2)]² T_{−m,p}P_p(∂)`, `p ≥ 1`, with `T_{−m−p,p} = Γ(p/2)/π^{p/2} T*_{−m−p,p}`,
`T_{−m,p} = Γ(p)/πᵖ T*_{−m,p}`, a genuine convolution. -/
theorem isCliffordConvolution_hilbertT (hm : 0 < m) (hp : 1 ≤ p) :
    IsCliffordConvolution m
      (fun ℓ => (Complex.Gamma ((p : ℂ) / 2) / (Real.pi : ℂ) ^ ((p : ℂ) / 2)) •
        sphericalTStarDual m p P b ℓ (-m - p))
      (fun ℓ => (Complex.Gamma ((p : ℂ) / 2) / (Real.pi : ℂ) ^ ((p : ℂ) / 2)) •
        sphericalTStarDual m p P b ℓ (-m - p))
      (fun ℓ => ((-1) ^ p / 2 ^ p * (Real.pi : ℂ) ^ ((m : ℂ) / 2) * Complex.Gamma ((m : ℂ) / 2) /
          Complex.Gamma p * (Complex.Gamma ((p : ℂ) / 2) / Complex.Gamma (((m : ℂ) + p) / 2)) ^ 2) •
        polyDerivRight m P b p (fun ℓ => (Complex.Gamma p / (Real.pi : ℂ) ^ p) •
          sphericalTStarDual m p P b ℓ (-m)) ℓ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := (hP.isCliffordConvolution_tStar_tStar hb hP hb hm (s := -m - p) (t := -m - p)
    (by simp; linarith) (by simp; linarith) (by simp; linarith) (fun l hl => by
      have := congrArg Complex.re hl
      simp at this
      have : (0 : ℝ) ≤ l := l.cast_nonneg
      linarith)).smul (Complex.Gamma ((p : ℂ) / 2) / (Real.pi : ℂ) ^ ((p : ℂ) / 2))
      (Complex.Gamma ((p : ℂ) / 2) / (Real.pi : ℂ) ^ ((p : ℂ) / 2))
  rw [show -(m : ℂ) - p + (-m - p) + m + 2 * p = -m by ring] at h
  convert h using 2 with ℓ
  rw [polyDerivRight_smul, smul_smul, smul_smul, convConstPow_hilbertT hp]

end IsCliffordMonogenicHomogeneous

/-! ## [BDKD05bb, Proposition 5.1]: the generalized Cauchy kernels in `ℝ^{m+1}` -/

/-- **`e₀P_p` is monogenic in `ℝ^{m+1}`** when `P_p` is and does not depend on `x₀`:
`∂(e₀P_p) = −e₀∂P_p − ∂_{x₀}P_p = 0` and `(e₀P_p)∂ = e₀(P_p∂) = 0`. -/
theorem IsCliffordMonogenicHomogeneous.e0_mul {n p : ℕ} {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint (n + 1) → ℝ} {b : ι → EuclideanCliffordAlgebra (n + 1)}
    (hP : IsCliffordMonogenicHomogeneous p P b) (h0 : ∀ k x, coordDeriv 0 (P k) x = 0) :
    IsCliffordMonogenicHomogeneous p P (fun k => 𝐠 0 * b k) := by
  refine ⟨hP.contDiff, hP.homogeneous, ?_, ?_⟩
  · funext x
    have h := hP.left_coord x
    simp only [smoothDirac, Pi.zero_apply, smoothPartial_vector hP.differentiable]
    have hgen : ∀ i, CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i) =
        𝐠 i := fun i => rfl
    simp only [hgen, smul_eq_mul, Finset.mul_sum, mul_smul_comm]
    have : ∀ i k, coordDeriv i (P k) x • (𝐠 i * (𝐠 0 * b k)) =
        -(𝐠 0 * (coordDeriv i (P k) x • (𝐠 i * b k))) := fun i k => by
      rcases eq_or_ne i 0 with rfl | hi
      · rw [h0, zero_smul, zero_smul, mul_zero, neg_zero]
      · have hanti : 𝐠 i * 𝐠 0 = -(𝐠 0 * 𝐠 i : EuclideanCliffordAlgebra (n + 1)) :=
          eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute hi)
        rw [← mul_assoc, hanti, neg_mul, mul_assoc, smul_neg, mul_smul_comm]
    simp only [this, Finset.sum_neg_distrib, ← Finset.mul_sum, h, mul_zero, neg_zero]
  · funext x
    have h := hP.right_coord x
    simp only [smoothRightDirac, Pi.zero_apply, smoothPartial_vector hP.differentiable]
    have hgen : ∀ i, CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i) =
        𝐠 i := fun i => rfl
    simp only [hgen, Finset.sum_mul, smul_mul_assoc, mul_assoc]
    calc _ = 𝐠 0 * ∑ j, ∑ k, coordDeriv j (P k) x • (b k * 𝐠 j) := by
          simp only [Finset.mul_sum, mul_smul_comm]
      _ = 0 := by rw [h, mul_zero]

theorem linearIndependent_e0_mul {n : ℕ} {ι : Type*} {b : ι → EuclideanCliffordAlgebra (n + 1)}
    (hb : LinearIndependent ℝ b) : LinearIndependent ℝ (fun k => 𝐠 0 * b k) := by
  have hinj : Function.Injective (LinearMap.mulLeft ℝ (𝐠 0 : EuclideanCliffordAlgebra (n + 1))) :=
    fun x y hxy => by
      have h := congrArg (fun z => 𝐠 0 * z) hxy
      simp only [LinearMap.mulLeft_apply, ← mul_assoc, euclideanCliffordGenerator_sq,
        neg_one_mul, neg_inj] at h
      exact h
  exact hb.map' _ (LinearMap.ker_eq_bot.2 hinj)

/-- `∂₀(f ∘ tail) = 0`, `∂ⱼ₊₁(f ∘ tail) = (∂ⱼf) ∘ tail`. -/
theorem coordDeriv_comp_tail {f : EuclideanPoint m → ℝ} (hf : Differentiable ℝ f) (i : Fin (m + 1))
    (x : EuclideanPoint (m + 1)) :
    coordDeriv i (fun y => f (Fin.tail y)) x =
      Fin.cases 0 (fun j => coordDeriv j f (Fin.tail x)) i := by
  set L : EuclideanPoint (m + 1) →L[ℝ] EuclideanPoint m :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (m + 1) => ℝ) j.succ
  have hL : (fun y => f (Fin.tail y)) = f ∘ L := rfl
  rw [coordDeriv, hL, fderiv_comp x (hf (L x)) L.differentiableAt, L.fderiv]
  refine Fin.cases ?_ (fun j => ?_) i
  · have : L (Pi.single 0 1) = 0 := by
      funext j; simp [L, Fin.succ_ne_zero]
    simp [this]
  · have : L (Pi.single j.succ 1) = Pi.single j 1 := by
      funext k; simp [L, Pi.single_apply]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, this, Fin.cases_succ, coordDeriv]
    rfl

/-- **A homogeneous monogenic of `ℝ^m` is one of `ℝ^{m+1}` not depending on `x₀`**:
`P_p(x₀, x) = P_p(x)` with the constants shifted, `eⱼ ↦ eⱼ₊₁`. -/
theorem IsCliffordMonogenicHomogeneous.comp_tail {p : ℕ} {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) :
    IsCliffordMonogenicHomogeneous p (fun k x => P k (Fin.tail x))
      fun k => cliffordShift m (b k) := by
  have hd : ∀ k, Differentiable ℝ fun x : EuclideanPoint (m + 1) => P k (Fin.tail x) := fun k =>
    (hP.differentiable k).comp (differentiable_pi.2 fun j => differentiable_apply j.succ)
  have hgen : ∀ i, CliffordAlgebra.ι (euclideanQuadraticForm (m + 1)) (standardBasisVector i) =
      𝐠 i := fun i => rfl
  refine ⟨fun k => (hP.contDiff k).comp (contDiff_pi.2 fun j => contDiff_apply ℝ _ j.succ),
    fun k t x => hP.homogeneous k t (Fin.tail x), ?_, ?_⟩
  · funext x
    have h := congrArg (cliffordShift m) (hP.left_coord (Fin.tail x))
    simp only [smoothDirac, Pi.zero_apply, smoothPartial_vector hd, hgen, smul_eq_mul,
      Finset.mul_sum, mul_smul_comm, Fin.sum_univ_succ, coordDeriv_comp_tail (hP.differentiable _),
      Fin.cases_zero, Fin.cases_succ, zero_smul, Finset.sum_const_zero, zero_add]
    simpa only [map_sum, map_smul, map_mul, cliffordShift_gen, map_zero] using h
  · funext x
    have h := congrArg (cliffordShift m) (hP.right_coord (Fin.tail x))
    simp only [smoothRightDirac, Pi.zero_apply, smoothPartial_vector hd, hgen,
      Finset.sum_mul, smul_mul_assoc, Fin.sum_univ_succ, coordDeriv_comp_tail (hP.differentiable _),
      Fin.cases_zero, Fin.cases_succ, zero_smul, Finset.sum_const_zero, zero_add]
    simpa only [map_sum, map_smul, map_mul, cliffordShift_gen, map_zero] using h

variable (m) in
/-- **The generalized Cauchy kernel** `C_p = (1/a_{m+1,p}) x̄e₀P_p(x)/|x|^{m+1+2p}` of [BDKD05bb,
(5.6)], as the distribution `−(1/(πa_{m+1,p}))Ũ*_{−m−2p,p}` of `ℝ^{m+1}` built on `e₀P_p` (5.11),
read through `ℓ`. -/
def generalizedCauchyFamily {ι : Type*} [Fintype ι] (p : ℕ) (P : ι → EuclideanPoint (m + 1) → ℝ)
    (b : ι → EuclideanCliffordAlgebra (m + 1))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) :
    𝓢'(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
  (-(1 / (Real.pi * cauchyConst (m + 1) p : ℂ))) •
    sphericalUStarCoord (m + 1) p P (fun k => 𝐠 0 * b k) ℓ (-((m + 1 : ℕ) : ℂ) - 2 * p + 1)

/-- **[BDKD05bb, Proposition 5.1 (ii)]**: `D_xC_p = P_p(∂)δ`, `D_x = ē₀∂`, for `P_p` homogeneous
monogenic of degree `p` not depending on `x₀`: `ℓ(ē₀∂C_p) = ℓ(P_p(∂)δ)`. -/
theorem IsCliffordMonogenicHomogeneous.cauchyRiemann_generalizedCauchyFamily {p : ℕ}
    {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint (m + 1) → ℝ}
    {b : ι → EuclideanCliffordAlgebra (m + 1)} (hP : IsCliffordMonogenicHomogeneous p P b)
    (hb : LinearIndependent ℝ b) (h0 : ∀ k x, coordDeriv 0 (P k) x = 0)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) :
    cliffordDiracLeft (generalizedCauchyFamily m p P b) (ℓ ∘ₗ LinearMap.mulLeft ℝ (-𝐠 0)) =
      polyDerivLeft (m + 1) P b p (deltaFamily (m + 1)) ℓ := by
  have h := congrFun ((hP.e0_mul h0).cliffordDiracLeft_fundamentalP
    (linearIndependent_e0_mul hb) (Nat.succ_pos m)) (ℓ ∘ₗ LinearMap.mulLeft ℝ (-𝐠 0))
  refine h.trans ?_
  simp only [polyDerivLeft, deltaFamily, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mulLeft_apply, mul_one, neg_mul, ← mul_assoc, euclideanCliffordGenerator_sq,
    neg_neg, one_mul]

/-- **[BDKD05bb, Proposition 5.1 (iii)]**: for `p = 0`, `P₀ = 1`, `C₀` is the Cauchy kernel
`(1/a_{m+1}) x̄e₀/|x|^{m+1}`, a locally integrable function. -/
theorem isFunctionDist_generalizedCauchyFamily_zero
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) :
    IsFunctionDist (generalizedCauchyFamily m 0 onePoly oneCoeff ℓ)
      (fun x => ((1 / cauchyConst (m + 1) 0 : ℝ) : ℂ) * ((‖x‖ : ℂ) ^ (-((m + 1 : ℕ) : ℂ)) *
        (ℓ (-vecAt (m + 1) x * 𝐠 0) : ℂ))) := by
  have h1 := (isCliffordMonogenicHomogeneous_one (m := m + 1)).e0_mul (fun k x => by
    show fderiv ℝ (fun _ : EuclideanPoint (m + 1) => (1 : ℝ)) x _ = 0
    simp)
  have hw := h1.isSolidHarmonic_weightU (linearIndependent_e0_mul linearIndependent_oneCoeff) ℓ
  have hf := hw.isFunctionDist_solidHarmonicTStar (s := -((m + 1 : ℕ) : ℂ) - 2 * (0 : ℕ) + 1 - 1)
    (by simp)
  refine (hf.smul _).congr_ae (Eventually.of_forall fun x => ?_)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ha : (cauchyConst (m + 1) 0 : ℂ) ≠ 0 := by
    exact_mod_cast cauchyConst_ne_zero (Nat.succ_pos m) 0
  have hN := radialNormalizer_two_sub (m := m + 1)
  simp only [Function.comp_apply, weightU_eq_dual, onePoly, oneCoeff, one_smul,
    Finset.univ_unique, Finset.sum_singleton, mul_one, vecAt, neg_mul, map_neg]
  rw [show -((m + 1 : ℕ) : ℂ) - 2 * ((0 : ℕ) : ℂ) + 1 - 1 + 2 * ((0 + 1 : ℕ) : ℂ) =
    2 - ((m + 1 : ℕ) : ℂ) by push_cast; ring, hN,
    show -((m + 1 : ℕ) : ℂ) - 2 * ((0 : ℕ) : ℂ) + 1 - 1 = -((m + 1 : ℕ) : ℂ) by push_cast; ring]
  push_cast
  field_simp

/-! ## [BDKD05bb, P(3)]: the Fourier symbol of the Hilbert kernel -/

/-- **`F[H] = iω`** [BDKD05b, P(3)]: the Fourier transform of the Hilbert kernel is the function
`iℓ(ω)`, read through `ℓ`. -/
theorem isFunctionDist_fourier_hilbertFamily (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsFunctionDist (𝓕 (hilbertFamily m ℓ))
      (fun ξ => Complex.I * ((‖ξ‖ : ℂ) ^ (-1 : ℂ) * (ℓ (vecAt m ξ) : ℂ))) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [hilbertFamily, FourierTransform.fourier_smul]
  refine ((isFunctionDist_fourier_uStarZero hm ℓ (s := -m) (by simp; linarith)).smul _).congr_ae
    (Eventually.of_forall fun ξ => ?_)
  have hc0 := two_div_cauchyConst_zero_mul_radialNormalizer (m := m)
  simp only
  rw [show -(-(m : ℂ)) - m + 1 = 1 by ring, show -(-(m : ℂ)) - m - 1 = -1 by ring]
  linear_combination (Complex.I * ((‖ξ‖ : ℂ) ^ (-1 : ℂ) * (ℓ (vecAt m ξ) : ℂ))) * hc0

/-- **The printed symbol `F[H] = (2i/a_{m+1})ω` of [BDKD05bb, P(3)] fails**: the symbol is `iω`
(`isFunctionDist_fourier_hilbertFamily`; [BDKD05b] prints `iω`); at `m = 1`, `a₂ = 2π`, the two
differ on the coordinate `e₁`. -/
theorem not_forall_fourier_hilbertFamily_printed :
    ¬ ∀ m : ℕ, 0 < m → ∀ ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m),
      IsFunctionDist (𝓕 (hilbertFamily m ℓ))
        (fun ξ => (2 * Complex.I / (cauchyConst (m + 1) 0 : ℂ)) *
          ((‖ξ‖ : ℂ) ^ (-1 : ℂ) * (ℓ (vecAt m ξ) : ℂ))) := fun h => by
  set ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra 1) := (euclideanCliffordBasis 1).coord {0}
  have : Nontrivial (EuclideanSpace ℝ (Fin 1)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  have hae := (h 1 one_pos ℓ).ae_eq (isFunctionDist_fourier_hilbertFamily one_pos ℓ)
  obtain ⟨ξ, hξ, hξ0⟩ := (hae.and (MeasureTheory.Measure.ae_ne volume 0)).exists
  have hℓ : ℓ (vecAt 1 ξ) = ξ 0 := by
    rw [vecAt, ι_eq_sum_smul_generator, Fin.sum_univ_one, map_smul,
      ← euclideanCliffordBasis_singleton, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
    rfl
  have hξ0' : ξ 0 ≠ 0 := fun h0 => hξ0 (by ext i; fin_cases i; simpa using h0)
  have hn : (‖ξ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hξ0
  simp only at hξ
  rw [hℓ] at hξ
  have hpow : (‖ξ‖ : ℂ) ^ (-1 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  have hx : ((ξ 0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hξ0'
  have h2 : 2 / (cauchyConst 2 0 : ℂ) = 1 := by
    have := mul_right_cancel₀ (mul_ne_zero hpow hx) (by
      simpa only [mul_assoc, Nat.reduceAdd] using
        (show (2 * Complex.I / (cauchyConst (1 + 1) 0 : ℂ)) * ((‖ξ‖ : ℂ) ^ (-1 : ℂ) *
          (ξ 0 : ℂ)) = Complex.I * ((‖ξ‖ : ℂ) ^ (-1 : ℂ) * (ξ 0 : ℂ)) from hξ))
    exact mul_left_cancel₀ Complex.I_ne_zero (by linear_combination this)
  have ha : cauchyConst 2 0 = 2 * Real.pi := by
    rw [cauchyConst_zero]; norm_num
  rw [ha] at h2
  push_cast at h2
  have hπ0 : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  rw [div_eq_one_iff_eq hπ0] at h2
  have hπ1 : (Real.pi : ℂ) = 1 := mul_left_cancel₀ (two_ne_zero (α := ℂ)) (by rw [mul_one]; exact h2.symm)
  have := congrArg Complex.re hπ1
  simp only [Complex.ofReal_re, Complex.one_re] at this
  linarith [Real.two_le_pi]

end CliffordAnalysis

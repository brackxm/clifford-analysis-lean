/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gaussian.GaussianHarmonicMoments
public import ClassicalAnalysis.RadialDistribution.DiracDeltaPowerMul
public import CliffordAnalysis.Spherical.HarmonicSphericalMeans

/-!
# The normalized distributions `W*_{λ,p}` and their Fourier spectra

[BDKD06b]. For a vector-valued homogeneous monogenic `P_p = ∑ₖ Pₖeₖ` of degree `p`
(`IsVectorMonogenicHomogeneous`), `W_{λ,p} = r^{λ−2}xP_p(x)x` [BDS03, §5] is normalized by
`π^{(λ+m)/2+p}/Γ((λ+m)/2+p)`. Through the decomposition `xP_px = H_{p+2} + (m − 2)/(m + 2p) r²P_p`
(`sandwich_harmonicPart`, `H_{p+2}` a solid harmonic of degree `p + 2`), read through every linear
functional `ℓ` on `R_{0,m}`,

`ℓ(W*_{λ,p}) = ((λ + m)/2 + p)/π T*_{λ−2,ℓ(H)} + (m − 2)/(m + 2p) T*_{λ,ℓ(P_p)}`

(`sphericalWStarCoord`) is an entire family of tempered distributions, built on the solid harmonic
family `T*_{s,Q}` of `ClassicalAnalysis/Fourier/SolidHarmonicFourier.lean`. Clifford-valued tempered
distributions are families `ℓ ↦ ℓ(A)`; `cliffordMulLeftX`, `cliffordMulRightX` multiply by `x` from
the left and the right, `cliffordDiracLeft`, `cliffordDiracRight` apply `∂` from the left and the
right, `ℓ(xA) = ∑ⱼ xⱼ ℓ(eⱼA)`, `ℓ(∂A) = ∑ⱼ ∂ⱼ ℓ(eⱼA)`.

* `pochC_mul_sphericalWStarCoord` — `((λ + m)/2 − 1)_{p+2} W*_{λ,p} = ((λ + m)/2 + p)π^{p+1}
  xP_px T*_{λ−2}` for every `λ`; `differentiable_sphericalWStarCoord` — **`λ ↦ W*_{λ,p}` is
  entire**;
* `sphericalWStarCoord_testSchwartz`, `…_of_ne`, `…_exceptional`, `…_exceptional'` — **the
  normalization**: off the poles `W*_{λ,p} = π^{(λ+m)/2+p}W_{λ,p}/Γ((λ+m)/2+p)` ([BDS03]'s
  `W_{λ,p}`, with the monomial pseudofunctions at the removable points), and at `λ = −m − 2p − 2l`
  the multiple `(−1)^{p+1} l! π^{m/2−l}/(2^{2K}K! Γ(m/2 + K)) xP_px∂^{2K}δ`, `K = p + l + 1`;
* `tendsto_mul_weightedFinitePartCont_weightW`, `residue_W_case_A`, `residue_W_case_B`,
  `residue_W_case_B_eq_zero`, `residue_W_pole` — (3.1), CASES A and B and **[BDKD06b,
  Proposition 3.5]**; `sandwichDualMean_taylor` — Proposition 3.3 read by `ℓ`;
  `hessianTrace_iterate_weightW_mul_apply_zero_of_le` — `Δᴷ(ℓ(xP_px)φ)(0) = 0` for `K ≤ p`;
  `hessianTrace_iterate_weightW_eq_sum`, `sum_coordDeriv_hessianTrace_iterate_weightU` — CASE B's
  `xP_px∂^{2K}δ = 2K xP_p∂^{2K−1}δ = 2K((xP_p∂^{2K−2}δ)∂ − (m − 2)P_p∂^{2K−2}δ)`;
  `tendsto_weightedFinitePartCont_weightW` — the limits at the removable points;
* `cliffordMulLeftX_sphericalWStar` — **`xW*_{λ,p} = −(λ + m + 2p)/(2π) V*_{λ+1,p}`**;
  `cliffordMulRightX_sphericalUStar` — **`U*_{λ,p}x = W*_{λ+1,p}`**;
  `cliffordMulLeftX_sphericalTStar` — for a Clifford-valued `P_p`, `xT*_{λ,p} = ((λ + m)/2 + p)/π U*_{λ+1,p}`;
  `tendsto_cliffordMulLeftX_sphericalW` — `lim_{λ→−m−2p} xW_{λ,p} = −V_{−m−2p+1,p}`;
* `fourier_sphericalWStarCoord_mul`, `fourier_sphericalWStarCoord` — **`λF[W*_{λ,p}] =
  i^{−p}((λ + m + 2p)W*_{−λ−m−2p,p} − (m − 2)T*_{−λ−m−2p,p})`** for every `λ`, by the
  decomposition and [BDKD06, Theorem 2];
* `cliffordDiracLeft_sphericalWStar` — **`∂W*_{λ,p} = −(m − 2)U*_{λ−1,p} − (λ + m + 2p)V*_{λ−1,p}`**;
  `cliffordDiracRight_sphericalUStar_mul` — **`(λ + m + 2p − 1)U*_{λ,p}∂ = 2π((m − 2)T*_{λ−1,p} +
  (λ − 1)W*_{λ−1,p})`**, both through the Fourier transform; `sphericalWStarCoord_neg`,
  `tendsto_sphericalW_add_sphericalT_cliffordDiracRight` — [BDKD06b, Remark 4.2];
* `rightDirac_sphericalMonogenicU_of_ne` — [BDS03, Propositions 5.1–5.3] refined: `U_{λ,p}∂ =
  (λ − 1)W_{λ−1,p} + (m − 2)T_{λ−1,p}` for every real `λ ≠ −m − 2p − 2l + 1`;
  `not_forall_rightDirac_sphericalMonogenicU_printed` — the printed `−(m − 2)` fails.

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

/-! ## The weights -/

/-- The weight `ℓ(P_p(x)) = ∑ₖ ℓ(bₖ)Pₖ(x)` of `T_{λ,p}` read by `ℓ`. -/
def weightT {ι : Type*} [Fintype ι] (P : ι → EuclideanPoint m → ℝ)
    (b : ι → EuclideanCliffordAlgebra m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (y : EuclideanPoint m) : ℝ :=
  ℓ (∑ k, P k y • b k)

/-- The weight `ℓ(xP_p(x)x)` of `W_{λ,p}` read by `ℓ`. -/
def weightW (P : Fin m → EuclideanPoint m → ℝ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (y : EuclideanPoint m) : ℝ :=
  ℓ (ιₘ y * (∑ k, P k y • 𝐠 k) * ιₘ y)

/-- The harmonic part `ℓ(xP_px) − (m − 2)/(m + 2p) r²ℓ(P_p)` of the weight of `W_{λ,p}`. -/
def harmonicPartW (p : ℕ) (P : Fin m → EuclideanPoint m → ℝ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (y : EuclideanPoint m) : ℝ :=
  weightW P ℓ y + (-(((m : ℝ) - 2) / ((m : ℝ) + 2 * p))) * (euclideanNormSq y * weightT P 𝐠 ℓ y)

variable (m) in
/-- **The coordinate `ℓ(T*_{λ,p}) = T*_{λ,ℓ(P_p)}`** [BDKD06, §3.3]. -/
abbrev sphericalTStarDual {ι : Type*} [Fintype ι] (p : ℕ) (P : ι → EuclideanPoint m → ℝ)
    (b : ι → EuclideanCliffordAlgebra m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℂ) :
    𝓢'(EuclideanSpace ℝ (Fin m), ℂ) :=
  solidHarmonicTStar (EuclideanSpace ℝ (Fin m)) (weightT P b ℓ ∘ euclideanSpaceEquiv m) p s

variable (m) in
/-- **The coordinate `ℓ(W*_{λ,p})`** [BDKD06b, §3]: `((λ + m)/2 + p)/π T*_{λ−2,ℓ(H)} +
(m − 2)/(m + 2p) T*_{λ,ℓ(P_p)}`, `H = xP_px − (m − 2)/(m + 2p) r²P_p` harmonic of degree `p + 2`;
for `Re λ > −m − p` the function `π^{(λ+m)/2+p}/Γ((λ+m)/2+p) r^{λ−2}ℓ(xP_px)`. -/
def sphericalWStarCoord (p : ℕ) (P : Fin m → EuclideanPoint m → ℝ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℂ) : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ) :=
  (((s + m) / 2 + p) / (Real.pi : ℂ)) • solidHarmonicTStar (EuclideanSpace ℝ (Fin m))
      (harmonicPartW p P ℓ ∘ euclideanSpaceEquiv m) (p + 2) (s - 2) +
    (((m : ℂ) - 2) / ((m : ℂ) + 2 * p)) • sphericalTStarDual m p P 𝐠 ℓ s

/-! ## Clifford-valued tempered distributions in coordinates -/

/-- `ℓ(xA) = ∑ⱼ xⱼ ℓ(eⱼA)`. -/
def cliffordMulLeftX
    (A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ) :=
  ∑ j, innerCoordMul (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1)
    (A (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)))

/-- `ℓ(Ax) = ∑ⱼ xⱼ ℓ(Aeⱼ)`. -/
def cliffordMulRightX
    (A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ) :=
  ∑ j, innerCoordMul (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1)
    (A (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)))

/-- `ℓ(∂A) = ∑ⱼ ∂ⱼ ℓ(eⱼA)`. -/
def cliffordDiracLeft
    (A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ) :=
  ∑ j, ∂_{EuclideanSpace.single j (1 : ℝ)} (A (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)))

/-- `ℓ(A∂) = ∑ⱼ ∂ⱼ ℓ(Aeⱼ)`. -/
def cliffordDiracRight
    (A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ) :=
  ∑ j, ∂_{EuclideanSpace.single j (1 : ℝ)} (A (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)))

/-- **`F[∂A] = 2πi yF[A]`** for a Clifford-valued tempered distribution. -/
theorem fourier_cliffordDiracLeft
    (A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    𝓕 (cliffordDiracLeft A ℓ) =
      (2 * Real.pi * Complex.I) • cliffordMulLeftX (fun ℓ' => 𝓕 (A ℓ')) ℓ := by
  simp only [cliffordDiracLeft, cliffordMulLeftX, FourierTransform.fourier_sum, fourier_lineDerivOp_eq_innerCoordMul,
    Finset.smul_sum]

/-- **`F[A∂] = 2πi F[A]y`**. -/
theorem fourier_cliffordDiracRight
    (A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    𝓕 (cliffordDiracRight A ℓ) =
      (2 * Real.pi * Complex.I) • cliffordMulRightX (fun ℓ' => 𝓕 (A ℓ')) ℓ := by
  simp only [cliffordDiracRight, cliffordMulRightX, FourierTransform.fourier_sum, fourier_lineDerivOp_eq_innerCoordMul,
    Finset.smul_sum]

theorem cliffordMulLeftX_smul_sub_smul (a b : ℂ)
    (A B : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    cliffordMulLeftX (fun ℓ' => a • A ℓ' - b • B ℓ') ℓ =
      a • cliffordMulLeftX A ℓ - b • cliffordMulLeftX B ℓ := by
  simp only [cliffordMulLeftX, map_sub, map_smul, Finset.sum_sub_distrib, Finset.smul_sum]

theorem smul_cliffordMulLeftX (a : ℂ)
    (A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    a • cliffordMulLeftX A ℓ = cliffordMulLeftX (fun ℓ' => a • A ℓ') ℓ := by
  simp only [cliffordMulLeftX, map_smul, Finset.smul_sum]

theorem smul_cliffordMulRightX (a : ℂ)
    (A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    a • cliffordMulRightX A ℓ = cliffordMulRightX (fun ℓ' => a • A ℓ') ℓ := by
  simp only [cliffordMulRightX, map_smul, Finset.smul_sum]

/-- `λ ↦ ⟨∂A_λ, φ⟩` is entire when every `λ ↦ ⟨A_λ, ψ⟩` is. -/
theorem differentiable_cliffordDiracLeft
    {A : ℂ → Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)}
    (hA : ∀ ℓ ψ, Differentiable ℂ fun s => A s ℓ ψ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Differentiable ℂ fun s => cliffordDiracLeft (A s) ℓ φ := by
  simp only [cliffordDiracLeft, sum_apply, TemperedDistribution.lineDerivOp_apply_apply]
  exact Differentiable.fun_sum fun j _ => hA _ _

/-- `λ ↦ ⟨A_λ∂, φ⟩` is entire when every `λ ↦ ⟨A_λ, ψ⟩` is. -/
theorem differentiable_cliffordDiracRight
    {A : ℂ → Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)}
    (hA : ∀ ℓ ψ, Differentiable ℂ fun s => A s ℓ ψ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Differentiable ℂ fun s => cliffordDiracRight (A s) ℓ φ := by
  simp only [cliffordDiracRight, sum_apply, TemperedDistribution.lineDerivOp_apply_apply]
  exact Differentiable.fun_sum fun j _ => hA _ _

/-! ## Solid harmonics, temperate growth, and the products with `T*_s` -/

section Core

/-- `∑ⱼ yⱼ ℓ(eⱼA) = ℓ(yA)`. -/
theorem sum_coord_mul_dual_mulLeft (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (A : EuclideanCliffordAlgebra m) (y : EuclideanPoint m) :
    ∑ j, y j * (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)) A = ℓ (ιₘ y * A) := by
  rw [ι_eq_sum_smul_generator, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, smul_mul_assoc, map_smul, smul_eq_mul]
  rfl

/-- `∑ⱼ yⱼ ℓ(Aeⱼ) = ℓ(Ay)`. -/
theorem sum_coord_mul_dual_mulRight (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (A : EuclideanCliffordAlgebra m) (y : EuclideanPoint m) :
    ∑ j, y j * (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) A = ℓ (A * ιₘ y) := by
  rw [ι_eq_sum_smul_generator, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, mul_smul_comm, map_smul, smul_eq_mul]
  rfl

/-- A smooth function homogeneous of degree `q`, transported to `EuclideanSpace ℝ (Fin m)`, has
temperate growth. -/
theorem hasTemperateGrowth_ofReal_comp {q : ℕ} {w : EuclideanPoint m → ℝ} (hw : ContDiff ℝ ∞ w)
    (hh : ∀ (t : ℝ) x, w (t • x) = t ^ q * w x) :
    (fun x : EuclideanSpace ℝ (Fin m) => (((w ∘ euclideanSpaceEquiv m) x : ℝ) : ℂ)).HasTemperateGrowth :=
  hasTemperateGrowth_of_homogeneous (p := q)
    (Complex.ofRealCLM.contDiff.comp (hw.comp (euclideanSpaceEquiv m).contDiff)) fun t x => by
      simp only [Function.comp_apply, map_smul, hh, Complex.real_smul]
      push_cast; ring

/-- `|x|²T*_t = (t + m)/(2π) T*_{t+2}`, applied to `ψ`. -/
theorem tStar_schwartzMul_normSq (hm : 0 < m) (t : ℂ) (ψ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    tStar (EuclideanSpace ℝ (Fin m)) t (schwartzMul (euclideanNormSq ∘ euclideanSpaceEquiv m) ψ) =
      (t + m) / (2 * Real.pi) * tStar (EuclideanSpace ℝ (Fin m)) (t + 2) ψ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have h := congrArg (fun T : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ) => T ψ)
    (smulLeftCLM_normSqPowC_one_tStar (V := EuclideanSpace ℝ (Fin m)) t)
  simp only [TemperedDistribution.smulLeftCLM_apply_apply, smul_apply, smul_eq_mul,
    finrank_euclideanSpace_fin] at h
  rw [← h]
  congr 3
  funext x
  simp only [Function.comp_apply, ← sq_euclideanNorm, euclideanNorm_euclideanSpaceEquiv,
    pow_one]

end Core

/-! ## The weights as solid harmonics -/

/-- `ℓ(xP_p) = ℓ(x ∑ₖ Pₖbₖ)`. -/
theorem weightU_eq_dual {ι : Type*} [Fintype ι] (P : ι → EuclideanPoint m → ℝ)
    (b : ι → EuclideanCliffordAlgebra m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (y : EuclideanPoint m) : weightU P b ℓ y = ℓ (ιₘ y * ∑ k, P k y • b k) := by
  rw [weightU, ι_mul_sum_smul_generator]

/-- `ℓ(P_px) = ℓ((∑ₖ Pₖbₖ)x)`. -/
theorem weightV_eq_dual {ι : Type*} [Fintype ι] (P : ι → EuclideanPoint m → ℝ)
    (b : ι → EuclideanCliffordAlgebra m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (y : EuclideanPoint m) : weightV P b ℓ y = ℓ ((∑ k, P k y • b k) * ιₘ y) := by
  rw [weightV, sum_smul_generator_mul_ι]

namespace IsCliffordMonogenicHomogeneous

variable {ι : Type*} [Fintype ι] {p : ℕ} {P : ι → EuclideanPoint m → ℝ}
  {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
  (hb : LinearIndependent ℝ b)
include hP hb

/-- **`ℓ(P_p) = ∑ₖ ℓ(bₖ)Pₖ` is a solid harmonic of degree `p`.** -/
theorem isSolidHarmonic_weightT (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsSolidHarmonic p (weightT P b ℓ ∘ euclideanSpaceEquiv m) := by
  have hfun : weightT P b ℓ = fun x => ∑ k, ℓ (b k) * P k x := by
    funext x; simp only [weightT, map_sum, map_smul, smul_eq_mul, mul_comm]
  have hs : ∀ k, ContDiff ℝ ∞ fun x : EuclideanPoint m => ℓ (b k) * P k x := fun k =>
    contDiff_const.mul (hP.contDiff k)
  rw [hfun]
  refine isSolidHarmonic_comp (ContDiff.sum fun k _ => hs k) (fun t x => ?_) ?_
  · simp only [hP.homogeneous, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  · rw [hessianTrace_sum _ fun k _ => hs k]
    funext x
    simp only [Pi.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hessianTrace_const_mul (hP.contDiff k), hP.hessianTrace_eq_zero hb k]
    simp

end IsCliffordMonogenicHomogeneous

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
include hP

theorem contDiff_weightT (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ContDiff ℝ ∞ (weightT P 𝐠 ℓ) := (hP.dual_vector ℓ).1

theorem weightT_homogeneous (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (t : ℝ)
    (x : EuclideanPoint m) : weightT P 𝐠 ℓ (t • x) = t ^ p * weightT P 𝐠 ℓ x :=
  (hP.dual_vector ℓ).2.1 t x

/-- **`ℓ(P_p)` is a solid harmonic of degree `p`.** -/
theorem isSolidHarmonic_weightT (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsSolidHarmonic p (weightT P 𝐠 ℓ ∘ euclideanSpaceEquiv m) :=
  IsCliffordMonogenicHomogeneous.isSolidHarmonic_weightT hP
    linearIndependent_euclideanCliffordGenerator ℓ

theorem contDiff_weightW (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ContDiff ℝ ∞ (weightW P ℓ) := by
  have := hP.cliffordSmooth_sandwich
  unfold CliffordSmooth at this
  set L : EuclideanCliffordCoordinates m →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (ℓ ∘ₗ (euclideanCliffordCoordinateEquiv m).symm.toLinearMap)
  have hfun : weightW P ℓ =
      L ∘ fun x => euclideanCliffordCoordinateEquiv m (ιₘ x * (∑ k, P k x • 𝐠 k) * ιₘ x) := by
    funext x; simp [L, weightW]
  rw [hfun]; exact L.contDiff.comp this

theorem weightW_homogeneous (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (t : ℝ)
    (x : EuclideanPoint m) : weightW P ℓ (t • x) = t ^ (p + 2) * weightW P ℓ x := by
  rw [weightW, weightW, hP.sandwich_homogeneous, map_smul, smul_eq_mul]

/-- **The harmonic part of `ℓ(xP_px)` is a solid harmonic of degree `p + 2`.** -/
theorem isSolidHarmonic_harmonicPartW (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsSolidHarmonic (p + 2) (harmonicPartW p P ℓ ∘ euclideanSpaceEquiv m) :=
  isSolidHarmonic_comp (hP.sandwich_harmonicPart hm ℓ).1 (hP.sandwich_harmonicPart hm ℓ).2.1
    (hP.sandwich_harmonicPart hm ℓ).2.2

/-- `ℓ(xP_p)` is a solid harmonic of degree `p + 1`. -/
theorem isSolidHarmonic_weightU' (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsSolidHarmonic (p + 1) (weightU P 𝐠 ℓ ∘ euclideanSpaceEquiv m) :=
  IsCliffordMonogenicHomogeneous.isSolidHarmonic_weightU hP
    linearIndependent_euclideanCliffordGenerator ℓ

/-- `ℓ(P_px)` is a solid harmonic of degree `p + 1`. -/
theorem isSolidHarmonic_weightV' (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsSolidHarmonic (p + 1) (weightV P 𝐠 ℓ ∘ euclideanSpaceEquiv m) :=
  IsCliffordMonogenicHomogeneous.isSolidHarmonic_weightV hP
    linearIndependent_euclideanCliffordGenerator ℓ

/-- **`((λ + m)/2 − 1)_{p+2} W*_{λ,p} = ((λ + m)/2 + p)π^{p+1} ℓ(xP_px) T*_{λ−2}`** for every complex
`λ`, applied to `φ`. -/
theorem pochC_mul_sphericalWStarCoord (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (s : ℂ) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    pochC ((s + m) / 2 - 1) (p + 2) * sphericalWStarCoord m p P ℓ s φ =
      ((s + m) / 2 + p) * (Real.pi : ℂ) ^ (p + 1) *
        tStar (EuclideanSpace ℝ (Fin m)) (s - 2) (schwartzMul (weightW P ℓ ∘ euclideanSpaceEquiv m) φ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hπ : (Real.pi : ℂ) * (Real.pi : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast Real.pi_ne_zero)
  have hH := (hP.isSolidHarmonic_harmonicPartW hm ℓ).pochC_mul_solidHarmonicTStar (s - 2) φ
  have hT := (hP.isSolidHarmonic_weightT ℓ).pochC_mul_solidHarmonicTStar s φ
  simp only [finrank_euclideanSpace_fin] at hH hT
  rw [show (s - 2 + m) / 2 = (s + m) / 2 - 1 by ring] at hH
  have hpoch : pochC ((s + m) / 2 - 1) (p + 2) =
      ((s + m) / 2 - 1) * (pochC ((s + m) / 2) p * ((s + m) / 2 + p)) := by
    rw [pochC_succ', show (s + m) / 2 - 1 + 1 = (s + m) / 2 by ring, pochC_succ]
  have hR := tStar_schwartzMul_normSq hm (s - 2)
    (schwartzMul (weightT P 𝐠 ℓ ∘ euclideanSpaceEquiv m) φ)
  rw [show s - 2 + 2 = s by ring] at hR
  have hgW := hasTemperateGrowth_ofReal_comp (hP.contDiff_weightW ℓ) (hP.weightW_homogeneous ℓ)
  have hgT := hasTemperateGrowth_ofReal_comp (hP.contDiff_weightT ℓ) (hP.weightT_homogeneous ℓ)
  have hgH := (hP.isSolidHarmonic_harmonicPartW hm ℓ).hasTemperateGrowth_ofReal
  have hgN := hasTemperateGrowth_ofReal_comp (q := 2) (m := m) contDiff_euclideanNormSq
    fun t x => euclideanNormSq_smul t x
  have hsplit : schwartzMul (weightW P ℓ ∘ euclideanSpaceEquiv m) φ =
      schwartzMul (harmonicPartW p P ℓ ∘ euclideanSpaceEquiv m) φ +
        ((((m : ℝ) - 2) / ((m : ℝ) + 2 * p) : ℝ) : ℂ) •
          schwartzMul (euclideanNormSq ∘ euclideanSpaceEquiv m)
            (schwartzMul (weightT P 𝐠 ℓ ∘ euclideanSpaceEquiv m) φ) := by
    ext x
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [schwartzMul_apply hgW, schwartzMul_apply hgH, schwartzMul_apply hgN, schwartzMul_apply hgT]
    simp only [Function.comp_apply, harmonicPartW]
    push_cast
    ring
  rw [hsplit, map_add, map_smul, smul_eq_mul, sphericalWStarCoord, add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul]
  set c : ℂ := ((m : ℂ) - 2) / ((m : ℂ) + 2 * p)
  have hc : ((((m : ℝ) - 2) / ((m : ℝ) + 2 * p) : ℝ) : ℂ) = c := by simp [c]
  rw [hc]
  set z : ℂ := (s + m) / 2
  set X := solidHarmonicTStar (EuclideanSpace ℝ (Fin m)) (harmonicPartW p P ℓ ∘ euclideanSpaceEquiv m)
    (p + 2) (s - 2) φ
  set Y := sphericalTStarDual m p P 𝐠 ℓ s φ
  set A := tStar (EuclideanSpace ℝ (Fin m)) (s - 2)
    (schwartzMul (harmonicPartW p P ℓ ∘ euclideanSpaceEquiv m) φ)
  set B := tStar (EuclideanSpace ℝ (Fin m)) s (schwartzMul (weightT P 𝐠 ℓ ∘ euclideanSpaceEquiv m) φ)
  set C := tStar (EuclideanSpace ℝ (Fin m)) (s - 2) (schwartzMul (euclideanNormSq ∘ euclideanSpaceEquiv m)
    (schwartzMul (weightT P 𝐠 ℓ ∘ euclideanSpaceEquiv m) φ))
  have hR' : (Real.pi : ℂ) * C = (z - 1) * B := by
    rw [hR]; simp only [z]; field_simp; ring
  linear_combination ((z + p) / (Real.pi : ℂ)) * hH + (c * Y) * hpoch +
    (c * (z - 1) * (z + p)) * hT + (-(c * (z + p) * (Real.pi : ℂ) ^ p)) * hR' +
    ((z + p) * (Real.pi : ℂ) ^ (p + 1) * A) * hπ

end IsVectorMonogenicHomogeneous

/-! ## Multiplication by `x` -/

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
include hP

/-- `λ ↦ W*_{λ,p}` is entire, on each Schwartz function. -/
theorem differentiable_sphericalWStarCoord (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Differentiable ℂ (fun s => sphericalWStarCoord m p P ℓ s φ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  simp only [sphericalWStarCoord, add_apply, smul_apply, smul_eq_mul]
  refine Differentiable.add (Differentiable.mul (by fun_prop) ?_)
    ((hP.isSolidHarmonic_weightT ℓ).differentiable_solidHarmonicTStar φ |>.const_mul _)
  exact ((hP.isSolidHarmonic_harmonicPartW hm ℓ).differentiable_solidHarmonicTStar φ).comp
    (differentiable_id.sub_const 2)

/-- **[BDKD06b, Proposition 3.6 (i)]: `xW*_{λ,p} = −(λ + m + 2p)/(2π) V*_{λ+1,p}`** for every
complex `λ`, read through every `ℓ`. -/
theorem cliffordMulLeftX_sphericalWStar (hm : 0 < m) (s : ℂ) :
    cliffordMulLeftX (fun ℓ => sphericalWStarCoord m p P ℓ s) = fun ℓ =>
      (-(s + m + 2 * p) / (2 * Real.pi)) • sphericalVStarCoord m p P 𝐠 ℓ (s + 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hπ0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  funext ℓ
  ext φ
  simp only [cliffordMulLeftX, sum_apply, innerCoordMul_apply, smul_apply, smul_eq_mul]
  refine eq_of_mul_eq_of_ne_zero_Ioo (c := fun s => pochC ((s + m) / 2 - 1) (p + 2))
    (f := fun s => ∑ j, sphericalWStarCoord m p P (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)) s
      (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) φ))
    (g := fun s => -(s + m + 2 * p) / (2 * Real.pi) * sphericalVStarCoord m p P 𝐠 ℓ (s + 1) φ)
    (Differentiable.fun_sum fun j _ => hP.differentiable_sphericalWStarCoord hm _ _)
    (Differentiable.mul (by fun_prop) (((hP.isSolidHarmonic_weightV' ℓ).differentiable_solidHarmonicTStar
      φ).comp ((differentiable_id.add_const 1).sub_const 1)))
    (fun x h1 _ => pochC_ne_zero_of_re_pos (by simpa using re_div_two_sub_one_add_pos h1 0 le_rfl m) _)
    (fun s => ?_) s
  rw [Finset.mul_sum]
  simp_rw [hP.pochC_mul_sphericalWStarCoord hm]
  rw [← Finset.mul_sum, ← map_sum]
  have hV := (hP.isSolidHarmonic_weightV' ℓ).pochC_mul_solidHarmonicTStar s φ
  simp only [finrank_euclideanSpace_fin] at hV
  have hpoch : pochC ((s + m) / 2 - 1) (p + 2) = ((s + m) / 2 - 1) * pochC ((s + m) / 2) (p + 1) := by
    rw [pochC_succ', show (s + m) / 2 - 1 + 1 = (s + m) / 2 by ring]
  have hgV := (hP.isSolidHarmonic_weightV' ℓ).hasTemperateGrowth_ofReal
  have hgN := hasTemperateGrowth_ofReal_comp (q := 2) (m := m) contDiff_euclideanNormSq
    fun t x => euclideanNormSq_smul t x
  have hsum : ∑ j, schwartzMul (weightW P (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)) ∘ euclideanSpaceEquiv m)
      (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) φ) =
      (-1 : ℂ) • schwartzMul (euclideanNormSq ∘ euclideanSpaceEquiv m)
        (schwartzMul (weightV P 𝐠 ℓ ∘ euclideanSpaceEquiv m) φ) := by
    ext x
    rw [sum_apply, smul_apply, smul_eq_mul, schwartzMul_apply hgN, schwartzMul_apply hgV]
    simp_rw [schwartzMul_apply (hasTemperateGrowth_ofReal_comp (hP.contDiff_weightW _)
      (hP.weightW_homogeneous _)), smulLeftCLM_inner_apply, inner_single_one_right]
    set y := euclideanSpaceEquiv m x
    have h : ∑ j, y j * (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)) (ιₘ y * (∑ k, P k y • 𝐠 k) * ιₘ y) =
        -euclideanNormSq y * ℓ ((∑ k, P k y • 𝐠 k) * ιₘ y) := by
      rw [sum_coord_mul_dual_mulLeft, show ιₘ y * (ιₘ y * (∑ k, P k y • 𝐠 k) * ιₘ y) =
        (ιₘ y * ιₘ y) * ((∑ k, P k y • 𝐠 k) * ιₘ y) by noncomm_ring,
        ι_mul_ι_self_eq_neg_sq_euclideanNorm, sq_euclideanNorm, smul_mul_assoc, one_mul, map_smul,
        smul_eq_mul]
    have h' : ∑ j, ((y j : ℝ) : ℂ) * (((ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j))
        (ιₘ y * (∑ k, P k y • 𝐠 k) * ιₘ y) : ℝ) : ℂ) =
        ((-euclideanNormSq y * ℓ ((∑ k, P k y • 𝐠 k) * ιₘ y) : ℝ) : ℂ) := by
      rw [← h]; push_cast; rfl
    simp only [Function.comp_apply, weightW, weightV_eq_dual]
    rw [show ∑ j, (((ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)) (ιₘ y * (∑ k, P k y • 𝐠 k) * ιₘ y) : ℝ) : ℂ) *
        ((x j : ℂ) * φ x) = (∑ j, ((y j : ℝ) : ℂ) * (((ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j))
          (ιₘ y * (∑ k, P k y • 𝐠 k) * ιₘ y) : ℝ) : ℂ)) * φ x by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simp only [y, euclideanSpaceEquiv_apply_coord]; ring,
      h']
    push_cast
    ring
  rw [hsum, map_smul, smul_eq_mul, tStar_schwartzMul_normSq hm, show s - 2 + 2 = s by ring,
    hpoch]
  rw [show sphericalVStarCoord m p P 𝐠 ℓ (s + 1) φ = solidHarmonicTStar (EuclideanSpace ℝ (Fin m))
    (weightV P 𝐠 ℓ ∘ euclideanSpaceEquiv m) (p + 1) s φ by
      simp only [sphericalVStarCoord, show s + 1 - 1 = s by ring]]
  linear_combination ((s + m + 2 * p) / (2 * Real.pi) * ((s + m) / 2 - 1)) * hV

/-- **[BDKD06b, Lemma 4.1 (i)]: `U*_{λ,p}x = W*_{λ+1,p}`** for every complex `λ`, read through every
`ℓ`. -/
theorem cliffordMulRightX_sphericalUStar (hm : 0 < m) (s : ℂ) :
    cliffordMulRightX (fun ℓ => sphericalUStarCoord m p P 𝐠 ℓ s) = fun ℓ =>
      sphericalWStarCoord m p P ℓ (s + 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  funext ℓ
  ext φ
  simp only [cliffordMulRightX, sum_apply, innerCoordMul_apply]
  refine eq_of_mul_eq_of_ne_zero_Ioo (c := fun s => pochC ((s + 1 + m) / 2 - 1) (p + 2))
    (f := fun s => ∑ j, sphericalUStarCoord m p P 𝐠 (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) s
      (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) φ))
    (g := fun s => sphericalWStarCoord m p P ℓ (s + 1) φ)
    (Differentiable.fun_sum fun j _ =>
      ((hP.isSolidHarmonic_weightU' _).differentiable_solidHarmonicTStar _).comp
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
      sphericalUStarCoord m p P 𝐠 (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) s
        (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) φ) =
      (Real.pi : ℂ) ^ (p + 1) * tStar (EuclideanSpace ℝ (Fin m)) (s - 1)
        (schwartzMul (weightU P 𝐠 (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) ∘ euclideanSpaceEquiv m)
          (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ))
            φ)) := fun j => by
    have h := (hP.isSolidHarmonic_weightU' (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j))).pochC_mul_solidHarmonicTStar
      (s - 1) (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ))
        φ)
    simpa only [finrank_euclideanSpace_fin] using h
  have hsum : ∑ j, schwartzMul (weightU P 𝐠 (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) ∘ euclideanSpaceEquiv m)
      (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) φ) =
      schwartzMul (weightW P ℓ ∘ euclideanSpaceEquiv m) φ := by
    ext x
    rw [sum_apply, schwartzMul_apply (hasTemperateGrowth_ofReal_comp (hP.contDiff_weightW ℓ)
      (hP.weightW_homogeneous ℓ))]
    simp_rw [schwartzMul_apply (hP.isSolidHarmonic_weightU' _).hasTemperateGrowth_ofReal,
      smulLeftCLM_inner_apply, inner_single_one_right]
    set y := euclideanSpaceEquiv m x
    have h := sum_coord_mul_dual_mulRight ℓ (ιₘ y * ∑ k, P k y • 𝐠 k) y
    have h' : ∑ j, ((y j : ℝ) : ℂ) * (((ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j))
        (ιₘ y * ∑ k, P k y • 𝐠 k) : ℝ) : ℂ) = ((ℓ (ιₘ y * (∑ k, P k y • 𝐠 k) * ιₘ y) : ℝ) : ℂ) := by
      rw [← h]; push_cast; rfl
    simp only [Function.comp_apply, weightW, weightU_eq_dual]
    rw [show ∑ j, (((ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) (ιₘ y * ∑ k, P k y • 𝐠 k) : ℝ) : ℂ) *
        ((x j : ℂ) * φ x) = (∑ j, ((y j : ℝ) : ℂ) * (((ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j))
          (ιₘ y * ∑ k, P k y • 𝐠 k) : ℝ) : ℂ)) * φ x by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simp only [y, euclideanSpaceEquiv_apply_coord]; ring,
      h']
  have hlhs : pochC ((s + 1 + m) / 2 - 1) (p + 2) *
      ∑ j, sphericalUStarCoord m p P 𝐠 (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) s
        (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) φ) =
      ((s - 1 + m) / 2 + (p + 1 : ℕ)) * (Real.pi : ℂ) ^ (p + 1) *
        tStar (EuclideanSpace ℝ (Fin m)) (s - 1) (schwartzMul (weightW P ℓ ∘ euclideanSpaceEquiv m) φ) := by
    rw [← hsum, map_sum, Finset.mul_sum, Finset.mul_sum, hpoch]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination ((s - 1 + m) / 2 + (p + 1 : ℕ)) * hU j
  rw [← Finset.mul_sum, hlhs, show s + 1 - 2 = s - 1 by ring]
  push_cast; ring

end IsVectorMonogenicHomogeneous

namespace IsCliffordMonogenicHomogeneous

variable {ι : Type*} [Fintype ι] {p : ℕ} {P : ι → EuclideanPoint m → ℝ}
  {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
  (hb : LinearIndependent ℝ b)
include hP hb

/-- **`xT*_{λ,p} = ((λ + m)/2 + p)/π U*_{λ+1,p}`** for every complex `λ`, read through every `ℓ`
([BDKD06, §5], [BDeS04b, Lemma 3.3]). -/
theorem cliffordMulLeftX_sphericalTStar (hm : 0 < m) (s : ℂ) :
    cliffordMulLeftX (fun ℓ => sphericalTStarDual m p P b ℓ s) = fun ℓ =>
      (((s + m) / 2 + p) / Real.pi) • sphericalUStarCoord m p P b ℓ (s + 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hπ : (Real.pi : ℂ) * (Real.pi : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast Real.pi_ne_zero)
  funext ℓ
  ext φ
  simp only [cliffordMulLeftX, sum_apply, innerCoordMul_apply, smul_apply, smul_eq_mul]
  refine eq_of_mul_eq_of_ne_zero_Ioo (c := fun s => pochC ((s + m) / 2) (p + 1))
    (f := fun s => ∑ j, sphericalTStarDual m p P b (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)) s
      (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) φ))
    (g := fun s => ((s + m) / 2 + p) / Real.pi * sphericalUStarCoord m p P b ℓ (s + 1) φ)
    (Differentiable.fun_sum fun j _ =>
      (hP.isSolidHarmonic_weightT hb _).differentiable_solidHarmonicTStar _)
    (Differentiable.mul (by fun_prop) (((hP.isSolidHarmonic_weightU hb ℓ).differentiable_solidHarmonicTStar
      φ).comp ((differentiable_id.add_const 1).sub_const 1)))
    (fun x h1 _ => pochC_ne_zero_of_re_pos (by
      rw [show ((x : ℂ) + m) / 2 = (((x + m) / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith) _) (fun s => ?_) s
  have hpoch : pochC ((s + m) / 2) (p + 1) = pochC ((s + m) / 2) p * ((s + m) / 2 + p) :=
    pochC_succ _ _
  have hT : ∀ j, pochC ((s + m) / 2) p *
      sphericalTStarDual m p P b (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)) s
        (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) φ) =
      (Real.pi : ℂ) ^ p * tStar (EuclideanSpace ℝ (Fin m)) s
        (schwartzMul (weightT P b (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)) ∘ euclideanSpaceEquiv m)
          (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ))
            φ)) := fun j => by
    have h := (hP.isSolidHarmonic_weightT hb (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j))).pochC_mul_solidHarmonicTStar
      s (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) φ)
    simpa only [finrank_euclideanSpace_fin] using h
  have hU := (hP.isSolidHarmonic_weightU hb ℓ).pochC_mul_solidHarmonicTStar s φ
  simp only [finrank_euclideanSpace_fin] at hU
  have hsum : ∑ j, schwartzMul (weightT P b (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)) ∘ euclideanSpaceEquiv m)
      (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) φ) =
      schwartzMul (weightU P b ℓ ∘ euclideanSpaceEquiv m) φ := by
    ext x
    rw [sum_apply, schwartzMul_apply (hP.isSolidHarmonic_weightU hb ℓ).hasTemperateGrowth_ofReal]
    simp_rw [schwartzMul_apply (hP.isSolidHarmonic_weightT hb _).hasTemperateGrowth_ofReal,
      smulLeftCLM_inner_apply, inner_single_one_right]
    set y := euclideanSpaceEquiv m x
    have h := sum_coord_mul_dual_mulLeft ℓ (∑ k, P k y • b k) y
    have h' : ∑ j, ((y j : ℝ) : ℂ) * (((ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j))
        (∑ k, P k y • b k) : ℝ) : ℂ) = ((ℓ (ιₘ y * ∑ k, P k y • b k) : ℝ) : ℂ) := by
      rw [← h]; push_cast; rfl
    simp only [Function.comp_apply, weightT, weightU_eq_dual]
    rw [show ∑ j, (((ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)) (∑ k, P k y • b k) : ℝ) : ℂ) *
        ((x j : ℂ) * φ x) = (∑ j, ((y j : ℝ) : ℂ) * (((ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j))
          (∑ k, P k y • b k) : ℝ) : ℂ)) * φ x by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simp only [y, euclideanSpaceEquiv_apply_coord]; ring,
      h']
  have hlhs : pochC ((s + m) / 2) (p + 1) *
      ∑ j, sphericalTStarDual m p P b (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)) s
        (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) φ) =
      ((s + m) / 2 + p) * (Real.pi : ℂ) ^ p *
        tStar (EuclideanSpace ℝ (Fin m)) s (schwartzMul (weightU P b ℓ ∘ euclideanSpaceEquiv m) φ) := by
    rw [← hsum, map_sum, Finset.mul_sum, Finset.mul_sum, hpoch]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination ((s + m) / 2 + p) * hT j
  rw [hlhs, show sphericalUStarCoord m p P b ℓ (s + 1) φ = solidHarmonicTStar (EuclideanSpace ℝ (Fin m))
    (weightU P b ℓ ∘ euclideanSpaceEquiv m) (p + 1) s φ by
      simp only [sphericalUStarCoord, show s + 1 - 1 = s by ring]]
  linear_combination (-((s + m) / 2 + p) / (Real.pi : ℂ)) * hU +
    (-((s + m) / 2 + p) * (Real.pi : ℂ) ^ p * tStar (EuclideanSpace ℝ (Fin m)) s
      (schwartzMul (weightU P b ℓ ∘ euclideanSpaceEquiv m) φ)) * hπ

end IsCliffordMonogenicHomogeneous

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
include hP

/-! ## The Fourier spectra -/

/-- **[BDKD06b, Theorem 4.3], entire form: `λF[W*_{λ,p}] = i^{−p}((λ + m + 2p)W*_{−λ−m−2p,p} −
(m − 2)T*_{−λ−m−2p,p})`** for every complex `λ`, read through every `ℓ`. -/
theorem fourier_sphericalWStarCoord_mul (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (s : ℂ) :
    s • 𝓕 (sphericalWStarCoord m p P ℓ s) = ((-Complex.I) ^ p) •
      ((s + m + 2 * p) • sphericalWStarCoord m p P ℓ (-s - m - 2 * p) -
        ((m : ℂ) - 2) • sphericalTStarDual m p P 𝐠 ℓ (-s - m - 2 * p)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hH := (hP.isSolidHarmonic_harmonicPartW hm ℓ).fourier_solidHarmonicTStar (s - 2)
  have hT := (hP.isSolidHarmonic_weightT ℓ).fourier_solidHarmonicTStar s
  simp only [finrank_euclideanSpace_fin] at hH hT
  rw [show -(s - 2) - (m : ℂ) - 2 * ((p + 2 : ℕ) : ℂ) = (-s - m - 2 * p) - 2 by push_cast; ring]
    at hH
  have hI : (-Complex.I) ^ (p + 2) = -(-Complex.I) ^ p := by
    rw [pow_add]; simp
  rw [hI] at hH
  simp only [sphericalWStarCoord, FourierTransform.fourier_add, FourierTransform.fourier_smul]
  rw [hH, show 𝓕 (sphericalTStarDual m p P 𝐠 ℓ s) = _ from hT]
  have hmp : ((m : ℂ) + 2 * p) ≠ 0 := by
    have : (0 : ℝ) < (m : ℝ) + 2 * p := by have : (0 : ℝ) < m := by exact_mod_cast hm
                                           positivity
    exact_mod_cast this.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  ext φ
  simp only [smul_apply, add_apply, sub_apply, smul_eq_mul]
  field_simp
  ring

/-- **[BDKD06b, Theorem 4.3]**: for `λ ≠ 0`, `F[W*_{λ,p}] = i^{−p−2}(1/λ)((m − 2)T*_{−λ−m−2p,p} −
(λ + m + 2p)W*_{−λ−m−2p,p})`, read through every `ℓ`. -/
theorem fourier_sphericalWStarCoord (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    {s : ℂ} (hs : s ≠ 0) :
    𝓕 (sphericalWStarCoord m p P ℓ s) = ((-Complex.I) ^ (p + 2) * s⁻¹) •
      (((m : ℂ) - 2) • sphericalTStarDual m p P 𝐠 ℓ (-s - m - 2 * p) -
        (s + m + 2 * p) • sphericalWStarCoord m p P ℓ (-s - m - 2 * p)) := by
  have h := hP.fourier_sphericalWStarCoord_mul hm ℓ s
  have hI : (-Complex.I) ^ (p + 2) = -(-Complex.I) ^ p := by
    rw [pow_add]; simp
  calc 𝓕 (sphericalWStarCoord m p P ℓ s) = s⁻¹ • (s • 𝓕 (sphericalWStarCoord m p P ℓ s)) := by
        rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
    _ = _ := by
        rw [h, hI]
        ext φ
        simp only [smul_apply, sub_apply, smul_eq_mul]
        ring

/-- **[BDKD06b, Proposition 3.7]: `∂W*_{λ,p} = −(m − 2)U*_{λ−1,p} − (λ + m + 2p)V*_{λ−1,p}`** for
every complex `λ`, read through every `ℓ`. -/
theorem cliffordDiracLeft_sphericalWStar (hm : 0 < m) (s : ℂ) :
    cliffordDiracLeft (fun ℓ => sphericalWStarCoord m p P ℓ s) = fun ℓ =>
      (-((m : ℂ) - 2)) • sphericalUStarCoord m p P 𝐠 ℓ (s - 1) -
        (s + m + 2 * p) • sphericalVStarCoord m p P 𝐠 ℓ (s - 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  funext ℓ
  have key : ∀ s : ℂ, s • cliffordDiracLeft (fun ℓ => sphericalWStarCoord m p P ℓ s) ℓ =
      s • ((-((m : ℂ) - 2)) • sphericalUStarCoord m p P 𝐠 ℓ (s - 1) -
        (s + m + 2 * p) • sphericalVStarCoord m p P 𝐠 ℓ (s - 1)) := by
    intro s
    apply tempered_eq_of_fourier_eq
    rw [FourierTransform.fourier_smul, FourierTransform.fourier_smul, fourier_cliffordDiracLeft,
      smul_comm s, smul_cliffordMulLeftX]
    simp_rw [hP.fourier_sphericalWStarCoord_mul hm]
    rw [← smul_cliffordMulLeftX, cliffordMulLeftX_smul_sub_smul,
      congrFun (hP.cliffordMulLeftX_sphericalWStar hm (-s - m - 2 * p)) ℓ,
      congrFun (IsCliffordMonogenicHomogeneous.cliffordMulLeftX_sphericalTStar hP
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
    (f := fun s => cliffordDiracLeft (fun ℓ => sphericalWStarCoord m p P ℓ s) ℓ φ)
    (g := fun s => ((-((m : ℂ) - 2)) • sphericalUStarCoord m p P 𝐠 ℓ (s - 1) -
        (s + m + 2 * p) • sphericalVStarCoord m p P 𝐠 ℓ (s - 1)) φ)
    (differentiable_cliffordDiracLeft (A := fun s ℓ => sphericalWStarCoord m p P ℓ s)
      (fun ℓ ψ => hP.differentiable_sphericalWStarCoord hm ℓ ψ) ℓ φ) ?_
    (fun x h1 _ => by exact_mod_cast (show x ≠ 0 by linarith)) (fun s => ?_) s
  · simp only [sub_apply, smul_apply, smul_eq_mul]
    refine Differentiable.sub (Differentiable.const_mul ?_ _) (Differentiable.mul (by fun_prop) ?_)
    · exact ((hP.isSolidHarmonic_weightU' ℓ).differentiable_solidHarmonicTStar φ).comp
        ((differentiable_id.sub_const 1).sub_const 1)
    · exact ((hP.isSolidHarmonic_weightV' ℓ).differentiable_solidHarmonicTStar φ).comp
        ((differentiable_id.sub_const 1).sub_const 1)
  · have := congrArg (fun T : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ) => T φ) (key s)
    simpa only [smul_apply, smul_eq_mul] using this

/-- **[BDKD06b, Lemma 4.1 (ii)], entire form: `(λ + m + 2p − 1)U*_{λ,p}∂ = 2π((m − 2)T*_{λ−1,p} +
(λ − 1)W*_{λ−1,p})`** for every complex `λ`, read through every `ℓ`. -/
theorem cliffordDiracRight_sphericalUStar_mul (hm : 0 < m) (s : ℂ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    (s + m + 2 * p - 1) • cliffordDiracRight (fun ℓ => sphericalUStarCoord m p P 𝐠 ℓ s) ℓ =
      (2 * Real.pi : ℂ) • (((m : ℂ) - 2) • sphericalTStarDual m p P 𝐠 ℓ (s - 1) +
        (s - 1) • sphericalWStarCoord m p P ℓ (s - 1)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  apply tempered_eq_of_fourier_eq
  rw [FourierTransform.fourier_smul, FourierTransform.fourier_smul, fourier_cliffordDiracRight,
    FourierTransform.fourier_add, FourierTransform.fourier_smul, FourierTransform.fourier_smul,
    hP.fourier_sphericalWStarCoord_mul hm,
    (hP.isSolidHarmonic_weightT ℓ).fourier_solidHarmonicTStar]
  simp only [IsCliffordMonogenicHomogeneous.fourier_sphericalUStarCoord hP
    linearIndependent_euclideanCliffordGenerator hm]
  rw [← smul_cliffordMulRightX,
    congrFun (hP.cliffordMulRightX_sphericalUStar hm (-s - m - 2 * p)) ℓ]
  simp only [finrank_euclideanSpace_fin]
  rw [show -(s - 1) - (m : ℂ) - 2 * p = -s - m - 2 * p + 1 by ring]
  have hI : (-Complex.I) ^ (p + 1) = (-Complex.I) ^ p * (-Complex.I) := pow_succ _ _
  rw [hI]
  ext φ
  simp only [smul_apply, add_apply, sub_apply, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **[BDKD06b, Lemma 4.1 (ii)]**: for `λ ≠ −m − 2p + 1`, `U*_{λ,p}∂ = 2π/(λ + m + 2p − 1)
((m − 2)T*_{λ−1,p} + (λ − 1)W*_{λ−1,p})`, read through every `ℓ`. -/
theorem cliffordDiracRight_sphericalUStar (hm : 0 < m) {s : ℂ} (hs : s ≠ -m - 2 * p + 1) :
    cliffordDiracRight (fun ℓ => sphericalUStarCoord m p P 𝐠 ℓ s) = fun ℓ =>
      (2 * Real.pi / (s + m + 2 * p - 1) : ℂ) •
        (((m : ℂ) - 2) • sphericalTStarDual m p P 𝐠 ℓ (s - 1) +
          (s - 1) • sphericalWStarCoord m p P ℓ (s - 1)) := by
  have hne : s + m + 2 * p - 1 ≠ 0 := fun h => hs (by linear_combination h)
  funext ℓ
  have h := hP.cliffordDiracRight_sphericalUStar_mul hm s ℓ
  rw [div_eq_mul_inv, mul_comm, ← smul_smul, ← h, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- **[BDKD06b, Remark 4.2]**: `(m + 2p)W*_{−m−2p,p} − (m − 2)T*_{−m−2p,p} = 0`, read through every
`ℓ`. -/
theorem sphericalWStarCoord_neg (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ((m : ℂ) + 2 * p) • sphericalWStarCoord m p P ℓ (-m - 2 * p) -
      ((m : ℂ) - 2) • sphericalTStarDual m p P 𝐠 ℓ (-m - 2 * p) = 0 := by
  have h := hP.fourier_sphericalWStarCoord_mul hm ℓ 0
  simp only [neg_zero, zero_sub, zero_add] at h
  have hI : (-Complex.I) ^ p ≠ 0 := pow_ne_zero _ (by simp)
  ext φ
  have h' := congrArg (fun T : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ) => T φ) h
  simp only [smul_apply, smul_eq_mul, zero_mul] at h'
  simpa [hI] using h'.symm

end IsVectorMonogenicHomogeneous

/-! ## The normalization on test functions -/

section Normalization

variable {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
include hφ hcs

/-- `⟨Fp r₊^ν, rᵉM_{w + cw'}[φ]⟩ = ⟨Fp r₊^ν, rᵉM_w[φ]⟩ + c⟨Fp r₊^ν, rᵉM_{w'}[φ]⟩` for complex `ν` off
the poles. -/
theorem weightedFinitePartCont_add_mul {e : ℕ} {w w' : EuclideanPoint m → ℝ} (hw : Continuous w)
    (hw' : Continuous w') (c : ℝ) {ν : ℂ} (hν : ∀ n : ℕ, ν ≠ -(n : ℂ) - 1) :
    weightedFinitePartCont m e (fun y => w y + c * w' y) φ ν =
      weightedFinitePartCont m e w φ ν + c * weightedFinitePartCont m e w' φ ν := by
  have hw'' : Continuous fun y => w y + c * w' y := hw.add (continuous_const.mul hw')
  have hP : (Set.range fun n : ℕ => -(n : ℂ) - 1).Countable := Set.countable_range _
  refine eqOn_compl_of_eqOn_real_Ioo hP
    (f := fun ν => weightedFinitePartCont m e (fun y => w y + c * w' y) φ ν)
    (g := fun ν => weightedFinitePartCont m e w φ ν + c * weightedFinitePartCont m e w' φ ν)
    (fun ν hν => analyticAt_weightedFinitePartCont hφ hcs hw'' e
      (fun n h => hν ⟨n, h.symm⟩))
    (fun ν hν => (analyticAt_weightedFinitePartCont hφ hcs hw e (fun n h => hν ⟨n, h.symm⟩)).add
      (analyticAt_const.mul (analyticAt_weightedFinitePartCont hφ hcs hw' e
        (fun n h => hν ⟨n, h.symm⟩))))
    (a := 0) (b := 1) zero_lt_one (fun x hx _ ⟨n, hn⟩ => by
      have := congrArg Complex.re hn
      simp at this
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith) (fun x hx _ => ?_) (fun ⟨n, hn⟩ => hν n hn.symm)
  have hx : ∀ n : ℕ, 0 < n → x ≠ -(n : ℝ) := fun n hn h => by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    linarith
  rw [weightedFinitePartCont_ofReal_of_ne hφ hcs hw'' e hx,
    weightedFinitePartCont_ofReal_of_ne hφ hcs hw e hx,
    weightedFinitePartCont_ofReal_of_ne hφ hcs hw' e hx,
    show (fun y => w y + c * w' y) = w + c • w' from funext fun y => by simp,
    weightedFinitePart_add hφ hcs e x hw (hw'.const_smul c),
    weightedFinitePart_smul hφ hcs e x c hw']
  push_cast; ring

omit hφ hcs in
/-- `⟨Fp r₊^ν, rᵉM_w[φ]⟩` sees `w` only on the sphere. -/
theorem weightedFinitePartCont_congr {e : ℕ} {w w' : EuclideanPoint m → ℝ}
    (h : ∀ u : unitSphere m, w (euclideanSpaceEquiv m u) = w' (euclideanSpaceEquiv m u)) (ν : ℂ) :
    weightedFinitePartCont m e w φ ν = weightedFinitePartCont m e w' φ ν := by
  rw [weightedFinitePartCont, weightedFinitePartCont, sphereIntegralRadialWeight_congr h]

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
include hP

/-- **The normalization of `T*_{λ,p}` off the poles of the finite part**, coordinate `ℓ`:
`ℓ(T*_{λ,p}) = π^{(λ+m)/2+p}/Γ((λ+m)/2+p) ⟨Fp r₊^{λ+m−1+p_e}, rᵉM_{ℓ(P_p)}[φ]⟩`. -/
theorem sphericalTStarDual_testSchwartz (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    {s : ℂ} (hs : ∀ n : ℕ, s + m - 1 + ((2 * (p / 2) : ℕ) : ℂ) ≠ -(n : ℂ) - 1) :
    sphericalTStarDual m p P 𝐠 ℓ s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p) *
        weightedFinitePartCont m (p % 2) (weightT P 𝐠 ℓ) φ (s + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) := by
  have hc : ((m : ℂ) - 1 + p - ((p % 2 : ℕ) : ℂ)) = m - 1 + ((2 * (p / 2) : ℕ) : ℂ) := by
    linear_combination -natCast_two_mul_div_two_add_mod_two (R := ℂ) p
  have h := solidHarmonicTStar_testSchwartz_eq_weightedFinitePartCont hφ hcs hm (Nat.mod_le p 2)
    (hP.contDiff_weightT ℓ).continuous (hP.weightT_homogeneous ℓ) (hP.isSolidHarmonic_weightT ℓ)
    (s := s) (fun n => by rw [hc, ← add_assoc, ← add_sub_assoc]; exact hs n)
  rw [hc, ← add_assoc, ← add_sub_assoc] at h
  exact h

/-- **The normalization off the poles of the finite part** [BDKD06b, §3], complex `λ`, coordinate
`ℓ`: `ℓ(W*_{λ,p}) = π^{(λ+m)/2+p}/Γ((λ+m)/2+p) ⟨Fp r₊^{λ+m−1+p_e}, rᵉM_{ℓ(xP_px)}[φ]⟩`, the
continuation of `a_m⟨Fp r₊^{μ+p_e}, Σ²_p[φ]⟩`. -/
theorem sphericalWStarCoord_testSchwartz (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {s : ℂ}
    (hs : ∀ n : ℕ, s + m - 1 + ((2 * (p / 2) : ℕ) : ℂ) ≠ -(n : ℂ) - 1) :
    sphericalWStarCoord m p P ℓ s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p) *
        weightedFinitePartCont m (p % 2) (weightW P ℓ) φ (s + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) := by
  have hc : ((m : ℂ) - 1 + ((p + 2 : ℕ) : ℂ) - ((p % 2 : ℕ) : ℂ)) =
      m - 1 + ((2 * (p / 2) : ℕ) : ℂ) + 2 := by
    have := natCast_two_mul_div_two_add_mod_two (R := ℂ) p
    push_cast at this ⊢
    linear_combination -this
  obtain ⟨g1, g2, -⟩ := hP.sandwich_harmonicPart hm ℓ
  have hH := solidHarmonicTStar_testSchwartz_eq_weightedFinitePartCont hφ hcs hm
    (q := p + 2) (e := p % 2) (by have := Nat.mod_le p 2; omega) (w := harmonicPartW p P ℓ)
    g1.continuous g2 (hP.isSolidHarmonic_harmonicPartW hm ℓ) (s := s - 2)
    (fun n => by rw [hc]; rw [show s - 2 + (↑m - 1 + ↑(2 * (p / 2)) + 2) =
      s + ↑m - 1 + ↑(2 * (p / 2)) by ring]; exact hs n)
  rw [hc, show s - 2 + (↑m - 1 + ↑(2 * (p / 2)) + 2) = s + ↑m - 1 + ↑(2 * (p / 2)) by ring,
    show s - 2 + 2 * ((p + 2 : ℕ) : ℂ) = s + 2 * p + 2 by push_cast; ring] at hH
  have hT := hP.sphericalTStarDual_testSchwartz hφ hcs hm ℓ hs
  have hN := radialNormalizer_add_two_mul (V := EuclideanSpace ℝ (Fin m)) (s + 2 * p)
  simp only [finrank_euclideanSpace_fin] at hN
  have hlin := weightedFinitePartCont_add_mul hφ hcs (e := p % 2) (w := harmonicPartW p P ℓ)
    g1.continuous
    (hP.contDiff_weightT ℓ).continuous (((m : ℝ) - 2) / ((m : ℝ) + 2 * p)) hs
  have hcongr : weightedFinitePartCont m (p % 2) (fun y => harmonicPartW p P ℓ y +
      (((m : ℝ) - 2) / ((m : ℝ) + 2 * p)) * weightT P 𝐠 ℓ y) φ =
      weightedFinitePartCont m (p % 2) (weightW P ℓ) φ := by
    funext ν
    refine weightedFinitePartCont_congr (fun u => ?_) ν
    simp only [harmonicPartW, euclideanNormSq, sum_sq_euclideanSpaceEquiv u]
    ring
  rw [hcongr] at hlin
  rw [sphericalWStarCoord, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hH, hT, hlin]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hmp : ((m : ℂ) + 2 * p) ≠ 0 := by
    have : (0 : ℝ) < (m : ℝ) + 2 * p := by
      have : (0 : ℝ) < m := by exact_mod_cast hm
      positivity
    exact_mod_cast this.ne'
  have hπ' : (Real.pi : ℂ) * (Real.pi : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hπ
  set A := weightedFinitePartCont m (p % 2) (harmonicPartW p P ℓ) φ (s + ↑m - 1 + ↑(2 * (p / 2)))
  set B := weightedFinitePartCont m (p % 2) (weightT P 𝐠 ℓ) φ (s + ↑m - 1 + ↑(2 * (p / 2)))
  push_cast
  rw [show ((s + m) / 2 + p) = (s + 2 * p + m) / 2 by ring]
  linear_combination (A / (Real.pi : ℂ)) * hN +
    (radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p) * A) * hπ'

end IsVectorMonogenicHomogeneous

end Normalization

/-! ## The Taylor coefficients of `Σ²_p[φ]` and the poles -/

section Taylor

/-- `Δʲ(f + cg) = Δʲf + cΔʲg`. -/
theorem hessianTrace_iterate_add_const_mul {f g : EuclideanPoint m → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (c : ℝ) (j : ℕ) :
    hessianTrace^[j] (fun y => f y + c * g y) =
      fun y => hessianTrace^[j] f y + c * hessianTrace^[j] g y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, hessianTrace_add_const_mul
      (contDiff_hessianTrace_iterate hf j) (contDiff_hessianTrace_iterate hg j)]
    funext y
    simp only [Function.iterate_succ_apply']

variable {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
include hφ

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
include hP

/-- **`Δᴺ⁺¹(ℓ(xP_px)φ)(0) = Δᴺ⁺¹(Hφ)(0) + (m − 2)/(m + 2p) 2(N + 1)(m + 2N) Δᴺ(ℓ(P_p)φ)(0)`**, from
`xP_px = H + (m − 2)/(m + 2p) r²P_p`, i.e. `x²∂^{2N+2}δ = 2(N + 1)(m + 2N)∂^{2N}δ`. -/
theorem hessianTrace_iterate_weightW_mul_apply_zero (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (N : ℕ) :
    hessianTrace^[N + 1] (fun x => weightW P ℓ x * φ x) 0 =
      hessianTrace^[N + 1] (fun x => harmonicPartW p P ℓ x * φ x) 0 +
        ((m : ℝ) - 2) / ((m : ℝ) + 2 * p) *
          (2 * (N + 1 : ℕ) * (m + 2 * N : ℝ) * hessianTrace^[N] (fun x => weightT P 𝐠 ℓ x * φ x) 0) := by
  obtain ⟨g1, -, -⟩ := hP.sandwich_harmonicPart hm ℓ
  have hfun : (fun x => weightW P ℓ x * φ x) = fun x => harmonicPartW p P ℓ x * φ x +
      ((m : ℝ) - 2) / ((m : ℝ) + 2 * p) * (normSqPow m 1 x * (weightT P 𝐠 ℓ x * φ x)) := by
    funext x
    simp only [harmonicPartW, normSqPow, pow_one]
    rw [show (∑ i, x i ^ 2) = euclideanNormSq x from rfl]
    ring
  have hT : ContDiff ℝ ∞ fun x => weightT P 𝐠 ℓ x * φ x := (hP.contDiff_weightT ℓ).mul hφ
  rw [hfun, hessianTrace_iterate_add_const_mul
    (show ContDiff ℝ ∞ fun x => harmonicPartW p P ℓ x * φ x from g1.mul hφ)
    ((contDiff_normSqPow 1).mul hT)]
  beta_reduce
  rw [iterate_hessianTrace_normSq_mul_zero hT]

/-- **The vanishing behind CASES A and B**: `Δᴷ(ℓ(xP_px)φ)(0) = 0` for `K ≤ p` — by (3.2), the
harmonic part being of degree `p + 2` and `P_pΔᴺδ = 0` for `N < p`. -/
theorem hessianTrace_iterate_weightW_mul_apply_zero_of_le (hm : 0 < m)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    {K : ℕ} (hK : K ≤ p) : hessianTrace^[K] (fun x => weightW P ℓ x * φ x) 0 = 0 := by
  rcases K with _ | N
  · simp only [Function.iterate_zero, id]
    have h := hP.weightW_homogeneous ℓ 0 0
    rw [zero_smul, zero_pow (by omega), zero_mul] at h
    rw [h, zero_mul]
  · rw [hP.hessianTrace_iterate_weightW_mul_apply_zero hφ hm ℓ N,
      hessianTrace_iterate_mul_apply_zero_of_isSolidHarmonic hm (w := harmonicPartW p P ℓ)
        (hP.sandwich_harmonicPart hm ℓ).1 (hP.isSolidHarmonic_harmonicPartW hm ℓ) hφ hcs
        (by omega),
      hessianTrace_iterate_mul_apply_zero_of_isSolidHarmonic hm (hP.contDiff_weightT ℓ)
        (hP.isSolidHarmonic_weightT ℓ) hφ hcs (by omega)]
    ring

/-- **[BDKD06b, Proposition 3.3]** (= [BDS03, Proposition 4.1]), read through `ℓ`, times `a_m`:
`rᵉM_{ℓ(xP_px)}[φ]` is even, its odd derivatives vanish at `0`, and its derivative of order `2l` at
`0` is `(2l)!/((p_e + 2l + 2)! C(K)) a_m Δᴷ(ℓ(xP_px)φ)(0)`, `K = p_e/2 + l + 1`. -/
theorem sandwichDualMean_taylor (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    (∀ r, (-r) ^ (p % 2) * sphereIntegralRadialWeight m (weightW P ℓ) φ (-r) =
      r ^ (p % 2) * sphereIntegralRadialWeight m (weightW P ℓ) φ r) ∧
    (∀ n : ℕ, Odd n → iteratedDeriv n
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (weightW P ℓ) φ r) 0 = 0) ∧
    ∀ l : ℕ, iteratedDeriv (2 * l)
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (weightW P ℓ) φ r) 0 =
        (2 * l).factorial / ((2 * (p / 2 + l + 1)).factorial * sphericalMeanCoeff m (p / 2 + l + 1)) *
          ((sphereMeasure m).real univ *
            (hessianTrace^[p / 2 + l + 1] (fun x => weightW P ℓ x * φ x)) 0) := by
  obtain ⟨h1, h2, h3⟩ := pow_mul_sphereIntegralRadialWeight_taylor hm (q := p + 2) (e := p % 2)
    (by have := Nat.mod_le p 2; omega) (hP.contDiff_weightW ℓ) (hP.weightW_homogeneous ℓ) hφ
  refine ⟨fun r => ?_, fun n hn => h2 n ?_, fun l => h3 (2 * l) _ (by omega)⟩
  · rw [h1 r]
    have : Even (p % 2 + (p + 2)) := Nat.even_iff.2 (by omega)
    rw [this.neg_one_pow, one_mul]
  · obtain ⟨k, rfl⟩ := hn
    exact ⟨k + p / 2 + 1, by omega⟩

end IsVectorMonogenicHomogeneous

end Taylor

/-! ## The normalization at the poles -/

section Exceptional

/-- `π^{m/2−l}/(2^{2N}N!Γ(m/2 + N)) = 2(N + 1)(m + 2N) π^{m/2−l}/(2^{2N+2}(N + 1)!Γ(m/2 + N + 1))`. -/
theorem exceptional_const_succ (hm : 0 < m) (l N : ℕ) :
    Real.pi ^ ((m : ℝ) / 2 - l) / (2 ^ (2 * N) * (N.factorial : ℝ) * Real.Gamma (m / 2 + N)) =
      Real.pi ^ ((m : ℝ) / 2 - l) / (2 ^ (2 * (N + 1)) * ((N + 1).factorial : ℝ) *
        Real.Gamma (m / 2 + (N + 1 : ℕ))) * (2 * (N + 1 : ℕ) * (m + 2 * N : ℝ)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hG : Real.Gamma (m / 2 + (N + 1 : ℕ)) = (m / 2 + N) * Real.Gamma (m / 2 + N) := by
    rw [show (m : ℝ) / 2 + ((N + 1 : ℕ) : ℝ) = (m / 2 + N) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity)]
  have hΓ : Real.Gamma (m / 2 + N) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [hG, Nat.factorial_succ]
  have : (N.factorial : ℝ) ≠ 0 := by positivity
  have : (m : ℝ) / 2 + N ≠ 0 := by positivity
  push_cast
  field_simp
  ring

variable {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
include hφ hcs

/-- A transported solid harmonic times a test function. -/
theorem schwartzMul_testSchwartz_of {q : ℕ} {w : EuclideanPoint m → ℝ} (hw : ContDiff ℝ ∞ w)
    (hQ : IsSolidHarmonic q (w ∘ euclideanSpaceEquiv m)) :
    schwartzMul (w ∘ euclideanSpaceEquiv m) (testSchwartz hφ hcs) =
      testSchwartz (hw.mul hφ) (hcs.mul_left (f := w)) := by
  ext x
  rw [schwartzMul_apply hQ.hasTemperateGrowth_ofReal, testSchwartz_apply, testSchwartz_apply]
  push_cast
  rfl

/-- **`T*_{−m−2q−2l,w} = (−1)ˡ l! π^{m/2−l}/(2^{2q+2l}(q + l)! Γ(m/2 + q + l)) wΔ^{q+l}δ`** on test
functions, for a transported solid harmonic `w` of degree `q`. -/
theorem solidHarmonicTStar_testSchwartz_exceptional (hm : 0 < m) {q : ℕ}
    {w : EuclideanPoint m → ℝ} (hw : ContDiff ℝ ∞ w)
    (hQ : IsSolidHarmonic q (w ∘ euclideanSpaceEquiv m)) (l : ℕ) :
    solidHarmonicTStar (EuclideanSpace ℝ (Fin m)) (w ∘ euclideanSpaceEquiv m) q
        (-(m : ℂ) - 2 * q - 2 * l) (testSchwartz hφ hcs) =
      (-1) ^ l * (l.factorial : ℂ) * ((Real.pi ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * q + 2 * l) * ((q + l).factorial : ℝ) * Real.Gamma (m / 2 + q + l)) : ℝ) : ℂ) *
          ((hessianTrace^[q + l] (fun x => w x * φ x) 0 : ℝ) : ℂ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have h := hQ.solidHarmonicTStar_exceptional l (testSchwartz hφ hcs)
  simp only [finrank_euclideanSpace_fin] at h
  rw [schwartzMul_testSchwartz_of hφ hcs hw hQ, iterate_laplacian_testSchwartz, testSchwartz_apply,
    map_zero] at h
  exact h

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
include hP

/-- **The normalization at the poles** [BDKD06b, §3]: `W*_{−m−2p−2l,p} = (−1)ˡ l! π^{m/2−l}/
(2^{2K}K! Γ(m/2 + K)) xP_px Δᴷδ`, `K = p + l + 1`, coordinate `ℓ`:
`⟨xP_pxΔᴷδ, φ⟩ = Δᴷ(ℓ(xP_px)φ)(0)`. -/
theorem sphericalWStarCoord_testSchwartz_exceptional (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (l : ℕ) :
    sphericalWStarCoord m p P ℓ (-(m : ℂ) - 2 * p - 2 * l) (testSchwartz hφ hcs) =
      (-1) ^ l * (l.factorial : ℂ) * ((Real.pi ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * (p + l + 1)) * ((p + l + 1).factorial : ℝ) * Real.Gamma (m / 2 + (p + l + 1 : ℕ))) :
          ℝ) : ℂ) * ((hessianTrace^[p + l + 1] (fun x => weightW P ℓ x * φ x) 0 : ℝ) : ℂ) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  obtain ⟨g1, -, -⟩ := hP.sandwich_harmonicPart hm ℓ
  have hT := solidHarmonicTStar_testSchwartz_exceptional hφ hcs hm (hP.contDiff_weightT ℓ)
    (hP.isSolidHarmonic_weightT ℓ) l
  have hW := hP.hessianTrace_iterate_weightW_mul_apply_zero hφ hm ℓ (p + l)
  have hc := exceptional_const_succ hm l (p + l)
  rw [show 2 * p + 2 * l = 2 * (p + l) by ring, show (m : ℝ) / 2 + p + l = m / 2 + (p + l : ℕ) by
    push_cast; ring] at hT
  rw [sphericalWStarCoord, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    show sphericalTStarDual m p P 𝐠 ℓ (-(m : ℂ) - 2 * p - 2 * l) (testSchwartz hφ hcs) =
      solidHarmonicTStar (EuclideanSpace ℝ (Fin m)) (weightT P 𝐠 ℓ ∘ euclideanSpaceEquiv m) p
        (-(m : ℂ) - 2 * p - 2 * l) (testSchwartz hφ hcs) from rfl, hT,
    show (-(m : ℂ) - 2 * p - 2 * l + m) / 2 + p = -(l : ℂ) by ring, hW]
  set A := hessianTrace^[p + l + 1] (fun x => harmonicPartW p P ℓ x * φ x) 0
  set B := hessianTrace^[p + l] (fun x => weightT P 𝐠 ℓ x * φ x) 0
  rcases l with _ | l
  · have hA : A = 0 := hessianTrace_iterate_mul_apply_zero_of_isSolidHarmonic hm
      (w := harmonicPartW p P ℓ) g1 (hP.isSolidHarmonic_harmonicPartW hm ℓ) hφ hcs (by omega)
    rw [hA]
    simp only [CharP.cast_eq_zero, neg_zero, zero_div, zero_mul, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, one_mul, add_zero] at hc ⊢
    rw [hc]
    push_cast
    ring
  · have hH := solidHarmonicTStar_testSchwartz_exceptional hφ hcs hm (q := p + 2)
      (w := harmonicPartW p P ℓ) g1 (hP.isSolidHarmonic_harmonicPartW hm ℓ) l
    rw [show -(m : ℂ) - 2 * ((p + 2 : ℕ) : ℂ) - 2 * l = -(m : ℂ) - 2 * p - 2 * ((l + 1 : ℕ) : ℂ) - 2
      by push_cast; ring, show p + 2 + l = p + (l + 1) + 1 by ring] at hH
    rw [hH, hc]
    have hpi : Real.pi ^ ((m : ℝ) / 2 - l) = Real.pi ^ ((m : ℝ) / 2 - (l + 1 : ℕ)) * Real.pi := by
      rw [← Real.rpow_add_one Real.pi_pos.ne']; push_cast; ring_nf
    rw [hpi, show 2 * (p + 2) + 2 * l = 2 * (p + (l + 1) + 1) by ring,
      show (m : ℝ) / 2 + ((p + 2 : ℕ) : ℝ) + l = m / 2 + ((p + (l + 1) + 1 : ℕ) : ℝ) by push_cast; ring]
    rw [Nat.factorial_succ l]
    push_cast
    field_simp
    ring

end IsVectorMonogenicHomogeneous

end Exceptional

/-! ## The singularities of `W_{λ,p}` and the real normalization -/

section Residues

variable {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
include hφ hcs

/-- **The residue of the weighted finite part**: at `λ = −m − p_e − n`,
`(λ − λ₀)⟨Fp r₊^{λ+m−1+p_e}, rᵉM_w[φ]⟩ → (−1)ⁿ/n! (−1)ⁿ(rᵉM_w)⁽ⁿ⁾(0)`, for every continuous `w`. -/
theorem tendsto_sub_mul_weightedFinitePartCont {w : EuclideanPoint m → ℝ} (hw : Continuous w)
    (p n : ℕ) :
    Tendsto (fun z : ℂ => (z - (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - n)) *
        weightedFinitePartCont m (p % 2) w φ (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - n))
      (𝓝 ((-1) ^ n / (n.factorial : ℂ) * ((-1) ^ n * ((iteratedDeriv n
        (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m w φ r) 0 : ℝ) : ℂ)))) := by
  have h := (finitePartCont_ofReal (contDiff_pow_mul_sphereIntegralRadialWeight hw hφ (p % 2))
    (hasCompactSupport_pow_mul_sphereIntegralRadialWeight w hcs (p % 2))).2.2.2.2 n
  have hs := tendsto_add_const_nhdsNE ((m : ℂ) - 1 + ((2 * (p / 2) : ℕ) : ℂ))
    (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - n)
  rw [show -(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - n + ((m : ℂ) - 1 + ((2 * (p / 2) : ℕ) : ℂ)) =
    -(n : ℂ) - 1 by ring] at hs
  refine (h.comp hs).congr fun z => ?_
  simp only [Function.comp_apply, weightedFinitePartCont]
  congr 1 <;> ring_nf

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
include hP

omit hcs in
/-- `ℓ(W_{λ,p}) = ⟨Fp r₊^{λ+m−1+p_e}, rᵉM_{ℓ(xP_px)}[φ]⟩`, [BDS03]'s `W_{λ,p}` read by `ℓ`. -/
theorem dual_sphericalMonogenicW (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℝ) :
    ℓ (sphericalMonogenicW m p P s φ) =
      weightedFinitePart m (p % 2) (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) (weightW P ℓ) φ := by
  have hdual := dual_sum_weightedFinitePart_smul hφ hcs (p % 2)
    (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
    (fun (ikj : Fin m × Fin m × Fin m) x => x ikj.1 * P ikj.2.1 x * x ikj.2.2)
    (fun ikj => 𝐠 ikj.1 * 𝐠 ikj.2.1 * 𝐠 ikj.2.2)
    (fun ikj => (hP.contDiff_sandwich _ _ _).continuous) ℓ
  rw [sphericalMonogenicW, cliffordSphericalW]
  simp only [Fintype.sum_prod_type] at hdual
  rw [hdual]
  refine congrArg (fun w => weightedFinitePart m (p % 2) _ w φ) (funext fun y => ?_)
  rw [weightW, sum_sum_sum_smul_generator_sandwich, ι_eq_sum_smul_generator]
  rfl

/-- **[BDKD06b, (3.1)]**: at `λ = −m − p_e − n`, the residue of `⟨W_{λ,p}, φ⟩`, coordinate `ℓ`, is
`a_m⟨(−1)ⁿ/n! δ_r⁽ⁿ⁾, Σ²_p[φ]⟩` (the source's `n` is `n + 1`). -/
theorem tendsto_mul_weightedFinitePartCont_weightW
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (n : ℕ) :
    Tendsto (fun z : ℂ => (z - (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - n)) *
        weightedFinitePartCont m (p % 2) (weightW P ℓ) φ (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - n))
      (𝓝 ((-1) ^ n / (n.factorial : ℂ) * ((-1) ^ n * ((iteratedDeriv n
        (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (weightW P ℓ) φ r) 0 : ℝ) : ℂ)))) :=
  tendsto_sub_mul_weightedFinitePartCont hφ hcs (hP.contDiff_weightW ℓ).continuous p n

/-- **CASE A of [BDKD06b, §3]**: at `λ = −m − p_e − 2l − 1` the residue vanishes. -/
theorem residue_W_case_A (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (l : ℕ) :
    Tendsto (fun z : ℂ => (z - (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - (2 * l + 1 : ℕ))) *
        weightedFinitePartCont m (p % 2) (weightW P ℓ) φ (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - (2 * l + 1 : ℕ))) (𝓝 0) := by
  have h := hP.tendsto_mul_weightedFinitePartCont_weightW hφ hcs ℓ (2 * l + 1)
  rwa [(hP.sandwichDualMean_taylor hφ hm ℓ).2.1 (2 * l + 1) (odd_two_mul_add_one l),
    Complex.ofReal_zero, mul_zero, mul_zero] at h

/-- **CASE B of [BDKD06b, §3]**: at `λ = −m − p_e − 2l` the residue of `⟨W_{λ,p}, φ⟩`, coordinate
`ℓ`, is `a_m/((p_e + 2l + 2)! C(K)) ⟨xP_pxΔᴷδ, φ⟩`, `K = p_e/2 + l + 1`. -/
theorem residue_W_case_B (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (l : ℕ) :
    Tendsto (fun z : ℂ => (z - (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - (2 * l : ℕ))) *
        weightedFinitePartCont m (p % 2) (weightW P ℓ) φ (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - (2 * l : ℕ)))
      (𝓝 ((radialResidueCoeff m (p / 2 + l + 1) *
        hessianTrace^[p / 2 + l + 1] (fun x => weightW P ℓ x * φ x) 0 : ℝ) : ℂ)) := by
  have h := hP.tendsto_mul_weightedFinitePartCont_weightW hφ hcs ℓ (2 * l)
  convert h using 2
  rw [(hP.sandwichDualMean_taylor hφ hm ℓ).2.2 l, radialResidueCoeff]
  have hf : ((2 * l).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hpow : ((-1 : ℂ) ^ (2 * l)) = 1 := by rw [pow_mul]; norm_num
  rw [hpow]
  push_cast
  field_simp

/-- **CASE B of [BDKD06b, §3], the removable points**: the residue at `λ = −m − p_e − 2l` vanishes
for `l < p − p_e/2`. -/
theorem residue_W_case_B_eq_zero (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    {l : ℕ} (hl : p / 2 + l < p) :
    Tendsto (fun z : ℂ => (z - (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - (2 * l : ℕ))) *
        weightedFinitePartCont m (p % 2) (weightW P ℓ) φ (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - (2 * l : ℕ))) (𝓝 0) := by
  have h := hP.residue_W_case_B hφ hcs hm ℓ l
  rwa [hP.hessianTrace_iterate_weightW_mul_apply_zero_of_le hφ hm hcs ℓ (by omega), mul_zero,
    Complex.ofReal_zero] at h

/-- **[BDKD06b, Proposition 3.5]**: `W_{λ,p}` has at `λ = −m − 2p − 2l` the residue
`a_m/((2p + 2l + 2)! C(p + l + 1)) xP_pxΔ^{p+l+1}δ`, coordinate `ℓ`. -/
theorem residue_W_pole (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (l : ℕ) :
    Tendsto (fun z : ℂ => (z - (-(m : ℂ) - 2 * p - 2 * l)) *
        weightedFinitePartCont m (p % 2) (weightW P ℓ) φ (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - 2 * p - 2 * l))
      (𝓝 ((radialResidueCoeff m (p + l + 1) *
        hessianTrace^[p + l + 1] (fun x => weightW P ℓ x * φ x) 0 : ℝ) : ℂ)) := by
  have h := hP.residue_W_case_B hφ hcs hm ℓ (p - p / 2 + l)
  have hp : p / 2 + (p - p / 2 + l) + 1 = p + l + 1 := by omega
  have hz : -(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - ((2 * (p - p / 2 + l) : ℕ) : ℂ) =
      -(m : ℂ) - 2 * p - 2 * l := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (Nat.div_le_self p 2)]
    push_cast; ring
  rwa [hp, hz] at h

/-- **The normalization for every real `λ` but the poles `−m − 2p − 2l`** [BDKD06b, §3]:
`ℓ(W*_{λ,p}) = π^{(λ+m)/2+p}/Γ((λ+m)/2+p) ℓ(W_{λ,p})` with [BDS03]'s `W_{λ,p}`, which at the
removable points is the monomial pseudofunction `Fp r₊^{−n}` (the limits of CASES A and B). -/
theorem sphericalWStarCoord_testSchwartz_of_ne (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {s : ℝ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * p - 2 * l) :
    sphericalWStarCoord m p P ℓ s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p) *
        (ℓ (sphericalMonogenicW m p P s φ) : ℂ) := by
  rw [hP.dual_sphericalMonogenicW hφ hcs ℓ s]
  have hw := (hP.contDiff_weightW ℓ).continuous
  have hGs := contDiff_pow_mul_sphereIntegralRadialWeight hw hφ (p % 2)
  have hGc := hasCompactSupport_pow_mul_sphereIntegralRadialWeight (weightW P ℓ) hcs (p % 2)
  set ν : ℝ := s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) with hν
  have hνc : (s : ℂ) + m - 1 + ((2 * (p / 2) : ℕ) : ℂ) = (ν : ℂ) := by rw [hν]; push_cast; ring
  by_cases hint : ∀ n : ℕ, 0 < n → ν ≠ -(n : ℝ)
  · rw [hP.sphericalWStarCoord_testSchwartz hφ hcs hm ℓ (fun n h => hint (n + 1) n.succ_pos
      (by rw [hνc] at h; exact_mod_cast (by rw [h]; push_cast; ring : (ν : ℂ) = -((n + 1 : ℕ) : ℂ)))),
      hνc, weightedFinitePartCont_ofReal_of_ne hφ hcs hw _ hint]
  · push Not at hint
    obtain ⟨n, hn, hνn⟩ := hint
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm] at hνn
    have hk : iteratedDeriv n (fun r => r ^ (p % 2) *
        sphereIntegralRadialWeight m (weightW P ℓ) φ r) 0 = 0 := by
      rcases Nat.even_or_odd n with ⟨l, rfl⟩ | hodd
      · rw [← two_mul, (hP.sandwichDualMean_taylor hφ hm ℓ).2.2 l,
          hP.hessianTrace_iterate_weightW_mul_apply_zero_of_le hφ hm hcs ℓ ?_, mul_zero, mul_zero]
        by_contra hge
        push Not at hge
        refine hs (p / 2 + l + 1 - p - 1) ?_
        have hp2 := natCast_two_mul_div_two_add_mod_two (R := ℝ) p
        have : ((p / 2 + l + 1 - p - 1 : ℕ) : ℝ) = (p / 2 : ℕ) + l - p := by
          rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
        rw [this]
        have e1 := hνn
        rw [hν] at e1
        push_cast at e1
        linarith
      · exact (hP.sandwichDualMean_taylor hφ hm ℓ).2.1 n hodd
    have hval := eq_mul_pseudofunction_of_removable
      (F := fun z => sphericalWStarCoord m p P ℓ z (testSchwartz hφ hcs))
      (c := fun z => radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p)) (s₀ := (s : ℂ))
      (a := (m : ℂ) - 1 + ((2 * (p / 2) : ℕ) : ℂ))
      ((hP.differentiable_sphericalWStarCoord hm ℓ _).continuous.continuousAt)
      ((differentiable_radialNormalizer.comp (differentiable_id.add_const _)).continuous.continuousAt)
      hGs hGc hk (by
        rw [show (s : ℂ) + ((m : ℂ) - 1 + ((2 * (p / 2) : ℕ) : ℂ)) = ν by rw [← hνc]; ring, hνn]
        push_cast; ring) (by
        have h0 : (s : ℂ) + ((m : ℂ) - 1 + ((2 * (p / 2) : ℕ) : ℂ)) = -((n + 1 : ℕ) : ℂ) := by
          rw [show (s : ℂ) + ((m : ℂ) - 1 + ((2 * (p / 2) : ℕ) : ℂ)) = ν by rw [← hνc]; ring, hνn]
          push_cast; ring
        filter_upwards [eventually_add_ne_neg_natCast_sub_one h0] with z hz
        refine ⟨fun k' h => hz k' (by linear_combination h), ?_⟩
        rw [hP.sphericalWStarCoord_testSchwartz hφ hcs hm ℓ (fun n' h => hz n' (by
          rw [← h]; ring))]
        rw [weightedFinitePartCont]
        congr 2
        ring)
    rw [hval, weightedFinitePart, hνn, finitePartPow_neg_natCast (by omega)]

end IsVectorMonogenicHomogeneous

end Residues

/-! ## The limits at `λ = −m − 2p` and `λ = −m − 2p + 1` -/

section Limits

variable {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
include hφ hcs

omit hφ hcs in
theorem testSchwartz_coord_mul (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m) :
    testSchwartz (contDiff_coord_mul hφ j) (hcs.mul_left (f := fun y => y j)) =
      SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ))
        (testSchwartz hφ hcs) := by
  ext x
  rw [smulLeftCLM_inner_apply, testSchwartz_apply, testSchwartz_apply, inner_single_one_right,
    euclideanSpaceEquiv_apply_coord]
  push_cast; rfl

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
include hP

omit hφ hcs in
/-- **[BDKD06b, Proposition 3.6 (ii)]: `xW*_{−m−2p,p} = 0`**. -/
theorem cliffordMulLeftX_sphericalWStar_neg (hm : 0 < m) :
    cliffordMulLeftX (fun ℓ => sphericalWStarCoord m p P ℓ (-m - 2 * p)) = 0 := by
  rw [hP.cliffordMulLeftX_sphericalWStar hm]
  funext ℓ
  rw [show -(-(m : ℂ) - 2 * p + m + 2 * p) / (2 * Real.pi) = 0 by ring]
  ext φ
  simp only [smul_apply, smul_eq_mul, zero_mul]
  rfl

/-- **[BDKD06b, Proposition 3.6 (iii)]: `lim_{λ→−m−2p} xW_{λ,p} = −V_{−m−2p+1,p}`** on test
functions, coordinate `ℓ`, with `⟨xW_{λ,p}, φ⟩ = ∑ⱼ eⱼ⟨W_{λ,p}, xⱼφ⟩` for the continuation in `λ`,
and `V_{−m−2p+1,p} = V*_{−m−2p+1,p}/π` the value of the continuation of
`Γ((λ + m + 1)/2 + p)/π^{(λ+m+1)/2+p} V*_{λ,p}` at `λ = −m − 2p + 1`. -/
theorem tendsto_cliffordMulLeftX_sphericalW (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun z : ℂ => ∑ j, weightedFinitePartCont m (p % 2)
        (weightW P (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j))) (fun y => y j * φ y)
          (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - 2 * p))
      (𝓝 (-(sphericalVStarCoord m p P 𝐠 ℓ (-m - 2 * p + 1) (testSchwartz hφ hcs)) / Real.pi)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hcont : ContinuousAt (fun z : ℂ => -(sphericalVStarCoord m p P 𝐠 ℓ (z + 1)
      (testSchwartz hφ hcs)) / radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p + 2))
      (-(m : ℂ) - 2 * p) := by
    refine ContinuousAt.div (ContinuousAt.neg ?_) ?_ ?_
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
      weightedFinitePartCont m (p % 2) (weightW P (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)))
        (fun y => y j * φ y) (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) =
      sphericalWStarCoord m p P (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)) z
        (SchwartzMap.smulLeftCLM ℂ (fun x => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ))
          (testSchwartz hφ hcs)) := fun j => by
    rw [← testSchwartz_coord_mul hφ hcs j,
      hP.sphericalWStarCoord_testSchwartz (contDiff_coord_mul hφ j) (hcs.mul_left) hm _ hs]
  have hx := congrArg (fun T : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ) => T (testSchwartz hφ hcs))
    (congrFun (hP.cliffordMulLeftX_sphericalWStar hm z) ℓ)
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
  set S := ∑ j, weightedFinitePartCont m (p % 2) (weightW P (ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j)))
    (fun y => y j * φ y) (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ))
  set V := sphericalVStarCoord m p P 𝐠 ℓ (z + 1) (testSchwartz hφ hcs)
  set N := radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p)
  set N2 := radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p + 2)
  have key : N * S * (2 * Real.pi) = -(z + m + 2 * p) * V := by
    rw [hx]; field_simp
  have : (2 * Real.pi : ℂ) * N * (S * N2 + V) = 0 := by
    linear_combination N2 * key - V * 2 * hN2
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (mul_ne_zero (mul_ne_zero two_ne_zero hπ) hN)
  · linear_combination -h

/-- **[BDKD06b, Remark 4.2]: `U_{−m−2p+1,p}∂ = lim_{λ→−m−2p+1} ((λ − 1)W_{λ−1,p} + (m − 2)T_{λ−1,p})`**
on test functions, coordinate `ℓ`, for the continuations in `λ`, `U_{−m−2p+1,p}∂ =
U*_{−m−2p+1,p}∂/π` the value of the continuation of `Γ((λ + m + 1)/2 + p)/π^{(λ+m+1)/2+p} U*_{λ,p}∂`
at `λ = −m − 2p + 1`. -/
theorem tendsto_sphericalW_add_sphericalT_cliffordDiracRight (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun z : ℂ => (z - 1) * weightedFinitePartCont m (p % 2) (weightW P ℓ) φ
        (z - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) + ((m : ℂ) - 2) *
          weightedFinitePartCont m (p % 2) (weightT P 𝐠 ℓ) φ
            (z - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - 2 * p + 1))
      (𝓝 (cliffordDiracRight (fun ℓ => sphericalUStarCoord m p P 𝐠 ℓ (-m - 2 * p + 1)) ℓ
        (testSchwartz hφ hcs) / Real.pi)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hcont : ContinuousAt (fun z : ℂ => cliffordDiracRight (fun ℓ => sphericalUStarCoord m p P 𝐠 ℓ z)
      ℓ (testSchwartz hφ hcs) / radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p + 1))
      (-(m : ℂ) - 2 * p + 1) := by
    refine ContinuousAt.div ?_ ?_ ?_
    · exact (differentiable_cliffordDiracRight (A := fun z ℓ => sphericalUStarCoord m p P 𝐠 ℓ z)
        (fun ℓ ψ => ((hP.isSolidHarmonic_weightU' ℓ).differentiable_solidHarmonicTStar ψ).comp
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
    (hP.cliffordDiracRight_sphericalUStar_mul hm z ℓ)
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
  set D := cliffordDiracRight (fun ℓ => sphericalUStarCoord m p P 𝐠 ℓ z) ℓ (testSchwartz hφ hcs)
  have hzz : z + m + 2 * p - 1 ≠ 0 := fun h => hne (by linear_combination h)
  rw [div_eq_iff hN2']
  apply mul_left_cancel₀ hzz
  linear_combination hU - 2 * ((z - 1) * A + (m - 2) * B) * hN2

end IsVectorMonogenicHomogeneous

end Limits

/-! ## CASE B: `xP_px∂^{2K}δ = 2K xP_p∂^{2K−1}δ = 2K((xP_p∂^{2K−2}δ)∂ − (m − 2)P_p∂^{2K−2}δ)` -/

section CaseB

theorem coordDeriv_const_mul' {f : EuclideanPoint m → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (i : Fin m) :
    coordDeriv i (fun y => c * f y) = fun y => c * coordDeriv i f y := by
  funext y
  rw [coordDeriv, fderiv_const_mul ((hf.differentiable (by simp)) y)]
  rfl

variable {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
include hφ

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
include hP

omit hφ in
theorem contDiff_weightU (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ContDiff ℝ ∞ (weightU P 𝐠 ℓ) := by
  rw [IsCliffordMonogenicHomogeneous.weightU_eq]; exact hP.contDiff_coordWeight _

omit hφ hP in
/-- `ℓ(xP_px) = ∑ⱼ xⱼ ℓ(xP_peⱼ)`. -/
theorem weightW_eq_sum (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (y : EuclideanPoint m) :
    weightW P ℓ y = ∑ j, y j * weightU P 𝐠 (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) y := by
  simp only [weightU_eq_dual]
  rw [sum_coord_mul_dual_mulRight, weightW]

omit hφ in
/-- **`(xP_p)∂ = (m − 2)P_p`**, read through `ℓ`: `∑ⱼ ∂ⱼℓ(xP_peⱼ) = (m − 2)ℓ(P_p)`. -/
theorem sum_coordDeriv_weightU (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (x : EuclideanPoint m) :
    ∑ j, coordDeriv j (weightU P 𝐠 (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j))) x =
      ((m : ℝ) - 2) * weightT P 𝐠 ℓ x := by
  have hxi : ∀ i k, ContDiff ℝ ∞ fun y : EuclideanPoint m => y i * P k y := fun i k =>
    (contDiff_apply ℝ (fun _ => ℝ) i).mul (hP.contDiff k)
  have h := congrArg ℓ (IsCliffordMonogenicHomogeneous.position_mul_rightDirac_coord hP
    sum_euclideanCliffordGenerator_sandwich x)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  rw [weightT, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [Finset.mul_sum]
  rw [show ∑ k, ((m : ℝ) - 2) * (P k x * ℓ (𝐠 k)) = ∑ k, P k x * (((m : ℝ) - 2) * ℓ (𝐠 k)) from
    Finset.sum_congr rfl fun k _ => by ring, ← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [IsCliffordMonogenicHomogeneous.weightU_eq, coordDeriv_sum fun i =>
    ContDiff.sum fun k _ => contDiff_const.mul (hxi i k)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordDeriv_sum fun k => contDiff_const.mul (hxi i k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coordDeriv_const_mul' (hxi i k)]
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
  ring

/-- **[BDKD06b, §3, CASE B], the first equality: `xP_px∂^{2K}δ = 2K xP_p∂^{2K−1}δ`**, `K = N + 1`,
coordinate `ℓ`: `Δᴷ(ℓ(xP_px)φ)(0) = 2K ∑ⱼ ∂ⱼΔ^{K−1}(ℓ(xP_peⱼ)φ)(0)`. -/
theorem hessianTrace_iterate_weightW_eq_sum (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (N : ℕ) :
    hessianTrace^[N + 1] (fun x => weightW P ℓ x * φ x) 0 =
      2 * (N + 1 : ℕ) * ∑ j, coordDeriv j (hessianTrace^[N]
        (fun x => weightU P 𝐠 (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) x * φ x)) 0 := by
  have hU : ∀ j, ContDiff ℝ ∞ fun x =>
      weightU P 𝐠 (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) x * φ x := fun j =>
    (hP.contDiff_weightU _).mul hφ
  have hfun : (fun x => weightW P ℓ x * φ x) = fun x => ∑ j, x j *
      (weightU P 𝐠 (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) x * φ x) := by
    funext x
    rw [weightW_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hfun, iterate_hessianTrace_sum fun j => contDiff_coord_mul (hU j) j]
  simp_rw [hessianTrace_iterate_coord_mul_zero (hU _)]
  rw [Finset.mul_sum]

/-- **[BDKD06b, §3, CASE B], the second equality: `xP_p∂^{2N+1}δ = (xP_p∂^{2N}δ)∂ −
(m − 2)P_p∂^{2N}δ`**, coordinate `ℓ`: `∑ⱼ ∂ⱼΔᴺ(ℓ(xP_peⱼ)φ)(0) = ∑ⱼ Δᴺ(ℓ(xP_peⱼ)∂ⱼφ)(0) +
(m − 2)Δᴺ(ℓ(P_p)φ)(0)` (with `⟨∂ⱼS, ψ⟩ = −⟨S, ∂ⱼψ⟩`, `⟨∂^{2N}δ, ψ⟩ = (−1)ᴺΔᴺψ(0)`). -/
theorem sum_coordDeriv_hessianTrace_iterate_weightU
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (N : ℕ) :
    ∑ j, coordDeriv j (hessianTrace^[N]
        (fun x => weightU P 𝐠 (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) x * φ x)) 0 =
      ∑ j, hessianTrace^[N]
        (fun x => weightU P 𝐠 (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) x * coordDeriv j φ x) 0 +
      ((m : ℝ) - 2) * hessianTrace^[N] (fun x => weightT P 𝐠 ℓ x * φ x) 0 := by
  have hU : ∀ j, ContDiff ℝ ∞ (weightU P 𝐠 (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j))) := fun j =>
    hP.contDiff_weightU _
  have hsplit : ∀ j, coordDeriv j
      (fun x => weightU P 𝐠 (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) x * φ x) =
      fun x => weightU P 𝐠 (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) x * coordDeriv j φ x +
        1 * (coordDeriv j (weightU P 𝐠 (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j))) x * φ x) := fun j => by
    funext x
    rw [coordDeriv_mul_weight ((hU j).differentiable (by simp)) (hφ.differentiable (by simp))]
    ring
  simp_rw [coordDeriv_hessianTrace_iterate ((hU _).mul hφ), hsplit]
  rw [show ∑ j, hessianTrace^[N] (fun x => weightU P 𝐠 (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) x *
      coordDeriv j φ x + 1 * (coordDeriv j (weightU P 𝐠 (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j))) x *
        φ x)) 0 = ∑ j, (hessianTrace^[N] (fun x => weightU P 𝐠 (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j)) x *
      coordDeriv j φ x) 0 + hessianTrace^[N] (fun x =>
        coordDeriv j (weightU P 𝐠 (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j))) x * φ x) 0) from
    Finset.sum_congr rfl fun j _ => by
      rw [hessianTrace_iterate_add_const_mul ((hU j).mul (contDiff_coordDeriv hφ j))
        ((contDiff_coordDeriv (hU j) j).mul hφ)]
      ring, Finset.sum_add_distrib]
  congr 1
  rw [← congrFun (hessianTrace_iterate_sum Finset.univ
    (fun j _ => (contDiff_coordDeriv (hU j) j).mul hφ) N) 0]
  rw [show (fun y => ∑ j, coordDeriv j (weightU P 𝐠 (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j))) y * φ y) =
      fun y => ((m : ℝ) - 2) * (weightT P 𝐠 ℓ y * φ y) from funext fun y => by
    rw [← Finset.sum_mul, hP.sum_coordDeriv_weightU]; ring,
    hessianTrace_iterate_const_mul ((hP.contDiff_weightT ℓ).mul hφ)]

/-- **[BDKD06b, §3, CASE B] at `K = 1`**: `xP_px∂²δ = 2[(xP_pδ)∂ − (m − 2)P_pδ]` acts by
`Δ(ℓ(xP_px)φ)(0) = 2(m − 2)ℓ(P_p(0))φ(0)`, the term `(xP_pδ)∂` vanishing with `x` at the origin. -/
theorem hessianTrace_weightW_mul_apply_zero (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    hessianTrace (fun x => weightW P ℓ x * φ x) 0 = 2 * ((m : ℝ) - 2) * (weightT P 𝐠 ℓ 0 * φ 0) := by
  have h := hP.hessianTrace_iterate_weightW_eq_sum hφ ℓ 0
  rw [hP.sum_coordDeriv_hessianTrace_iterate_weightU hφ ℓ 0] at h
  simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq] at h
  rw [h]
  simp [weightU]
  ring

end IsVectorMonogenicHomogeneous

end CaseB

/-! ## The limits at the removable points, the printed poles, and the printed proof of Lemma 4.1 -/

section Final

variable {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
include hφ hcs

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
include hP

/-- **CASES A and B of [BDKD06b, §3], the limits**: at a removable point `λ₀ = −m − p_e − n` of
`W_{λ,p}` (no `−m − 2p − 2l`), the continuation `⟨W_{λ,p}, φ⟩` tends, as `λ → λ₀`, to [BDS03]'s
`W_{λ₀,p}`, the monomial pseudofunction `Fp r₊^{−n−1}` applied to `Σ²_p[φ]`, coordinate `ℓ`. -/
theorem tendsto_weightedFinitePartCont_weightW (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (n : ℕ)
    (hn : ∀ l : ℕ, -(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - n ≠ -(m : ℝ) - 2 * p - 2 * l) :
    Tendsto (fun z : ℂ => weightedFinitePartCont m (p % 2) (weightW P ℓ) φ
        (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (((-(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - n : ℝ)) : ℂ))
      (𝓝 (ℓ (sphericalMonogenicW m p P (-(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - n) φ) : ℂ)) := by
  set s₀ : ℝ := -(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - n
  have hN0 : radialNormalizer (EuclideanSpace ℝ (Fin m)) ((s₀ : ℂ) + 2 * p) ≠ 0 := by
    rw [radialNormalizer_euclideanSpace]
    refine mul_ne_zero (by rw [Ne, Complex.cpow_eq_zero_iff]; simp [Real.pi_ne_zero])
      (inv_ne_zero (Complex.Gamma_ne_zero fun k hk => hn k ?_))
    have h' : (((s₀ + 2 * p + m) / 2 : ℝ) : ℂ) = ((-(k : ℝ) : ℝ) : ℂ) := by push_cast; exact hk
    have h'' := Complex.ofReal_injective h'
    linarith
  have hcont : ContinuousAt (fun z : ℂ => sphericalWStarCoord m p P ℓ z (testSchwartz hφ hcs) /
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p)) (s₀ : ℂ) :=
    ((hP.differentiable_sphericalWStarCoord hm ℓ _).continuous.continuousAt).div
      ((differentiable_radialNormalizer.comp (differentiable_id.add_const _)).continuous.continuousAt)
      hN0
  have hval : sphericalWStarCoord m p P ℓ (s₀ : ℂ) (testSchwartz hφ hcs) /
      radialNormalizer (EuclideanSpace ℝ (Fin m)) ((s₀ : ℂ) + 2 * p) =
        (ℓ (sphericalMonogenicW m p P s₀ φ) : ℂ) := by
    rw [hP.sphericalWStarCoord_testSchwartz_of_ne hφ hcs hm ℓ hn, mul_div_cancel_left₀ _ hN0]
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(s₀ : ℂ)}ᶜ))
  rw [hval] at hlim
  refine hlim.congr' ?_
  have h0 : (s₀ : ℂ) + ((m : ℂ) - 1 + ((2 * (p / 2) : ℕ) : ℂ)) = -((n + 1 : ℕ) : ℂ) := by
    simp only [s₀]; push_cast; ring
  have hNe : ∀ᶠ z in 𝓝[≠] (s₀ : ℂ), radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + 2 * p) ≠ 0 :=
    nhdsWithin_le_nhds (((differentiable_radialNormalizer.comp
      (differentiable_id.add_const _)).continuous.continuousAt).eventually_ne hN0)
  filter_upwards [eventually_add_ne_neg_natCast_sub_one h0, hNe] with z hz hN
  rw [hP.sphericalWStarCoord_testSchwartz hφ hcs hm ℓ (fun k h => hz k (by
    linear_combination h)), mul_div_cancel_left₀ _ hN]

/-- **[BDKD06b, §3], the normalization at the poles, as printed**: `W*_{−m−2p−2l,p} =
(−1)^{p+1} l! π^{m/2−l}/(2^{2p+2l+2}(p + l + 1)! Γ(m/2 + p + l + 1)) xP_px∂^{2p+2l+2}δ`,
coordinate `ℓ`: `⟨xP_px∂^{2K}δ, φ⟩ = (−1)ᴷΔᴷ(ℓ(xP_px)φ)(0)`, `K = p + l + 1`. -/
theorem sphericalWStarCoord_testSchwartz_exceptional' (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (l : ℕ) :
    sphericalWStarCoord m p P ℓ (-(m : ℂ) - 2 * p - 2 * l) (testSchwartz hφ hcs) =
      (-1) ^ (p + 1) * (l.factorial : ℂ) * ((Real.pi ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l + 2) * ((p + l + 1).factorial : ℝ) * Real.Gamma (m / 2 + p + l + 1)) :
          ℝ) : ℂ) * (((-1) ^ (p + l + 1) *
            hessianTrace^[p + l + 1] (fun x => weightW P ℓ x * φ x) 0 : ℝ) : ℂ) := by
  have hpow : ((-1 : ℂ) ^ (p + 1)) * (-1) ^ (p + l + 1) = (-1) ^ l := by
    rw [← pow_add, show p + 1 + (p + l + 1) = l + 2 * (p + 1) by ring, pow_add, pow_mul]
    norm_num
  rw [hP.sphericalWStarCoord_testSchwartz_exceptional hφ hcs hm ℓ l,
    show 2 * (p + l + 1) = 2 * p + 2 * l + 2 by ring,
    show (m : ℝ) / 2 + ((p + l + 1 : ℕ) : ℝ) = m / 2 + p + l + 1 by push_cast; ring, ← hpow]
  push_cast
  ring

omit hP in
/-- **CASE B of [BDKD06b, §3] does not vanish for general `m`**: for `p = 0`, `P_0` a constant
vector `e_{k₀}` and `l = 0`, the residue of `⟨W_{λ,0}, φ⟩` at `λ = −m`, coordinate `ℓ`, is
`C̃(1) · 2(m − 2)ℓ(e_{k₀})φ(0)`, which is not zero for `m ≠ 2`, `ℓ(e_{k₀}) ≠ 0` and `φ(0) ≠ 0`
(`Δ(xe_{k₀}x) = 2(m − 2)e_{k₀}`). -/
theorem residue_W_case_B_const (hm : 0 < m) (k₀ : Fin m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun z : ℂ => (z - (-(m : ℂ))) * weightedFinitePartCont m 0
        (weightW (fun k (_ : EuclideanPoint m) => if k = k₀ then (1 : ℝ) else 0) ℓ) φ
        (z + m - 1)) (𝓝[≠] (-(m : ℂ)))
      (𝓝 ((radialResidueCoeff m 1 * (2 * ((m : ℝ) - 2) * (ℓ (𝐠 k₀) * φ 0)) : ℝ) : ℂ)) ∧
    (m ≠ 2 → ℓ (𝐠 k₀) ≠ 0 → φ 0 ≠ 0 →
      radialResidueCoeff m 1 * (2 * ((m : ℝ) - 2) * (ℓ (𝐠 k₀) * φ 0)) ≠ 0) := by
  have hP := isVectorMonogenicHomogeneous_const m k₀
  have hT : weightT (fun k (_ : EuclideanPoint m) => if k = k₀ then (1 : ℝ) else 0) 𝐠 ℓ 0 =
      ℓ (𝐠 k₀) := by
    simp [weightT]
  refine ⟨?_, fun hm2 hℓ hφ0 => ?_⟩
  · have h := hP.residue_W_case_B hφ hcs hm ℓ 0
    simp only [Nat.zero_div, mul_zero, Nat.cast_zero, sub_zero, add_zero, zero_add,
      Function.iterate_one] at h
    rwa [hP.hessianTrace_weightW_mul_apply_zero hφ ℓ, hT] at h
  · have hC : radialResidueCoeff m 1 ≠ 0 := by
      have := sphericalMeanCoeff_pos hm 1
      have := sphereMeasure_real_univ_pos hm
      unfold radialResidueCoeff
      positivity
    have hm2' : (m : ℝ) - 2 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hm2)
    exact mul_ne_zero hC (mul_ne_zero (mul_ne_zero two_ne_zero hm2') (mul_ne_zero hℓ hφ0))

end IsVectorMonogenicHomogeneous

end Final

/-! ## The Fourier rules for `x` and the limits at the removable points by parity -/

section Wrappers

/-- **`2πi F[xA] = −∂F[A]`** for a Clifford-valued tempered distribution. -/
theorem fourier_cliffordMulLeftX
    (A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    (2 * Real.pi * Complex.I) • 𝓕 (cliffordMulLeftX A ℓ) =
      -cliffordDiracLeft (fun ℓ' => 𝓕 (A ℓ')) ℓ := by
  simp only [cliffordMulLeftX, cliffordDiracLeft, FourierTransform.fourier_sum, Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [TemperedDistribution.lineDerivOp_fourier_eq, FourierTransform.fourier_smul, neg_smul, neg_neg]

/-- **`2πi F[Ax] = −F[A]∂`**. -/
theorem fourier_cliffordMulRightX
    (A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    (2 * Real.pi * Complex.I) • 𝓕 (cliffordMulRightX A ℓ) =
      -cliffordDiracRight (fun ℓ' => 𝓕 (A ℓ')) ℓ := by
  simp only [cliffordMulRightX, cliffordDiracRight, FourierTransform.fourier_sum, Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [TemperedDistribution.lineDerivOp_fourier_eq, FourierTransform.fourier_smul, neg_smul, neg_neg]

variable {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
include hφ hcs

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
include hP

/-- **CASE A of [BDKD06b, §3], the limit**: `W_{−m−p_e−2l−1,p} = a_m lim_{μ→−2l−2}⟨Fp r₊^μ,
Σ²_p[φ]⟩`, the monomial pseudofunction `Fp r₊^{−2l−2}`, coordinate `ℓ`. -/
theorem tendsto_weightedFinitePartCont_weightW_odd (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (l : ℕ) :
    Tendsto (fun z : ℂ => weightedFinitePartCont m (p % 2) (weightW P ℓ) φ
        (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (((-(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - (2 * l + 1 : ℕ) : ℝ)) : ℂ))
      (𝓝 (ℓ (sphericalMonogenicW m p P (-(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - (2 * l + 1 : ℕ)) φ) :
        ℂ)) :=
  hP.tendsto_weightedFinitePartCont_weightW hφ hcs hm ℓ (2 * l + 1) fun l' h => by
    have h' : ((2 * (p / 2) + (2 * l + 1) : ℕ) : ℝ) = ((2 * p + 2 * l' : ℕ) : ℝ) := by
      push_cast at h ⊢; linarith
    have := Nat.cast_injective h'
    omega

/-- **CASE B of [BDKD06b, §3], the limit at the removable points**: for `l < p − p_e/2`,
`W_{−m−p_e−2l,p} = a_m lim_{μ→−2l−1}⟨Fp r₊^μ, Σ²_p[φ]⟩`, the pseudofunction `Fp r₊^{−2l−1}`. -/
theorem tendsto_weightedFinitePartCont_weightW_even (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {l : ℕ} (hl : p / 2 + l < p) :
    Tendsto (fun z : ℂ => weightedFinitePartCont m (p % 2) (weightW P ℓ) φ
        (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (((-(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - (2 * l : ℕ) : ℝ)) : ℂ))
      (𝓝 (ℓ (sphericalMonogenicW m p P (-(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - (2 * l : ℕ)) φ) :
        ℂ)) :=
  hP.tendsto_weightedFinitePartCont_weightW hφ hcs hm ℓ (2 * l) fun l' h => by
    have h' : ((2 * (p / 2) + 2 * l : ℕ) : ℝ) = ((2 * p + 2 * l' : ℕ) : ℝ) := by
      push_cast at h ⊢; linarith
    have := Nat.cast_injective h'
    omega

end IsVectorMonogenicHomogeneous

end Wrappers

/-! ## The refined [BDS03, Propositions 5.1–5.3] -/

section Refined

variable {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
include hφ hcs

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
include hP

omit hcs in
/-- `Δᴷ(ℓ(xP_px)φ)(0) = ∑ᵢₖⱼ ℓ(eᵢeₖeⱼ) Δᴷ(xᵢPₖxⱼφ)(0)`. -/
theorem hessianTrace_iterate_weightW_eq_coord (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (K : ℕ) :
    hessianTrace^[K] (fun x => weightW P ℓ x * φ x) 0 =
      ∑ i, ∑ k, ∑ j, ℓ (𝐠 i * 𝐠 k * 𝐠 j) * hessianTrace^[K] (fun x => x i * P k x * x j * φ x) 0 := by
  have hs : ∀ i k j, ContDiff ℝ ∞ fun x => x i * P k x * x j * φ x := fun i k j =>
    (hP.contDiff_sandwich i k j).mul hφ
  have hfun : (fun x => weightW P ℓ x * φ x) = fun x =>
      ∑ i, ∑ k, ∑ j, ℓ (𝐠 i * 𝐠 k * 𝐠 j) * (x i * P k x * x j * φ x) := by
    funext x
    rw [weightW, ι_eq_sum_smul_generator, show (∑ i, x i • ιₘ (standardBasisVector i)) =
      ∑ i, x i • 𝐠 i from rfl, ← sum_sum_sum_smul_generator_sandwich]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j _ => by ring
  rw [hfun, hessianTrace_iterate_sum Finset.univ (fun i _ => ContDiff.sum fun k _ =>
    ContDiff.sum fun j _ => contDiff_const.mul (hs i k j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hessianTrace_iterate_sum Finset.univ (fun k _ => ContDiff.sum fun j _ =>
    contDiff_const.mul (hs i k j))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hessianTrace_iterate_sum Finset.univ (fun j _ => contDiff_const.mul (hs i k j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hessianTrace_iterate_const_mul (hs i k j)]

/-- **[BDS03, Propositions 5.1–5.3] refined by (3.2)** [BDKD06b, Lemma 4.1, proof]: for every real
`λ ∉ {−m − 2p − 2l + 1}`, `U_{λ,p}∂ = (λ − 1)W_{λ−1,p} + (m − 2)T_{λ−1,p}` — at the points
`λ = −m − p_e − 2l + 1` with `p_e/2 + l < p` the δ-term of [BDS03, Proposition 5.3] vanishes. -/
theorem rightDirac_sphericalMonogenicU_of_ne (hm : 0 < m) {s : ℝ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * p - 2 * l + 1) :
    rightDiracFunctional (sphericalMonogenicU m p P s) φ =
      (s - 1) • sphericalMonogenicW m p P (s - 1) φ +
        ((m : ℝ) - 2) • sphericalMonogenicT m p P (s - 1) φ := by
  by_cases hν : ∀ n : ℕ, Even n → (0 < n ∨ p % 2 = 0) →
      s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -n
  · exact (dirac_cliffordSphericalUV_W_of_ne hm hP sum_euclideanCliffordGenerator_sandwich hφ hcs
      hν).1
  push Not at hν
  obtain ⟨n, ⟨l, rfl⟩, -, hn⟩ := hν
  have hsl : s = -(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + 1 := by push_cast at hn ⊢; linarith
  have hK : p / 2 + l + 1 ≤ p := by
    by_contra hK
    push Not at hK
    refine hs (p / 2 + l - p) ?_
    rw [hsl, Nat.cast_sub (by omega)]
    push_cast; ring
  have h := (dirac_cliffordSphericalUV_W_at_even hm hP sum_euclideanCliffordGenerator_sandwich hφ
    hcs l).1
  rw [← hsl] at h
  have hX : ∑ i, ∑ k, ∑ j, ((sphereMeasure m).real univ /
      ((2 * (p / 2 + l + 1)).factorial *
        (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial / (2 * (p / 2 + l + 1)).factorial *
          (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2)))) *
        (hessianTrace^[p / 2 + l + 1] (fun x => x i * P k x * x j * φ x)) 0) •
        (𝐠 i * 𝐠 k * 𝐠 j) = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun ℓ => ?_
    have h0 := hP.hessianTrace_iterate_weightW_mul_apply_zero_of_le hφ hm hcs ℓ hK
    rw [hP.hessianTrace_iterate_weightW_eq_coord hφ ℓ] at h0
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [show ∑ i, ∑ k, ∑ j, ((sphereMeasure m).real univ /
        ((2 * (p / 2 + l + 1)).factorial *
          (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial / (2 * (p / 2 + l + 1)).factorial *
            (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2)))) *
          (hessianTrace^[p / 2 + l + 1] (fun x => x i * P k x * x j * φ x)) 0) *
          ℓ (𝐠 i * 𝐠 k * 𝐠 j) = ((sphereMeasure m).real univ /
        ((2 * (p / 2 + l + 1)).factorial *
          (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial / (2 * (p / 2 + l + 1)).factorial *
            (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2))))) *
          ∑ i, ∑ k, ∑ j, ℓ (𝐠 i * 𝐠 k * 𝐠 j) *
            hessianTrace^[p / 2 + l + 1] (fun x => x i * P k x * x j * φ x) 0 by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun j _ => by ring, h0, mul_zero]
  rw [h, hX, add_zero, show -(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l = s - 1 by rw [hsl]; ring,
    show (m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l = -(s - 1) by rw [hsl]; ring, neg_smul,
    sub_neg_eq_add, add_comm]

end IsVectorMonogenicHomogeneous

end Refined

/-- **The proof of [BDKD06b, Lemma 4.1 (ii)], as printed**: `⟨U_{λ,p}∂, φ⟩ = −(m − 2)⟨T_{λ−1,p}, φ⟩ +
(λ − 1)⟨W_{λ−1,p}, φ⟩` for `λ ≠ −m − 2p − 2l + 1` fails: the sign of `(m − 2)` is wrong (it is
`+(m − 2)`, [BDS03, Proposition 5.1], `dirac_cliffordSphericalUV_W_of_ne`). At `m = 3`, `p = 0`,
`P_0 = e₀`, `λ = 1` and a bump `φ ≥ 0`, the two forms differ by `2T_{0,0} = 2(∫φ)e₀ ≠ 0`. -/
theorem not_forall_rightDirac_sphericalMonogenicU_printed :
    ¬ ∀ (m p : ℕ) (P : Fin m → EuclideanPoint m → ℝ), IsVectorMonogenicHomogeneous p P →
      ∀ φ : EuclideanPoint m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ s : ℝ,
        (∀ l : ℕ, s ≠ -(m : ℝ) - 2 * p - 2 * l + 1) →
        rightDiracFunctional (cliffordSphericalU m p P 𝐠 s) φ =
          -((m : ℝ) - 2) • cliffordSphericalT m p P 𝐠 (s - 1) φ +
            (s - 1) • cliffordSphericalW m p P 𝐠 (s - 1) φ := by
  intro h
  let bmp : ContDiffBump (0 : EuclideanPoint 3) := ⟨1, 2, one_pos, one_lt_two⟩
  set P0 : Fin 3 → EuclideanPoint 3 → ℝ := fun k _ => if k = 0 then (1 : ℝ) else 0 with hP0
  have hP : IsVectorMonogenicHomogeneous 0 P0 := isVectorMonogenicHomogeneous_const 3 0
  have h1 := h 3 0 P0 hP bmp
    bmp.contDiff bmp.hasCompactSupport 1 (fun l hl => by
      have : (0 : ℝ) ≤ l := l.cast_nonneg
      push_cast at hl
      linarith)
  have h2 := (dirac_cliffordSphericalUV_W_of_ne (by norm_num) hP
    sum_euclideanCliffordGenerator_sandwich bmp.contDiff bmp.hasCompactSupport (s := 1)
    (fun n _ _ h => by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      push_cast at h
      linarith)).1
  rw [h2] at h1
  have hT : cliffordSphericalT 3 0 P0 𝐠 (1 - 1) bmp = (∫ y, bmp y) • 𝐠 0 := by
    rw [cliffordSphericalT_eq_integral (by norm_num) hP bmp.contDiff bmp.hasCompactSupport
      (by norm_num), Fin.sum_univ_three]
    simp [hP0]
  have h3 : (2 : ℝ) • cliffordSphericalT 3 0 P0 𝐠 (1 - 1) bmp = 0 := by
    have : ((3 : ℕ) : ℝ) - 2 = 1 := by norm_num
    rw [this] at h1
    have h1' := sub_eq_zero.2 h1
    rw [show (1 - 1 : ℝ) • cliffordSphericalW 3 0 P0 𝐠 (1 - 1) bmp + (1 : ℝ) •
        cliffordSphericalT 3 0 P0 𝐠 (1 - 1) bmp - (-(1 : ℝ) • cliffordSphericalT 3 0 P0 𝐠 (1 - 1) bmp +
          (1 - 1 : ℝ) • cliffordSphericalW 3 0 P0 𝐠 (1 - 1) bmp) =
        (2 : ℝ) • cliffordSphericalT 3 0 P0 𝐠 (1 - 1) bmp by module] at h1'
    exact h1'
  rw [hT, smul_smul] at h3
  have hpos : 0 < ∫ y, bmp y := bmp.integral_pos
  exact generator_ne_zero 0 ((smul_eq_zero.1 h3).resolve_left (by positivity))

end CliffordAnalysis

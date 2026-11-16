/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Smooth.PlaneDirac
public import CliffordAnalysis.Spherical.GeneralizedHilbertKernels
public import ClassicalAnalysis.NormalizedRadial.PlaneConvolution

/-!
# The four families `T*`, `U*`, `V*`, `W*` in the geometric algebra `ℝ_{2,0}`

[BDKD06c] restates the families of [BDKD06], [BDKD06b] in the plane, in the geometric algebra
`ℝ_{2,0}` (`Euclidean/PlaneGeometricAlgebra.lean`, `Smooth/PlaneDirac.lean`).  An `ℝ_{2,0}`-valued tempered distribution is read
through every linear functional `ℓ` on `ℝ_{2,0}` (`PlaneDist`), as the library reads the
`Cl_{0,m}`-valued ones.  Here:

* `planeOf` — a `Cl_{0,2}`-valued distribution read in `ℝ_{2,0}` through `ψ`;
  `planeMulLeftX`, `planeMulRightX`, `planeDiracLeft`, `planeDiracRight` — `x` and `∂` from both
  sides; `planeMulLeftX_planeOf`, … — **the dictionary**: `x·ψ(A) = ψ(x̂·Â)` read through
  `ℓ ↦ −ℓ∘ψ∘ ̂`, from `ψ(eⱼa) = eⱼψ(â)`.
* `planeTStar`, `planeUStar`, `planeVStar`, `planeWStar` — **`T*_{λ,p}`, `U*_{λ,p}`, `V*_{λ,p}`,
  `W*_{λ,p}` of `ℝ_{2,0}`** for a vector-valued homogeneous monogenic `P_p = P₁e₁ + P₂e₂`; their
  weights are `ℓ(P_p)`, `ℓ(xP_p)`, `ℓ(P_px)`, `ℓ(xP_px)` computed in `ℝ_{2,0}`
  (`planeTStar_eq`, `planeUStar_eq`, `planeVStar_eq`, `planeWStar_eq`); `planeW` — the finite part
  `W_{λ,p}`, and `planeDiracRight_planeUStar_neg` — `U*_{−2p−1,p}∂` [BDKD06c, Proposition 3.2 (ii)].
* `planeT`, `planeU`, `planeV` — the finite parts `T_{λ,p}`, `U_{λ,p}`, `V_{λ,p}` of `ℝ_{2,0}`;
  `tendsto_planeU_principalValue`, … — **[BDKD06c, (5.1)]**, `U_{−p−2,p} = Pv ωP_p(ω)/r²`, …;
  `hasPrincipalValueFourier_planeU`, … — **their symbols** [BDKD06c, §5.1]; and
  `sum_integral_sphere_planeKernels` — the cancellation, all read from `Cl_{0,2}` through `ψ`
  (`ψ(eₖ) = eₖ`, `ψ(eᵢeₖ) = −eᵢeₖ`, `ψ(eᵢeₖeⱼ) = −eᵢeₖeⱼ`).
* `planeTStarOne`, `planeUStarOne` — **the families at `P₀ = 1`** (`V* = U*`, `W* = T*`), with
  Proposition 3.2 at `p = 0` and `planeFundamental`, **`E = x/(2π|x|²)` and `∂E = δ`**.
* `iterate_two_mul_planeDiracLeft_planeUStar`, `iterate_odd_planeDiracLeft_planeTStar` — `∂ᵖ` of the
  families in `ℝ_{2,0}` (`∂²U*_λ = 2π(λ − 1)U*_{λ−2}`, the sign of `∂² = Δ`);
  `planeUStar_eq_iterate_planeTStar`, `planeUStar_eq_iterate_planeUStar` — **[BDKD06c, Remark 5.8]
  in `ℝ_{2,0}`**: `(2/a_{3,p})U*_{−2p−2,p} = c∂ᵖT_{−p−2,p}` (odd `p`), `c∂ᵖU_{−p−2,p}` (even `p`).
* `IsVectorMonogenicHomogeneous.planeDirac_outer` — **`Q_p = xP_p/|x|^{2p+2}` is monogenic** off the
  origin, the inversion of `P_p` read through `ψ`.
* `IsPlaneConvolution` — the convolution of `ℝ_{2,0}`-valued distributions, coordinatewise in the
  basis `ψ(e_A)`; `isPlaneConvolution_planeOf_of_fourier` — vector symbols of `Cl_{0,2}` read in
  `ℝ_{2,0}` (`ψ(v)ψ(w) = −ψ(vw)`); `isPlaneConvolution_hilbertT` — **[BDKD06c, (5.3)]**;
  `not_forall_not_isPlaneConvolution_planeTStar_printed` — the "no analogue of `P(4)`" fails.
* `not_planeUStar_testSchwartz_exceptional_printed`, `…_planeVStar_…`, `…_planeWStar_…` — the printed
  signs `(−1)^{p+1}` of the exceptional values fail in `ℝ_{2,0}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra
open scoped ContDiff SchwartzMap FourierTransform LineDeriv Laplacian

namespace CliffordAnalysis

open ClassicalAnalysis

local notation "𝐠" => euclideanCliffordGenerator

/-- An `ℝ_{2,0}`-valued tempered distribution on `ℝ²`, read through every linear functional. -/
abbrev PlaneDist := Module.Dual ℝ PlaneAlgebra → 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)

/-- A `Cl_{0,2}`-valued distribution read in `ℝ_{2,0}` through `ψ`: `ℓ(ψA) = (ℓ ∘ ψ)(A)`. -/
def planeOf (A : Module.Dual ℝ (EuclideanCliffordAlgebra 2) → 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) :
    PlaneDist :=
  fun ℓ => A (ℓ ∘ₗ planeTransfer.toLinearMap)

/-- `ℓ(xA) = ∑ⱼ xⱼ ℓ(eⱼA)` in `ℝ_{2,0}`. -/
def planeMulLeftX (A : PlaneDist) : PlaneDist := fun ℓ =>
  ∑ j, innerCoordMul (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single j 1)
    (A (ℓ ∘ₗ LinearMap.mulLeft ℝ (planeGen j)))

/-- `ℓ(Ax) = ∑ⱼ xⱼ ℓ(Aeⱼ)` in `ℝ_{2,0}`. -/
def planeMulRightX (A : PlaneDist) : PlaneDist := fun ℓ =>
  ∑ j, innerCoordMul (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single j 1)
    (A (ℓ ∘ₗ LinearMap.mulRight ℝ (planeGen j)))

/-- `ℓ(∂A) = ∑ⱼ ∂ⱼ ℓ(eⱼA)` in `ℝ_{2,0}`. -/
def planeDiracLeft (A : PlaneDist) : PlaneDist := fun ℓ =>
  ∑ j, ∂_{EuclideanSpace.single j (1 : ℝ)} (A (ℓ ∘ₗ LinearMap.mulLeft ℝ (planeGen j)))

/-- `ℓ(A∂) = ∑ⱼ ∂ⱼ ℓ(Aeⱼ)` in `ℝ_{2,0}`. -/
def planeDiracRight (A : PlaneDist) : PlaneDist := fun ℓ =>
  ∑ j, ∂_{EuclideanSpace.single j (1 : ℝ)} (A (ℓ ∘ₗ LinearMap.mulRight ℝ (planeGen j)))

/-- The functional `−ℓ ∘ ψ ∘ ̂` through which `x` and `∂` of `ℝ_{2,0}` are read in `Cl_{0,2}`. -/
def planeTwist (ℓ : Module.Dual ℝ PlaneAlgebra) : Module.Dual ℝ (EuclideanCliffordAlgebra 2) :=
  -(ℓ ∘ₗ planeTransfer.toLinearMap ∘ₗ (involute (Q := euclideanQuadraticForm 2)).toLinearMap)

theorem planeTwist_mulLeft (ℓ : Module.Dual ℝ PlaneAlgebra) (j : Fin 2) :
    ℓ ∘ₗ LinearMap.mulLeft ℝ (planeGen j) ∘ₗ planeTransfer.toLinearMap =
      planeTwist ℓ ∘ₗ LinearMap.mulLeft ℝ (𝐠 j) := by
  refine LinearMap.ext fun a => ?_
  simp only [planeTwist, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.neg_apply, AlgHom.toLinearMap_apply, map_mul, involute_gen,
    neg_mul, planeTransfer_gen_mul, involute_involute, map_neg, neg_neg]

theorem planeTwist_mulRight (ℓ : Module.Dual ℝ PlaneAlgebra) (j : Fin 2) :
    ℓ ∘ₗ LinearMap.mulRight ℝ (planeGen j) ∘ₗ planeTransfer.toLinearMap =
      planeTwist ℓ ∘ₗ LinearMap.mulRight ℝ (𝐠 j) := by
  refine LinearMap.ext fun a => ?_
  simp only [planeTwist, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.mulRight_apply, LinearMap.neg_apply, AlgHom.toLinearMap_apply, map_mul, involute_gen,
    mul_neg, planeTransfer_mul_gen, involute_involute, map_neg, neg_neg]

/-- **`x·ψ(A)`**, read in `Cl_{0,2}`. -/
theorem planeMulLeftX_planeOf (A : Module.Dual ℝ (EuclideanCliffordAlgebra 2) →
    𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    planeMulLeftX (planeOf A) ℓ = cliffordMulLeftX A (planeTwist ℓ) := by
  simp only [planeMulLeftX, planeOf, cliffordMulLeftX, LinearMap.comp_assoc, planeTwist_mulLeft]

/-- **`ψ(A)·x`**, read in `Cl_{0,2}`. -/
theorem planeMulRightX_planeOf (A : Module.Dual ℝ (EuclideanCliffordAlgebra 2) →
    𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    planeMulRightX (planeOf A) ℓ = cliffordMulRightX A (planeTwist ℓ) := by
  simp only [planeMulRightX, planeOf, cliffordMulRightX, LinearMap.comp_assoc, planeTwist_mulRight]

/-- **`∂ψ(A)`**, read in `Cl_{0,2}`. -/
theorem planeDiracLeft_planeOf (A : Module.Dual ℝ (EuclideanCliffordAlgebra 2) →
    𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    planeDiracLeft (planeOf A) ℓ = cliffordDiracLeft A (planeTwist ℓ) := by
  simp only [planeDiracLeft, planeOf, cliffordDiracLeft, LinearMap.comp_assoc, planeTwist_mulLeft]

/-- **`ψ(A)∂`**, read in `Cl_{0,2}`. -/
theorem planeDiracRight_planeOf (A : Module.Dual ℝ (EuclideanCliffordAlgebra 2) →
    𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    planeDiracRight (planeOf A) ℓ = cliffordDiracRight A (planeTwist ℓ) := by
  simp only [planeDiracRight, planeOf, cliffordDiracRight, LinearMap.comp_assoc, planeTwist_mulRight]

theorem planeDiracLeft_smul (c : ℂ) (A : PlaneDist) :
    planeDiracLeft (fun ℓ => c • A ℓ) = fun ℓ => c • planeDiracLeft A ℓ := by
  funext ℓ
  simp only [planeDiracLeft, LineDeriv.lineDerivOp_smul, Finset.smul_sum]

theorem iterate_planeDiracLeft_smul (n : ℕ) (c : ℂ) (A : PlaneDist) :
    planeDiracLeft^[n] (fun ℓ => c • A ℓ) = fun ℓ => c • planeDiracLeft^[n] A ℓ := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, planeDiracLeft_smul, ih]

/-! ### The Fourier transform: [BDKD06c, (2.1)] -/

/-- **`F[∂A] = 2πi uF[A]`** in `ℝ_{2,0}`. -/
theorem fourier_planeDiracLeft (A : PlaneDist) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    𝓕 (planeDiracLeft A ℓ) = (2 * Real.pi * Complex.I) • planeMulLeftX (fun ℓ' => 𝓕 (A ℓ')) ℓ := by
  simp only [planeDiracLeft, planeMulLeftX, FourierTransform.fourier_sum,
    fourier_lineDerivOp_eq_innerCoordMul, Finset.smul_sum]

/-- **`2πi F[xA] = −∂F[A]`** in `ℝ_{2,0}`. -/
theorem fourier_planeMulLeftX (A : PlaneDist) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    (2 * Real.pi * Complex.I) • 𝓕 (planeMulLeftX A ℓ) =
      -planeDiracLeft (fun ℓ' => 𝓕 (A ℓ')) ℓ := by
  simp only [planeMulLeftX, planeDiracLeft, FourierTransform.fourier_sum, Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [TemperedDistribution.lineDerivOp_fourier_eq, FourierTransform.fourier_smul, neg_smul, neg_neg]

/-- **`2πi F[Ax] = −F[A]∂`** in `ℝ_{2,0}`. -/
theorem fourier_planeMulRightX (A : PlaneDist) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    (2 * Real.pi * Complex.I) • 𝓕 (planeMulRightX A ℓ) =
      -planeDiracRight (fun ℓ' => 𝓕 (A ℓ')) ℓ := by
  simp only [planeMulRightX, planeDiracRight, FourierTransform.fourier_sum, Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [TemperedDistribution.lineDerivOp_fourier_eq, FourierTransform.fourier_smul, neg_smul, neg_neg]

/-! ### The weights -/

theorem ι_eq_sum_gen (y : EuclideanPoint 2) :
    ι (euclideanQuadraticForm 2) y = ∑ j, y j • 𝐠 j :=
  ι_eq_sum_smul_generator y

theorem weightT_planeTwist (P : Fin 2 → EuclideanPoint 2 → ℝ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    weightT P 𝐠 (planeTwist ℓ) = weightT P 𝐠 (ℓ ∘ₗ planeTransfer.toLinearMap) := by
  funext y
  simp only [weightT, planeTwist, LinearMap.neg_apply, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply, map_sum, map_smul, involute_gen, map_neg, neg_neg]

theorem weightU_planeTwist (P : Fin 2 → EuclideanPoint 2 → ℝ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    weightU P 𝐠 (planeTwist ℓ) = weightU P 𝐠 (-(ℓ ∘ₗ planeTransfer.toLinearMap)) := by
  funext y
  simp only [weightU, planeTwist, LinearMap.neg_apply, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply, map_sum, map_smul, map_mul, involute_gen, neg_mul_neg]

theorem weightV_planeTwist (P : Fin 2 → EuclideanPoint 2 → ℝ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    weightV P 𝐠 (planeTwist ℓ) = weightV P 𝐠 (-(ℓ ∘ₗ planeTransfer.toLinearMap)) := by
  funext y
  simp only [weightV, planeTwist, LinearMap.neg_apply, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply, map_sum, map_smul, map_mul, involute_gen, neg_mul_neg]

theorem weightW_planeTwist (P : Fin 2 → EuclideanPoint 2 → ℝ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    weightW P (planeTwist ℓ) = weightW P (ℓ ∘ₗ planeTransfer.toLinearMap) := by
  funext y
  simp only [weightW, planeTwist, LinearMap.neg_apply, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply, map_sum, map_smul, map_mul, involute_gen, involute_ι, smul_neg,
    Finset.sum_neg_distrib, neg_mul, mul_neg, neg_neg, map_neg]

theorem harmonicPartW_planeTwist (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ)
    (ℓ : Module.Dual ℝ PlaneAlgebra) :
    harmonicPartW p P (planeTwist ℓ) = harmonicPartW p P (ℓ ∘ₗ planeTransfer.toLinearMap) := by
  funext y
  simp only [harmonicPartW]
  rw [weightW_planeTwist, weightT_planeTwist]

/-! ### The families of `ℝ_{2,0}` -/

/-- **`T*_{λ,p}` of `ℝ_{2,0}`** for `P_p = P₁e₁ + P₂e₂`. -/
def planeTStar (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) (s : ℂ) : PlaneDist :=
  planeOf fun ℓ => sphericalTStarDual 2 p P 𝐠 ℓ s

/-- **`U*_{λ,p}` of `ℝ_{2,0}`**: a vector times a vector is `ψ` of minus their product in `Cl_{0,2}`. -/
def planeUStar (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) (s : ℂ) : PlaneDist :=
  planeOf fun ℓ => sphericalUStarCoord 2 p P 𝐠 (-ℓ) s

/-- **`V*_{λ,p}` of `ℝ_{2,0}`**. -/
def planeVStar (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) (s : ℂ) : PlaneDist :=
  planeOf fun ℓ => sphericalVStarCoord 2 p P 𝐠 (-ℓ) s

/-- **`W*_{λ,p}` of `ℝ_{2,0}`**. -/
def planeWStar (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) (s : ℂ) : PlaneDist :=
  planeOf fun ℓ => sphericalWStarCoord 2 p P (-ℓ) s

/-- **The weight of `T*_{λ,p}` is `ℓ(P_p)` in `ℝ_{2,0}`.** -/
theorem planeTStar_eq (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) (s : ℂ)
    (ℓ : Module.Dual ℝ PlaneAlgebra) :
    planeTStar p P s ℓ = solidHarmonicTStar (EuclideanSpace ℝ (Fin 2))
      ((fun y => ℓ (∑ k, P k y • planeGen k)) ∘ euclideanSpaceEquiv 2) p s := by
  simp only [planeTStar, planeOf, sphericalTStarDual]
  congr 2
  funext y
  simp [weightT]

/-- **The weight of `U*_{λ,p}` is `ℓ(xP_p)` in `ℝ_{2,0}`.** -/
theorem planeUStar_eq (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) (s : ℂ)
    (ℓ : Module.Dual ℝ PlaneAlgebra) :
    planeUStar p P s ℓ = solidHarmonicTStar (EuclideanSpace ℝ (Fin 2))
      ((fun y => ℓ (planeVec y * ∑ k, P k y • planeGen k)) ∘ euclideanSpaceEquiv 2) (p + 1)
        (s - 1) := by
  simp only [planeUStar, planeOf, sphericalUStarCoord]
  congr 2
  funext y
  simp only [Function.comp_apply, weightU, LinearMap.neg_apply, LinearMap.coe_comp,
    LinearEquiv.coe_coe, map_sum, map_smul, planeTransfer_gen_mul, involute_gen, map_neg,
    planeTransfer_gen, mul_neg, neg_neg]
  simp only [planeVec_eq_sum, Fin.sum_univ_two, add_mul, smul_mul_assoc, mul_add, mul_smul_comm,
    map_add, map_smul, smul_eq_mul]
  ring

/-- **The weight of `V*_{λ,p}` is `ℓ(P_px)` in `ℝ_{2,0}`.** -/
theorem planeVStar_eq (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) (s : ℂ)
    (ℓ : Module.Dual ℝ PlaneAlgebra) :
    planeVStar p P s ℓ = solidHarmonicTStar (EuclideanSpace ℝ (Fin 2))
      ((fun y => ℓ ((∑ k, P k y • planeGen k) * planeVec y)) ∘ euclideanSpaceEquiv 2) (p + 1)
        (s - 1) := by
  simp only [planeVStar, planeOf, sphericalVStarCoord]
  congr 2
  funext y
  simp only [Function.comp_apply, weightV, LinearMap.neg_apply, LinearMap.coe_comp,
    LinearEquiv.coe_coe, map_sum, map_smul, planeTransfer_gen_mul, involute_gen, map_neg,
    planeTransfer_gen, mul_neg, neg_neg]
  simp only [planeVec_eq_sum, Fin.sum_univ_two, add_mul, smul_mul_assoc, mul_add, mul_smul_comm,
    map_add, map_smul, smul_eq_mul]
  ring

theorem planeTransfer_gen_mul_gen_mul_gen (a b c : Fin 2) :
    planeTransfer (𝐠 a * 𝐠 b * 𝐠 c) = -(planeGen a * planeGen b * planeGen c) := by
  rw [mul_assoc, planeTransfer_gen_mul, map_mul, involute_gen, involute_gen, neg_mul_neg,
    planeTransfer_gen_mul, involute_gen, map_neg, planeTransfer_gen, mul_neg, mul_neg, mul_assoc]

/-- The weight `ℓ(xP_px)` of `W_{λ,p}` read through `−ℓ ∘ ψ` is `ℓ(xP_px)` computed in `ℝ_{2,0}`. -/
theorem weightW_neg_planeTransfer (P : Fin 2 → EuclideanPoint 2 → ℝ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    weightW P (-(ℓ ∘ₗ planeTransfer.toLinearMap)) =
      fun y => ℓ (planeVec y * (∑ k, P k y • planeGen k) * planeVec y) := by
  funext y
  simp only [weightW, LinearMap.neg_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, ι_eq_sum_gen]
  simp only [planeVec_eq_sum, Fin.sum_univ_two, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    map_add, map_smul, smul_eq_mul, planeTransfer_gen_mul_gen_mul_gen, map_neg, Function.comp_apply]
  ring

/-- **The weight of `W*_{λ,p}` is `ℓ(xP_px)` in `ℝ_{2,0}`**, harmonic since `m = 2`:
`W*_{λ,p} = ((λ + 2)/2 + p)/π T*_{λ−2,ℓ(xP_px)}`. -/
theorem planeWStar_eq (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) (s : ℂ)
    (ℓ : Module.Dual ℝ PlaneAlgebra) :
    planeWStar p P s ℓ = (((s + 2) / 2 + p) / (Real.pi : ℂ)) •
      solidHarmonicTStar (EuclideanSpace ℝ (Fin 2))
        ((fun y => ℓ (planeVec y * (∑ k, P k y • planeGen k) * planeVec y)) ∘ euclideanSpaceEquiv 2)
          (p + 2) (s - 2) := by
  have hH : ∀ L : Module.Dual ℝ (EuclideanCliffordAlgebra 2),
      harmonicPartW p P L = weightW P L := fun L => by
    funext y; simp [harmonicPartW]
  have hW : sphericalWStarCoord 2 p P (-(ℓ ∘ₗ planeTransfer.toLinearMap)) s =
      (((s + 2) / 2 + p) / (Real.pi : ℂ)) • solidHarmonicTStar (EuclideanSpace ℝ (Fin 2))
        (weightW P (-(ℓ ∘ₗ planeTransfer.toLinearMap)) ∘ euclideanSpaceEquiv 2) (p + 2) (s - 2) := by
    ext φ; simp [sphericalWStarCoord, hH]
  rw [planeWStar, planeOf, hW, weightW_neg_planeTransfer]

/-! ### The families at `P₀ = 1`: [BDKD06c, §2.1, Proposition 3.2] -/

/-- **`T*_{λ,0}` of `ℝ_{2,0}` for `P₀ = 1`**: `ℓ(T*_λ) = ℓ(1)T*_λ`. -/
def planeTStarOne (s : ℂ) : PlaneDist := fun ℓ => (ℓ 1 : ℂ) • tStar (EuclideanSpace ℝ (Fin 2)) s

/-- **`U*_{λ,0}` of `ℝ_{2,0}` for `P₀ = 1`**: the weight `ℓ(x)`, `ℓ(U*_λ) = ∑ⱼ ℓ(eⱼ)U*_{λ,eⱼ}`;
`V*_{λ,0} = U*_{λ,0}` (`x·1 = 1·x`). -/
def planeUStarOne (s : ℂ) : PlaneDist := fun ℓ =>
  ∑ j, (ℓ (planeGen j) : ℂ) • uStar (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single j 1) s

/-- **`∂T*_{λ,0} = λU*_{λ−1,0}`** in `ℝ_{2,0}`. -/
theorem planeDiracLeft_planeTStarOne (s : ℂ) :
    planeDiracLeft (planeTStarOne s) = fun ℓ => s • planeUStarOne (s - 1) ℓ := by
  funext ℓ
  simp only [planeDiracLeft, planeTStarOne, planeUStarOne, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.mulLeft_apply, mul_one, LineDeriv.lineDerivOp_smul,
    lineDerivOp_tStar, Finset.smul_sum, smul_comm s]

/-- **`T*_{λ,0}∂ = λU*_{λ−1,0}`** in `ℝ_{2,0}`. -/
theorem planeDiracRight_planeTStarOne (s : ℂ) :
    planeDiracRight (planeTStarOne s) = fun ℓ => s • planeUStarOne (s - 1) ℓ := by
  funext ℓ
  simp only [planeDiracRight, planeTStarOne, planeUStarOne, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.mulRight_apply, one_mul, LineDeriv.lineDerivOp_smul,
    lineDerivOp_tStar, Finset.smul_sum, smul_comm s]

theorem sum_lineDerivOp_uStar_plane (s : ℂ) :
    ∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
        (uStar (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 1) s) +
      ∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)}
        (uStar (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 1 1) s) =
        (2 * Real.pi : ℂ) • tStar (EuclideanSpace ℝ (Fin 2)) (s - 1) := by
  have h := sum_lineDerivOp_uStar (EuclideanSpace.basisFun (Fin 2) ℝ) s
  simpa only [Fin.sum_univ_two, EuclideanSpace.basisFun_apply] using h

/-- **`∂U*_{λ,0} = 2πT*_{λ−1,0}`** in `ℝ_{2,0}`: the bivector part `∂₁U*_{λ,e₂} − ∂₂U*_{λ,e₁}`
vanishes. -/
theorem planeDiracLeft_planeUStarOne (s : ℂ) :
    planeDiracLeft (planeUStarOne s) = fun ℓ => (2 * Real.pi : ℂ) • planeTStarOne (s - 1) ℓ := by
  funext ℓ
  simp only [planeDiracLeft, planeUStarOne, planeTStarOne, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mulLeft_apply, Fin.sum_univ_two, LineDeriv.lineDerivOp_add,
    LineDeriv.lineDerivOp_smul, planeGen_mul_self, planeGen_one_mul_zero, map_neg,
    Complex.ofReal_neg]
  rw [lineDerivOp_uStar_comm (EuclideanSpace.single 1 (1 : ℝ)), smul_comm (2 * (Real.pi : ℂ)),
    ← sum_lineDerivOp_uStar_plane]
  module

/-- **`U*_{λ,0}∂ = 2πT*_{λ−1,0}`** in `ℝ_{2,0}`. -/
theorem planeDiracRight_planeUStarOne (s : ℂ) :
    planeDiracRight (planeUStarOne s) = fun ℓ => (2 * Real.pi : ℂ) • planeTStarOne (s - 1) ℓ := by
  funext ℓ
  simp only [planeDiracRight, planeUStarOne, planeTStarOne, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mulRight_apply, Fin.sum_univ_two, LineDeriv.lineDerivOp_add,
    LineDeriv.lineDerivOp_smul, planeGen_mul_self, planeGen_one_mul_zero, map_neg,
    Complex.ofReal_neg]
  rw [lineDerivOp_uStar_comm (EuclideanSpace.single 1 (1 : ℝ)), smul_comm (2 * (Real.pi : ℂ)),
    ← sum_lineDerivOp_uStar_plane]
  module

/-- **The fundamental solution `E = x/(2π|x|²)` of `∂` in `ℝ_{2,0}`** [BDKD06c, §2.1]: `E` is
`U*_{−1,0}/(2π²)` (`U*_{−1,0} = πx/|x|²`), and `∂E = 2πT*_{−2,0}/(2π²) = δ` (`T*_{−2} = πδ`). -/
theorem planeFundamental :
    (∀ ℓ : Module.Dual ℝ PlaneAlgebra,
      IsFunctionDist (((1 / (2 * Real.pi ^ 2) : ℝ) : ℂ) • planeUStarOne (-1) ℓ) fun x =>
        ((ℓ (planeVec (euclideanSpaceEquiv 2 x)) / (2 * Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ)) ∧
      planeDiracLeft (fun ℓ => ((1 / (2 * Real.pi ^ 2) : ℝ) : ℂ) • planeUStarOne (-1) ℓ) =
        fun ℓ => (ℓ 1 : ℂ) • TemperedDistribution.delta (0 : EuclideanSpace ℝ (Fin 2)) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨fun ℓ => ?_, ?_⟩
  · have h := (IsFunctionDist.sum Finset.univ fun j _ =>
      (isFunctionDist_uStar (EuclideanSpace.single j (1 : ℝ)) (s := -1)
        (by simp)).smul (ℓ (planeGen j) : ℂ)).smul (((1 / (2 * Real.pi ^ 2) : ℝ) : ℂ))
    refine (h.congr_ae (Filter.Eventually.of_forall fun x => ?_))
    simp only [radialNormalizer, finrank_euclideanSpace_fin, Fin.sum_univ_two,
      EuclideanSpace.inner_single_right, planeVec_eq_sum, map_add, map_smul, smul_eq_mul]
    norm_num
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hn : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx
      push_cast
      simp only [Complex.cpow_neg_one]
      field_simp
  · funext ℓ
    simp only [planeDiracLeft_smul]
    rw [planeDiracLeft_planeUStarOne]
    simp only [planeTStarOne]
    rw [show (-1 : ℂ) - 1 = -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℂ) by simp; norm_num,
      tStar_neg_finrank, finrank_euclideanSpace_fin]
    have hk : (Real.pi ^ (((2 : ℕ) : ℝ) / 2) / Real.Gamma (((2 : ℕ) : ℝ) / 2) : ℝ) = Real.pi := by
      norm_num
    rw [hk]
    simp only [smul_smul]
    congr 1
    push_cast
    field_simp

/-! ### The families read through `−ℓ ∘ ψ ∘ ̂` -/

theorem sphericalTStarDual_planeTwist (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) (s : ℂ)
    (ℓ : Module.Dual ℝ PlaneAlgebra) :
    sphericalTStarDual 2 p P 𝐠 (planeTwist ℓ) s = planeTStar p P s ℓ := by
  change solidHarmonicTStar _ (weightT P 𝐠 (planeTwist ℓ) ∘ _) p s = _
  rw [weightT_planeTwist]; rfl

theorem sphericalUStarCoord_planeTwist (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) (s : ℂ)
    (ℓ : Module.Dual ℝ PlaneAlgebra) :
    sphericalUStarCoord 2 p P 𝐠 (planeTwist ℓ) s = planeUStar p P s ℓ := by
  change solidHarmonicTStar _ (weightU P 𝐠 (planeTwist ℓ) ∘ _) (p + 1) (s - 1) = _
  rw [weightU_planeTwist]; rfl

theorem sphericalVStarCoord_planeTwist (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) (s : ℂ)
    (ℓ : Module.Dual ℝ PlaneAlgebra) :
    sphericalVStarCoord 2 p P 𝐠 (planeTwist ℓ) s = planeVStar p P s ℓ := by
  change solidHarmonicTStar _ (weightV P 𝐠 (planeTwist ℓ) ∘ _) (p + 1) (s - 1) = _
  rw [weightV_planeTwist]; rfl

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
include hP

theorem sphericalWStarCoord_planeTwist (s : ℂ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    sphericalWStarCoord 2 p P (planeTwist ℓ) s = -planeWStar p P s ℓ := by
  rw [planeWStar, planeOf, hP.sphericalWStarCoord_neg_dual two_pos, neg_neg, sphericalWStarCoord,
    sphericalWStarCoord, harmonicPartW_planeTwist, sphericalTStarDual_planeTwist]
  rfl

theorem sphericalTStarDual_neg_planeTwist (s : ℂ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    sphericalTStarDual 2 p P 𝐠 (-planeTwist ℓ) s = -planeTStar p P s ℓ := by
  rw [hP.sphericalTStarDual_neg two_pos, sphericalTStarDual_planeTwist]

theorem sphericalUStarCoord_neg_planeTwist (s : ℂ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    sphericalUStarCoord 2 p P 𝐠 (-planeTwist ℓ) s = -planeUStar p P s ℓ := by
  rw [hP.sphericalUStarCoord_neg two_pos, sphericalUStarCoord_planeTwist]

theorem sphericalVStarCoord_neg_planeTwist (s : ℂ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    sphericalVStarCoord 2 p P 𝐠 (-planeTwist ℓ) s = -planeVStar p P s ℓ := by
  rw [hP.sphericalVStarCoord_neg two_pos, sphericalVStarCoord_planeTwist]

theorem sphericalWStarCoord_neg_planeTwist (s : ℂ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    sphericalWStarCoord 2 p P (-planeTwist ℓ) s = planeWStar p P s ℓ := by
  rw [hP.sphericalWStarCoord_neg_dual two_pos, hP.sphericalWStarCoord_planeTwist, neg_neg]

/-! ### The Dirac operator: [BDKD06c, Proposition 3.2] -/

/-- **`∂T*_{λ,p} = λU*_{λ−1,p}`** in `ℝ_{2,0}`. -/
theorem planeDiracLeft_planeTStar (s : ℂ) :
    planeDiracLeft (planeTStar p P s) = fun ℓ => s • planeUStar p P (s - 1) ℓ := by
  funext ℓ
  rw [planeTStar, planeDiracLeft_planeOf,
    congrFun (hP.cliffordDiracLeft_sphericalTStar linearIndependent_euclideanCliffordGenerator
      two_pos s), sphericalUStarCoord_planeTwist]

/-- **`T*_{λ,p}∂ = λV*_{λ−1,p}`** in `ℝ_{2,0}`. -/
theorem planeDiracRight_planeTStar (s : ℂ) :
    planeDiracRight (planeTStar p P s) = fun ℓ => s • planeVStar p P (s - 1) ℓ := by
  funext ℓ
  rw [planeTStar, planeDiracRight_planeOf,
    congrFun (hP.cliffordDiracRight_sphericalTStar linearIndependent_euclideanCliffordGenerator
      two_pos s), sphericalVStarCoord_planeTwist]

/-- **`∂W*_{λ,p} = (λ + 2p + 2)V*_{λ−1,p}`** in `ℝ_{2,0}`. -/
theorem planeDiracLeft_planeWStar (s : ℂ) :
    planeDiracLeft (planeWStar p P s) = fun ℓ => (s + 2 * p + 2) • planeVStar p P (s - 1) ℓ := by
  funext ℓ
  rw [planeWStar, planeDiracLeft_planeOf, cliffordDiracLeft_comp_neg (fun ℓ => sphericalWStarCoord 2 p P ℓ s),
    congrFun (hP.cliffordDiracLeft_sphericalWStar two_pos s), hP.sphericalVStarCoord_neg_planeTwist]
  ext φ; simp only [sub_apply, smul_apply, smul_eq_mul, neg_apply]; push_cast; ring

/-- **`W*_{λ,p}∂ = (λ + 2p + 2)U*_{λ−1,p}`** in `ℝ_{2,0}`. -/
theorem planeDiracRight_planeWStar (s : ℂ) :
    planeDiracRight (planeWStar p P s) = fun ℓ => (s + 2 * p + 2) • planeUStar p P (s - 1) ℓ := by
  funext ℓ
  rw [planeWStar, planeDiracRight_planeOf, cliffordDiracRight_comp_neg (fun ℓ => sphericalWStarCoord 2 p P ℓ s),
    congrFun (hP.cliffordDiracRight_sphericalWStar two_pos s), hP.sphericalUStarCoord_neg_planeTwist]
  ext φ; simp; ring

/-- **`∂U*_{λ,p} = 2πT*_{λ−1,p}`** in `ℝ_{2,0}` (in `Cl_{0,2}`, `−2πT*_{λ−1,p}`). -/
theorem planeDiracLeft_planeUStar (s : ℂ) :
    planeDiracLeft (planeUStar p P s) = fun ℓ => (2 * Real.pi : ℂ) • planeTStar p P (s - 1) ℓ := by
  funext ℓ
  rw [planeUStar, planeDiracLeft_planeOf, cliffordDiracLeft_comp_neg (fun ℓ => sphericalUStarCoord 2 p P 𝐠 ℓ s),
    congrFun (hP.cliffordDiracLeft_sphericalUStar linearIndependent_euclideanCliffordGenerator
      two_pos s), hP.sphericalTStarDual_neg_planeTwist, smul_neg, neg_smul, neg_neg]

/-- **`V*_{λ,p}∂ = 2πT*_{λ−1,p}`** in `ℝ_{2,0}`. -/
theorem planeDiracRight_planeVStar (s : ℂ) :
    planeDiracRight (planeVStar p P s) = fun ℓ => (2 * Real.pi : ℂ) • planeTStar p P (s - 1) ℓ := by
  funext ℓ
  rw [planeVStar, planeDiracRight_planeOf, cliffordDiracRight_comp_neg (fun ℓ => sphericalVStarCoord 2 p P 𝐠 ℓ s),
    congrFun (hP.cliffordDiracRight_sphericalVStar linearIndependent_euclideanCliffordGenerator
      two_pos s), hP.sphericalTStarDual_neg_planeTwist, smul_neg, neg_smul, neg_neg]

/-- **`U*_{λ,p}∂ = 2π(λ − 1)/(λ + 2p + 1) W*_{λ−1,p}`** in `ℝ_{2,0}`, `λ ≠ −2p − 1`. -/
theorem planeDiracRight_planeUStar {s : ℂ} (hs : s ≠ -2 * p - 1) :
    planeDiracRight (planeUStar p P s) = fun ℓ =>
      (2 * Real.pi * (s - 1) / (s + 2 * p + 1) : ℂ) • planeWStar p P (s - 1) ℓ := by
  funext ℓ
  rw [planeUStar, planeDiracRight_planeOf, cliffordDiracRight_comp_neg (fun ℓ => sphericalUStarCoord 2 p P 𝐠 ℓ s),
    congrFun (hP.cliffordDiracRight_sphericalUStar two_pos (s := s) (by
      intro h; apply hs; push_cast at h; linear_combination h)),
    hP.sphericalWStarCoord_neg_planeTwist]
  ext φ; simp; ring

/-- **`∂V*_{λ,p} = 2π(λ − 1)/(λ + 2p + 1) W*_{λ−1,p}`** in `ℝ_{2,0}`, `λ ≠ −2p − 1`. -/
theorem planeDiracLeft_planeVStar {s : ℂ} (hs : s ≠ -2 * p - 1) :
    planeDiracLeft (planeVStar p P s) = fun ℓ =>
      (2 * Real.pi * (s - 1) / (s + 2 * p + 1) : ℂ) • planeWStar p P (s - 1) ℓ := by
  funext ℓ
  rw [planeVStar, planeDiracLeft_planeOf, cliffordDiracLeft_comp_neg (fun ℓ => sphericalVStarCoord 2 p P 𝐠 ℓ s),
    congrFun (hP.cliffordDiracLeft_sphericalVStar two_pos (s := s) (by
      intro h; apply hs; push_cast at h; linear_combination h)),
    hP.sphericalWStarCoord_neg_planeTwist]
  ext φ; simp; ring

/-! ### Multiplication by `x`: [BDKD06c, Proposition 3.3] -/

/-- **`xT*_{λ,p} = (λ + 2p + 2)/(2π) U*_{λ+1,p}`** in `ℝ_{2,0}`. -/
theorem planeMulLeftX_planeTStar (s : ℂ) :
    planeMulLeftX (planeTStar p P s) = fun ℓ =>
      ((s + 2 * p + 2) / (2 * Real.pi) : ℂ) • planeUStar p P (s + 1) ℓ := by
  funext ℓ
  rw [planeTStar, planeMulLeftX_planeOf,
    congrFun (hP.cliffordMulLeftX_sphericalTStar linearIndependent_euclideanCliffordGenerator
      two_pos s), sphericalUStarCoord_planeTwist]
  congr 1; push_cast; ring

/-- **`T*_{λ,p}x = (λ + 2p + 2)/(2π) V*_{λ+1,p}`** in `ℝ_{2,0}`. -/
theorem planeMulRightX_planeTStar (s : ℂ) :
    planeMulRightX (planeTStar p P s) = fun ℓ =>
      ((s + 2 * p + 2) / (2 * Real.pi) : ℂ) • planeVStar p P (s + 1) ℓ := by
  funext ℓ
  rw [planeTStar, planeMulRightX_planeOf,
    congrFun (hP.cliffordMulRightX_sphericalTStar linearIndependent_euclideanCliffordGenerator
      two_pos s), sphericalVStarCoord_planeTwist]
  congr 1; push_cast; ring

/-- **`W*_{λ,p}x = (λ + 2p + 2)/(2π) U*_{λ+1,p}`** in `ℝ_{2,0}`. -/
theorem planeMulRightX_planeWStar (s : ℂ) :
    planeMulRightX (planeWStar p P s) = fun ℓ =>
      ((s + 2 * p + 2) / (2 * Real.pi) : ℂ) • planeUStar p P (s + 1) ℓ := by
  funext ℓ
  rw [planeWStar, planeMulRightX_planeOf, cliffordMulRightX_comp_neg (fun ℓ => sphericalWStarCoord 2 p P ℓ s),
    congrFun (hP.cliffordMulRightX_sphericalWStar two_pos s), hP.sphericalUStarCoord_neg_planeTwist]
  ext φ; simp; ring

/-- **`xW*_{λ,p} = (λ + 2p + 2)/(2π) V*_{λ+1,p}`** in `ℝ_{2,0}`. -/
theorem planeMulLeftX_planeWStar (s : ℂ) :
    planeMulLeftX (planeWStar p P s) = fun ℓ =>
      ((s + 2 * p + 2) / (2 * Real.pi) : ℂ) • planeVStar p P (s + 1) ℓ := by
  funext ℓ
  rw [planeWStar, planeMulLeftX_planeOf, cliffordMulLeftX_comp_neg (fun ℓ => sphericalWStarCoord 2 p P ℓ s),
    congrFun (hP.cliffordMulLeftX_sphericalWStar two_pos s), hP.sphericalVStarCoord_neg_planeTwist]
  ext φ; simp; ring

/-- **`xU*_{λ,p} = T*_{λ+1,p}`** in `ℝ_{2,0}` (in `Cl_{0,2}`, `−T*_{λ+1,p}`). -/
theorem planeMulLeftX_planeUStar (s : ℂ) :
    planeMulLeftX (planeUStar p P s) = fun ℓ => planeTStar p P (s + 1) ℓ := by
  funext ℓ
  rw [planeUStar, planeMulLeftX_planeOf, cliffordMulLeftX_comp_neg (fun ℓ => sphericalUStarCoord 2 p P 𝐠 ℓ s),
    congrFun (hP.cliffordMulLeftX_sphericalUStar linearIndependent_euclideanCliffordGenerator
      two_pos s), hP.sphericalTStarDual_neg_planeTwist, neg_neg]

/-- **`V*_{λ,p}x = T*_{λ+1,p}`** in `ℝ_{2,0}`. -/
theorem planeMulRightX_planeVStar (s : ℂ) :
    planeMulRightX (planeVStar p P s) = fun ℓ => planeTStar p P (s + 1) ℓ := by
  funext ℓ
  rw [planeVStar, planeMulRightX_planeOf, cliffordMulRightX_comp_neg (fun ℓ => sphericalVStarCoord 2 p P 𝐠 ℓ s),
    congrFun (hP.cliffordMulRightX_sphericalVStar linearIndependent_euclideanCliffordGenerator
      two_pos s), hP.sphericalTStarDual_neg_planeTwist, neg_neg]

/-- **`U*_{λ,p}x = W*_{λ+1,p}`** in `ℝ_{2,0}`. -/
theorem planeMulRightX_planeUStar (s : ℂ) :
    planeMulRightX (planeUStar p P s) = fun ℓ => planeWStar p P (s + 1) ℓ := by
  funext ℓ
  rw [planeUStar, planeMulRightX_planeOf, cliffordMulRightX_comp_neg (fun ℓ => sphericalUStarCoord 2 p P 𝐠 ℓ s),
    congrFun (hP.cliffordMulRightX_sphericalUStar two_pos s), hP.sphericalWStarCoord_neg_planeTwist]

/-- **`xV*_{λ,p} = W*_{λ+1,p}`** in `ℝ_{2,0}`. -/
theorem planeMulLeftX_planeVStar (s : ℂ) :
    planeMulLeftX (planeVStar p P s) = fun ℓ => planeWStar p P (s + 1) ℓ := by
  funext ℓ
  rw [planeVStar, planeMulLeftX_planeOf, cliffordMulLeftX_comp_neg (fun ℓ => sphericalVStarCoord 2 p P 𝐠 ℓ s),
    congrFun (hP.cliffordMulLeftX_sphericalVStar two_pos s), hP.sphericalWStarCoord_neg_planeTwist]

/-! ### The Fourier spectra: [BDKD06c, Proposition 3.4] -/

/-- **`F[T*_{λ,p}] = i^{−p}T*_{−λ−2p−2,p}`** in `ℝ_{2,0}`. -/
theorem fourier_planeTStar (s : ℂ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    𝓕 (planeTStar p P s ℓ) = ((-Complex.I) ^ p) • planeTStar p P (-s - 2 * p - 2) ℓ := by
  rw [planeTStar, planeOf, hP.fourier_sphericalTStarDual linearIndependent_euclideanCliffordGenerator
    two_pos]
  congr 2; push_cast; ring

/-- **`F[U*_{λ,p}] = i^{−p−1}U*_{−λ−2p−2,p}`** in `ℝ_{2,0}`. -/
theorem fourier_planeUStar (s : ℂ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    𝓕 (planeUStar p P s ℓ) = ((-Complex.I) ^ (p + 1)) • planeUStar p P (-s - 2 * p - 2) ℓ := by
  rw [planeUStar, planeOf, hP.fourier_sphericalUStarCoord linearIndependent_euclideanCliffordGenerator
    two_pos]
  congr 2; push_cast; ring

/-- **`F[V*_{λ,p}] = i^{−p−1}V*_{−λ−2p−2,p}`** in `ℝ_{2,0}`. -/
theorem fourier_planeVStar (s : ℂ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    𝓕 (planeVStar p P s ℓ) = ((-Complex.I) ^ (p + 1)) • planeVStar p P (-s - 2 * p - 2) ℓ := by
  rw [planeVStar, planeOf, hP.fourier_sphericalVStarCoord linearIndependent_euclideanCliffordGenerator
    two_pos]
  congr 2; push_cast; ring

/-- **`F[W*_{λ,p}] = i^{−p}(λ + 2p + 2)/λ W*_{−λ−2p−2,p}`** in `ℝ_{2,0}`, `λ ≠ 0`. -/
theorem fourier_planeWStar {s : ℂ} (hs : s ≠ 0) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    𝓕 (planeWStar p P s ℓ) =
      ((-Complex.I) ^ p * ((s + 2 * p + 2) / s)) • planeWStar p P (-s - 2 * p - 2) ℓ := by
  rw [planeWStar, planeOf, hP.fourier_sphericalWStarCoord two_pos _ hs]
  have h2 : -s - ((2 : ℕ) : ℂ) - 2 * p = -s - 2 * p - 2 := by push_cast; ring
  rw [h2]
  ext φ
  simp [pow_add, planeWStar, planeOf]
  field_simp
  ring

end IsVectorMonogenicHomogeneous

/-! ### The constants `a_{3,p}`, `a_{2,p}` and `T*_{−4}` -/

/-- **The printed `T*_{−4,0} = ¼∂²δ` fails** in `ℝ₂` (`∂² = Δ`): `T*_{−4} = −¼Δδ`
(`tStar_plane_neg_four`), and `T*_{−4} ≠ 0`, since `⟨T*_{−4}, |x|²ψ⟩ = −ψ(0)`. -/
theorem not_tStar_plane_neg_four_printed :
    ¬ ∀ φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ), tStar (EuclideanSpace ℝ (Fin 2)) (-4) φ =
      (1 / 4 : ℂ) * ((fun ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) => Δ ψ)^[1] φ) 0 := by
  intro h
  obtain ⟨ψ, hψ⟩ : ∃ ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ), ψ 0 = 1 :=
    ⟨bumpSchwartz _ 0, bumpSchwartz_self 0⟩
  have hz : ∀ φ, tStar (EuclideanSpace ℝ (Fin 2)) (-4) φ = 0 := fun φ => by
    linear_combination (h φ + tStar_plane_neg_four φ) / 2
  have h1 := tStar_schwartzMul_normSq two_pos (-4) ψ
  have h2 := tStar_neg_finrank_sub_two_mul (V := EuclideanSpace ℝ (Fin 2)) 0 ψ
  rw [finrank_euclideanSpace_fin] at h2
  norm_num [hψ] at h2
  rw [hz, show (-4 : ℂ) + 2 = -2 by norm_num, h2] at h1
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp at h1
  norm_num at h1

/-! ### The exceptional values in `ℝ_{2,0}` -/

theorem neg_planeTransfer_gen_mul_gen (i k : Fin 2) :
    -planeTransfer (𝐠 i * 𝐠 k) = planeGen i * planeGen k := by
  rw [planeTransfer_gen_mul, involute_gen, map_neg, planeTransfer_gen, mul_neg, neg_neg]

/-- **`ψ(vw) = −ψ(v)ψ(w)`** for vectors `v`, `w` of `Cl_{0,2}`: `ψ(eᵢeₖ) = −eᵢeₖ`. -/
theorem planeTransfer_vector_mul_vector (v w : Fin 2 → ℝ) :
    planeTransfer ((∑ j, v j • 𝐠 j) * ∑ k, w k • 𝐠 k) =
      -((∑ j, v j • planeGen j) * ∑ k, w k • planeGen k) := by
  simp only [Fin.sum_univ_two, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul,
    ← neg_planeTransfer_gen_mul_gen]
  module

/-- **`W_{λ,p}` of `ℝ_{2,0}`** [BDKD06c, §3]: `∑ᵢₖⱼ ⟨Fp r₊^{λ+p_e+1}, Σ²_p[φ]⟩ eᵢeₖeⱼ`, the mean of
`rᵉωᵢPₖ(ω)ωⱼφ(rω)` (`cliffordSphericalW` with the products of `ℝ_{2,0}`). -/
def planeW (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) (s : ℝ) (φ : EuclideanPoint 2 → ℝ) :
    PlaneAlgebra :=
  ∑ i, ∑ k, ∑ j, weightedFinitePart 2 (p % 2) (s + ((2 : ℕ) : ℝ) - 1 + ((2 * (p / 2) : ℕ) : ℝ))
    (fun x => x i * P k x * x j) φ • (planeGen i * planeGen k * planeGen j)

/-- `W_{λ,p}` read through `−ℓ ∘ ψ ∘ ̂` is `ℓ(W_{λ,p})` of `ℝ_{2,0}`: `ψ(eᵢeₖeⱼ) = −eᵢeₖeⱼ`, and
`W` is a vector. -/
theorem neg_planeTwist_planeW (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) (s : ℝ)
    (φ : EuclideanPoint 2 → ℝ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    (-planeTwist ℓ) (sphericalMonogenicW 2 p P s φ) = ℓ (planeW p P s φ) := by
  simp only [planeTwist, neg_neg, sphericalMonogenicW, cliffordSphericalW, planeW, LinearMap.coe_comp,
    LinearEquiv.coe_coe, Function.comp_apply, AlgHom.toLinearMap_apply, map_sum, map_smul, map_mul,
    involute_gen, neg_mul, mul_neg, neg_neg, map_neg, planeTransfer_gen_mul_gen_mul_gen]

/-! ### The principal values of `ℝ_{2,0}`: [BDKD06c, (5.1), §5.1] -/

/-- **`T_{λ,p}` of `ℝ_{2,0}`** [BDKD06c, §3]: `∑ₖ ⟨Fp r₊^{λ+p_e+1}, Σ⁰_p[φ]⟩ eₖ`. -/
def planeT (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) (s : ℝ) (φ : EuclideanPoint 2 → ℝ) :
    PlaneAlgebra :=
  ∑ k, weightedFinitePart 2 (p % 2) (s + ((2 : ℕ) : ℝ) - 1 + ((2 * (p / 2) : ℕ) : ℝ)) (P k) φ •
    planeGen k

/-- **`U_{λ,p}` of `ℝ_{2,0}`** [BDKD06c, §3]: `∑ᵢₖ ⟨Fp r₊^{λ+p_e+1}, Σ¹_p[φ]⟩ eᵢeₖ`. -/
def planeU (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) (s : ℝ) (φ : EuclideanPoint 2 → ℝ) :
    PlaneAlgebra :=
  ∑ i, ∑ k, weightedFinitePart 2 (p % 2) (s + ((2 : ℕ) : ℝ) - 1 + ((2 * (p / 2) : ℕ) : ℝ))
    (fun x => x i * P k x) φ • (planeGen i * planeGen k)

/-- **`V_{λ,p}` of `ℝ_{2,0}`** [BDKD06c, §3]: `∑ᵢₖ ⟨Fp r₊^{λ+p_e+1}, Σ³_p[φ]⟩ eₖeᵢ`. -/
def planeV (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) (s : ℝ) (φ : EuclideanPoint 2 → ℝ) :
    PlaneAlgebra :=
  ∑ i, ∑ k, weightedFinitePart 2 (p % 2) (s + ((2 : ℕ) : ℝ) - 1 + ((2 * (p / 2) : ℕ) : ℝ))
    (fun x => x i * P k x) φ • (planeGen k * planeGen i)

/-- `ψ(T_{λ,p}) = T_{λ,p}` of `ℝ_{2,0}`: `ψ(eₖ) = eₖ`. -/
theorem planeTransfer_sphericalMonogenicT (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) (s : ℝ)
    (φ : EuclideanPoint 2 → ℝ) : planeTransfer (sphericalMonogenicT 2 p P s φ) = planeT p P s φ := by
  simp only [sphericalMonogenicT, cliffordSphericalT, planeT, map_sum, map_smul, planeTransfer_gen]

/-- `−ψ(U_{λ,p}) = U_{λ,p}` of `ℝ_{2,0}`: `ψ(eᵢeₖ) = −eᵢeₖ`. -/
theorem neg_planeTransfer_sphericalMonogenicU (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) (s : ℝ)
    (φ : EuclideanPoint 2 → ℝ) :
    -planeTransfer (sphericalMonogenicU 2 p P s φ) = planeU p P s φ := by
  simp only [sphericalMonogenicU, cliffordSphericalU, planeU, map_sum, ← Finset.sum_neg_distrib,
    map_smul, ← smul_neg, neg_planeTransfer_gen_mul_gen]

/-- `−ψ(V_{λ,p}) = V_{λ,p}` of `ℝ_{2,0}`. -/
theorem neg_planeTransfer_sphericalMonogenicV (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) (s : ℝ)
    (φ : EuclideanPoint 2 → ℝ) :
    -planeTransfer (sphericalMonogenicV 2 p P s φ) = planeV p P s φ := by
  simp only [sphericalMonogenicV, cliffordSphericalV, planeV, map_sum, ← Finset.sum_neg_distrib,
    map_smul, ← smul_neg, neg_planeTransfer_gen_mul_gen]

/-- `−ψ(W_{λ,p}) = W_{λ,p}` of `ℝ_{2,0}`: `ψ(eᵢeₖeⱼ) = −eᵢeₖeⱼ`. -/
theorem neg_planeTransfer_sphericalMonogenicW (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) (s : ℝ)
    (φ : EuclideanPoint 2 → ℝ) :
    -planeTransfer (sphericalMonogenicW 2 p P s φ) = planeW p P s φ := by
  simp only [sphericalMonogenicW, cliffordSphericalW, planeW, map_sum, ← Finset.sum_neg_distrib,
    map_smul, ← smul_neg, planeTransfer_gen_mul_gen_mul_gen, neg_neg]

/-- `ψ(P_p) = P_p` of `ℝ_{2,0}`. -/
theorem planeTransfer_vector (v : Fin 2 → ℝ) :
    planeTransfer (∑ k, v k • 𝐠 k) = ∑ k, v k • planeGen k := by
  simp only [map_sum, map_smul, planeTransfer_gen]

/-- `−ψ(xP_p) = xP_p` of `ℝ_{2,0}`. -/
theorem neg_planeTransfer_ι_mul_vector (y : EuclideanPoint 2) (v : Fin 2 → ℝ) :
    -planeTransfer (ι (euclideanQuadraticForm 2) y * ∑ k, v k • 𝐠 k) =
      planeVec y * ∑ k, v k • planeGen k := by
  rw [ι_eq_sum_gen, planeTransfer_vector_mul_vector, neg_neg, planeVec_eq_sum]
  simp only [Fin.sum_univ_two]

/-- `−ψ(P_px) = P_px` of `ℝ_{2,0}`. -/
theorem neg_planeTransfer_vector_mul_ι (y : EuclideanPoint 2) (v : Fin 2 → ℝ) :
    -planeTransfer ((∑ k, v k • 𝐠 k) * ι (euclideanQuadraticForm 2) y) =
      (∑ k, v k • planeGen k) * planeVec y := by
  rw [ι_eq_sum_gen, planeTransfer_vector_mul_vector, neg_neg, planeVec_eq_sum]
  simp only [Fin.sum_univ_two]

/-- `−ψ(xP_px) = xP_px` of `ℝ_{2,0}`. -/
theorem neg_planeTransfer_ι_mul_vector_mul_ι (y : EuclideanPoint 2) (v : Fin 2 → ℝ) :
    -planeTransfer (ι (euclideanQuadraticForm 2) y * (∑ k, v k • 𝐠 k) *
      ι (euclideanQuadraticForm 2) y) = planeVec y * (∑ k, v k • planeGen k) * planeVec y := by
  rw [ι_eq_sum_gen]
  simp only [planeVec_eq_sum, Fin.sum_univ_two, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    map_add, map_smul, planeTransfer_gen_mul_gen_mul_gen]
  module

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
include hP

/-- **`T_{−p−2,p} = Pv P_p(ω)/r²`** in `ℝ_{2,0}`, `p ≥ 1` [BDKD06c, (5.1)], read through every `ℓ`. -/
theorem tendsto_planeT_principalValue (hp : 1 ≤ p) {φ : EuclideanPoint 2 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    Filter.Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint 2 | ε < euclideanNorm y},
        euclideanNorm y ^ (-((2 : ℕ) : ℝ)) *
          (ℓ (∑ k, P k ((euclideanNorm y)⁻¹ • y) • planeGen k) * φ y))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ℓ (planeT p P (-((2 : ℕ) : ℝ) - p) φ))) := by
  have h := hP.tendsto_dual_sphericalMonogenicT_principalValue hp two_pos hφ hcs
    (ℓ ∘ₗ planeTransfer.toLinearMap)
  simpa only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    planeTransfer_sphericalMonogenicT, planeTransfer_vector] using h

/-- **`U_{−p−2,p} = Pv ωP_p(ω)/r²`** in `ℝ_{2,0}` [BDKD06c, (5.1)], read through every `ℓ`. -/
theorem tendsto_planeU_principalValue {φ : EuclideanPoint 2 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    Filter.Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint 2 | ε < euclideanNorm y},
        euclideanNorm y ^ (-((2 : ℕ) : ℝ)) *
          (ℓ (planeVec ((euclideanNorm y)⁻¹ • y) *
            ∑ k, P k ((euclideanNorm y)⁻¹ • y) • planeGen k) * φ y))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ℓ (planeU p P (-((2 : ℕ) : ℝ) - p) φ))) := by
  have h := hP.tendsto_dual_sphericalMonogenicU_principalValue two_pos (by omega) hφ hcs
    (-(ℓ ∘ₗ planeTransfer.toLinearMap))
  simpa only [LinearMap.neg_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    ← map_neg ℓ, neg_planeTransfer_sphericalMonogenicU, neg_planeTransfer_ι_mul_vector] using h

/-- **`V_{−p−2,p} = Pv P_p(ω)ω/r²`** in `ℝ_{2,0}` [BDKD06c, (5.1)], read through every `ℓ`. -/
theorem tendsto_planeV_principalValue {φ : EuclideanPoint 2 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    Filter.Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint 2 | ε < euclideanNorm y},
        euclideanNorm y ^ (-((2 : ℕ) : ℝ)) *
          (ℓ ((∑ k, P k ((euclideanNorm y)⁻¹ • y) • planeGen k) *
            planeVec ((euclideanNorm y)⁻¹ • y)) * φ y))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ℓ (planeV p P (-((2 : ℕ) : ℝ) - p) φ))) := by
  have h := hP.tendsto_dual_sphericalMonogenicV_principalValue two_pos (by omega) hφ hcs
    (-(ℓ ∘ₗ planeTransfer.toLinearMap))
  simpa only [LinearMap.neg_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    ← map_neg ℓ, neg_planeTransfer_sphericalMonogenicV, neg_planeTransfer_vector_mul_ι] using h

/-- **`W_{−p−2,p} = Pv ωP_p(ω)ω/r²`** in `ℝ_{2,0}`, `p ≥ 1` [BDKD06c, (5.1)], read through every
`ℓ`. -/
theorem tendsto_planeW_principalValue (hp : 1 ≤ p) {φ : EuclideanPoint 2 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    Filter.Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint 2 | ε < euclideanNorm y},
        euclideanNorm y ^ (-((2 : ℕ) : ℝ)) *
          (ℓ (planeVec ((euclideanNorm y)⁻¹ • y) *
            (∑ k, P k ((euclideanNorm y)⁻¹ • y) • planeGen k) *
              planeVec ((euclideanNorm y)⁻¹ • y)) * φ y))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ℓ (planeW p P (-((2 : ℕ) : ℝ) - p) φ))) := by
  have h := tendsto_dual_sphericalMonogenicW_principalValue hp two_pos hP hφ hcs
    (-(ℓ ∘ₗ planeTransfer.toLinearMap))
  simpa only [LinearMap.neg_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    ← map_neg ℓ, neg_planeTransfer_sphericalMonogenicW, neg_planeTransfer_ι_mul_vector_mul_ι] using h

/-- **The kernels of (5.1) have mean zero** in `ℝ_{2,0}` [BDKD06c, §5.1]: `∫P_p(ω) dσ = 0`,
`∫ωP_p(ω) dσ = ∫P_p(ω)ω dσ = 0` and `∫ωP_p(ω)ω dσ = 0`, `p ≥ 1`. -/
theorem sum_integral_sphere_planeKernels (hp : 1 ≤ p) :
    ∑ k, (∫ u, P k (euclideanSpaceEquiv 2 u) ∂sphereMeasure 2) • planeGen k = 0 ∧
      ∑ i, ∑ k, (∫ u, (euclideanSpaceEquiv 2 u) i * P k (euclideanSpaceEquiv 2 u)
        ∂sphereMeasure 2) • (planeGen i * planeGen k) = 0 ∧
      ∑ i, ∑ k, (∫ u, (euclideanSpaceEquiv 2 u) i * P k (euclideanSpaceEquiv 2 u)
        ∂sphereMeasure 2) • (planeGen k * planeGen i) = 0 ∧
      ∑ i, ∑ k, ∑ j, (∫ u, (euclideanSpaceEquiv 2 u) i * P k (euclideanSpaceEquiv 2 u) *
        (euclideanSpaceEquiv 2 u) j ∂sphereMeasure 2) •
          (planeGen i * planeGen k * planeGen j) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := sum_integral_sphere_sphericalMonogenicKernels hP
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [map_sum, map_smul, planeTransfer_gen, map_zero] using
      congrArg planeTransfer (h1 hp)
  · simpa only [map_sum, ← Finset.sum_neg_distrib, map_smul, ← smul_neg, neg_zero, map_zero,
      neg_planeTransfer_gen_mul_gen] using congrArg (fun a => -planeTransfer a) (h2 (by omega))
  · simpa only [map_sum, ← Finset.sum_neg_distrib, map_smul, ← smul_neg, neg_zero, map_zero,
      neg_planeTransfer_gen_mul_gen] using congrArg (fun a => -planeTransfer a) (h3 (by omega))
  · simpa only [map_sum, ← Finset.sum_neg_distrib, map_smul, ← smul_neg, neg_zero, map_zero,
      planeTransfer_gen_mul_gen_mul_gen, neg_neg] using
      congrArg (fun a => -planeTransfer a) (h4 hp)

/-- **`F[T_{−p−2,p}] = i^{−p}(2π/p)P_p(ω)`** in `ℝ_{2,0}`, `p ≥ 1` [BDKD06c, §5.1], read through
every `ℓ`, `2π/p = πΓ(p/2)/Γ((2 + p)/2)`. -/
theorem hasPrincipalValueFourier_planeT (hp : 1 ≤ p) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    HasPrincipalValueFourier 2 (fun x => ℓ (∑ k, P k x • planeGen k)) fun x =>
      (-Complex.I) ^ p * ((Real.pi ^ (((2 : ℕ) : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
        Real.Gamma ((((2 : ℕ) : ℝ) + p) / 2) : ℝ) : ℂ) * ℓ (∑ k, P k x • planeGen k) := by
  have h := hP.hasPrincipalValueFourier_T two_pos hp (ℓ ∘ₗ planeTransfer.toLinearMap)
  simpa only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    planeTransfer_vector] using h

/-- **`F[U_{−p−2,p}] = i^{−p−1}(2π/(p + 1))ωP_p(ω)`** in `ℝ_{2,0}` [BDKD06c, §5.1], read through
every `ℓ`, `2π/(p + 1) = πΓ((p + 1)/2)/Γ((p + 3)/2)`. -/
theorem hasPrincipalValueFourier_planeU (ℓ : Module.Dual ℝ PlaneAlgebra) :
    HasPrincipalValueFourier 2 (fun x => ℓ (planeVec x * ∑ k, P k x • planeGen k)) fun x =>
      (-Complex.I) ^ (p + 1) * ((Real.pi ^ (((2 : ℕ) : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2) /
        Real.Gamma ((((2 : ℕ) : ℝ) + p + 1) / 2) : ℝ) : ℂ) *
          ℓ (planeVec x * ∑ k, P k x • planeGen k) := by
  have hw : ∀ x, (-(ℓ ∘ₗ planeTransfer.toLinearMap)) (ι (euclideanQuadraticForm 2) x *
      ∑ k, P k x • 𝐠 k) = ℓ (planeVec x * ∑ k, P k x • planeGen k) := fun x => by
    rw [← neg_planeTransfer_ι_mul_vector, map_neg]; rfl
  simpa only [hw] using hP.hasPrincipalValueFourier_U two_pos (-(ℓ ∘ₗ planeTransfer.toLinearMap))

/-- **`F[V_{−p−2,p}] = i^{−p−1}(2π/(p + 1))P_p(ω)ω`** in `ℝ_{2,0}` [BDKD06c, §5.1], read through
every `ℓ`. -/
theorem hasPrincipalValueFourier_planeV (ℓ : Module.Dual ℝ PlaneAlgebra) :
    HasPrincipalValueFourier 2 (fun x => ℓ ((∑ k, P k x • planeGen k) * planeVec x)) fun x =>
      (-Complex.I) ^ (p + 1) * ((Real.pi ^ (((2 : ℕ) : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2) /
        Real.Gamma ((((2 : ℕ) : ℝ) + p + 1) / 2) : ℝ) : ℂ) *
          ℓ ((∑ k, P k x • planeGen k) * planeVec x) := by
  have hw : ∀ x, (-(ℓ ∘ₗ planeTransfer.toLinearMap)) ((∑ k, P k x • 𝐠 k) *
      ι (euclideanQuadraticForm 2) x) = ℓ ((∑ k, P k x • planeGen k) * planeVec x) := fun x => by
    rw [← neg_planeTransfer_vector_mul_ι, map_neg]; rfl
  simpa only [hw] using hP.hasPrincipalValueFourier_V two_pos (-(ℓ ∘ₗ planeTransfer.toLinearMap))

/-- **`F[W_{−p−2,p}] = i^{−p−2}(2π/(p + 2))ωP_p(ω)ω`** in `ℝ_{2,0}`, `p ≥ 1` [BDKD06c, §5.1], read
through every `ℓ`, in [BDKD05bb]'s form `i^{−p}πΓ(p/2)/((2 + p)Γ((2 + p)/2))(−p)ωP_p(ω)ω`. -/
theorem hasPrincipalValueFourier_planeW (hp : 1 ≤ p) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    HasPrincipalValueFourier 2
      (fun x => ℓ (planeVec x * (∑ k, P k x • planeGen k) * planeVec x)) fun x =>
        (-Complex.I) ^ p * ((Real.pi ^ (((2 : ℕ) : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
          ((((2 : ℕ) : ℝ) + p) * Real.Gamma ((((2 : ℕ) : ℝ) + p) / 2)) : ℝ) : ℂ) *
          ((-(p : ℝ)) * ℓ (planeVec x * (∑ k, P k x • planeGen k) * planeVec x) : ℝ) := by
  have hw : ∀ x, (-(ℓ ∘ₗ planeTransfer.toLinearMap)) (ι (euclideanQuadraticForm 2) x *
      (∑ k, P k x • 𝐠 k) * ι (euclideanQuadraticForm 2) x) =
        ℓ (planeVec x * (∑ k, P k x • planeGen k) * planeVec x) := fun x => by
    rw [← neg_planeTransfer_ι_mul_vector_mul_ι, map_neg]; rfl
  have h := hP.hasPrincipalValueFourier_W two_pos hp (-(ℓ ∘ₗ planeTransfer.toLinearMap))
  simp only [Nat.cast_ofNat, sub_self, zero_smul, add_zero, map_smul, smul_eq_mul, hw] at h
  exact h

end IsVectorMonogenicHomogeneous

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
  {φ : EuclideanPoint 2 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
include hP

/-- **`U*_{−2p−2l−3,p} = (−1)^{l+1} l! π^{1−l}/(2^{2p+2l+1}(p + l)!(p + l + 1)!) (∂^{2p+2l+1}δ)P_p`**
in `ℝ_{2,0}` (`∂^{2k+1} = ∂Δᵏ`): `⟨(∂^{2k+1}δ)P_p, φ⟩ = ∑ᵢₖ −∂ᵢΔᵏ(Pₖφ)(0) eᵢeₖ`. -/
theorem planeUStar_testSchwartz_exceptional (ℓ : Module.Dual ℝ PlaneAlgebra) (l : ℕ) :
    planeUStar p P (-((2 : ℕ) : ℂ) - 2 * p - 2 * l - 1) ℓ (testSchwartz hφ hcs) =
      (-1) ^ (l + 1) * (l.factorial : ℂ) * ((Real.pi ^ (((2 : ℕ) : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l + 1) * ((p + l).factorial : ℝ) * Real.Gamma ((2 : ℕ) / 2 + p + l + 1)) :
          ℝ) : ℂ) * ((ℓ (∑ i, ∑ k, (-coordDeriv i (hessianTrace^[p + l] (fun x => P k x * φ x)) 0) •
            (planeGen i * planeGen k)) : ℝ) : ℂ) := by
  rw [planeUStar, planeOf, hP.sphericalUStarCoord_testSchwartz_exceptional hφ hcs
    linearIndependent_euclideanCliffordGenerator two_pos]
  have hl : ∀ a : Fin 2 → Fin 2 → ℝ,
      (-(ℓ ∘ₗ planeTransfer.toLinearMap)) (∑ i, ∑ k, a i k • (𝐠 i * 𝐠 k)) =
        ℓ (∑ i, ∑ k, a i k • (planeGen i * planeGen k)) := fun a => by
    simp only [← neg_planeTransfer_gen_mul_gen, smul_neg, Finset.sum_neg_distrib, map_neg, map_sum,
      map_smul, LinearMap.neg_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  rw [hl]
  have hs : ∀ (c : ℝ) (a : Fin 2 → Fin 2 → ℝ),
      ℓ (∑ i, ∑ k, (c * a i k) • (planeGen i * planeGen k)) =
        c * ℓ (∑ i, ∑ k, a i k • (planeGen i * planeGen k)) := fun c a => by
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hn : ∀ i k, -(-1) ^ (p + l) * coordDeriv i (hessianTrace^[p + l] (fun x => P k x * φ x)) 0 =
      (-1) ^ (p + l) * -coordDeriv i (hessianTrace^[p + l] (fun x => P k x * φ x)) 0 :=
    fun i k => by ring
  simp only [hn]
  rw [hs]
  have e : (-1 : ℂ) ^ (l + 1) = (-1) ^ (p + 1) * (-1) ^ (p + l) := by
    rw [← pow_add, show p + 1 + (p + l) = (l + 1) + 2 * p by ring, pow_add (-1 : ℂ) (l + 1) (2 * p),
      pow_mul]; norm_num
  push_cast
  rw [e]
  ring

/-- **`V*_{−2p−2l−3,p} = (−1)^{l+1} l! π^{1−l}/(2^{2p+2l+1}(p + l)!(p + l + 1)!) P_p(∂^{2p+2l+1}δ)`**
in `ℝ_{2,0}`: `⟨P_p(∂^{2k+1}δ), φ⟩ = ∑ᵢₖ −∂ᵢΔᵏ(Pₖφ)(0) eₖeᵢ`. -/
theorem planeVStar_testSchwartz_exceptional (ℓ : Module.Dual ℝ PlaneAlgebra) (l : ℕ) :
    planeVStar p P (-((2 : ℕ) : ℂ) - 2 * p - 2 * l - 1) ℓ (testSchwartz hφ hcs) =
      (-1) ^ (l + 1) * (l.factorial : ℂ) * ((Real.pi ^ (((2 : ℕ) : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l + 1) * ((p + l).factorial : ℝ) * Real.Gamma ((2 : ℕ) / 2 + p + l + 1)) :
          ℝ) : ℂ) * ((ℓ (∑ i, ∑ k, (-coordDeriv i (hessianTrace^[p + l] (fun x => P k x * φ x)) 0) •
            (planeGen k * planeGen i)) : ℝ) : ℂ) := by
  rw [planeVStar, planeOf, hP.sphericalVStarCoord_testSchwartz_exceptional hφ hcs
    linearIndependent_euclideanCliffordGenerator two_pos]
  have hl : ∀ a : Fin 2 → Fin 2 → ℝ,
      (-(ℓ ∘ₗ planeTransfer.toLinearMap)) (∑ i, ∑ k, a i k • (𝐠 k * 𝐠 i)) =
        ℓ (∑ i, ∑ k, a i k • (planeGen k * planeGen i)) := fun a => by
    simp only [← neg_planeTransfer_gen_mul_gen, smul_neg, Finset.sum_neg_distrib, map_neg, map_sum,
      map_smul, LinearMap.neg_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  rw [hl]
  have hs : ∀ (c : ℝ) (a : Fin 2 → Fin 2 → ℝ),
      ℓ (∑ i, ∑ k, (c * a i k) • (planeGen k * planeGen i)) =
        c * ℓ (∑ i, ∑ k, a i k • (planeGen k * planeGen i)) := fun c a => by
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hn : ∀ i k, -(-1) ^ (p + l) * coordDeriv i (hessianTrace^[p + l] (fun x => P k x * φ x)) 0 =
      (-1) ^ (p + l) * -coordDeriv i (hessianTrace^[p + l] (fun x => P k x * φ x)) 0 :=
    fun i k => by ring
  simp only [hn]
  rw [hs]
  have e : (-1 : ℂ) ^ (l + 1) = (-1) ^ (p + 1) * (-1) ^ (p + l) := by
    rw [← pow_add, show p + 1 + (p + l) = (l + 1) + 2 * p by ring, pow_add (-1 : ℂ) (l + 1) (2 * p),
      pow_mul]; norm_num
  push_cast
  rw [e]
  ring

/-- **`W*_{−2p−2l−2,p} = (−1)ˡ l! π^{1−l}/(2^{2p+2l+2}(p + l + 1)!²) xP_px∂^{2p+2l+2}δ`** in `ℝ_{2,0}`
(`∂² = Δ`): `⟨xP_px Δ^{k}δ, φ⟩ = Δᵏ(ℓ(xP_px)φ)(0)`, `k = p + l + 1`. -/
theorem planeWStar_testSchwartz_exceptional (ℓ : Module.Dual ℝ PlaneAlgebra) (l : ℕ) :
    planeWStar p P (-((2 : ℕ) : ℂ) - 2 * p - 2 * l) ℓ (testSchwartz hφ hcs) =
      (-1) ^ l * (l.factorial : ℂ) * ((Real.pi ^ (((2 : ℕ) : ℝ) / 2 - l) /
        (2 ^ (2 * (p + l + 1)) * ((p + l + 1).factorial : ℝ) *
          Real.Gamma ((2 : ℕ) / 2 + (p + l + 1 : ℕ))) : ℝ) : ℂ) *
        ((hessianTrace^[p + l + 1] (fun x =>
          ℓ (planeVec x * (∑ k, P k x • planeGen k) * planeVec x) * φ x) 0 : ℝ) : ℂ) := by
  rw [planeWStar, planeOf, hP.sphericalWStarCoord_testSchwartz_exceptional hφ hcs two_pos,
    weightW_neg_planeTransfer]

/-- **`U*_{−2p−1,p}∂ = −2π(p + 1)W_{−2p−2,p} + 2πW*_{−2p−2,p}`** in `ℝ_{2,0}` [BDKD06c,
Proposition 3.2 (ii)], on test functions: `cliffordDiracRight_sphericalUStar_neg` at `m = 2`, where
the term `(m − 2)T_{−m−2p,p}` vanishes. -/
theorem planeDiracRight_planeUStar_neg (ℓ : Module.Dual ℝ PlaneAlgebra) :
    planeDiracRight (planeUStar p P (-((2 : ℕ) : ℂ) - 2 * p + 1)) ℓ (testSchwartz hφ hcs) =
      -(2 * Real.pi * ((p : ℂ) + 1)) * (ℓ (planeW p P (-((2 : ℕ) : ℝ) - 2 * p) φ) : ℂ) +
        2 * Real.pi * planeWStar p P (-((2 : ℕ) : ℂ) - 2 * p) ℓ (testSchwartz hφ hcs) := by
  rw [planeUStar, planeDiracRight_planeOf,
    cliffordDiracRight_comp_neg (fun ℓ => sphericalUStarCoord 2 p P 𝐠 ℓ _),
    hP.cliffordDiracRight_sphericalUStar_neg hφ hcs two_pos, hP.sphericalWStarCoord_neg_planeTwist,
    neg_planeTwist_planeW]
  push_cast
  ring

/-- **`∂V*_{−2p−1,p} = −2π(p + 1)W_{−2p−2,p} + 2πW*_{−2p−2,p}`** in `ℝ_{2,0}`: the left-hand twin. -/
theorem planeDiracLeft_planeVStar_neg (ℓ : Module.Dual ℝ PlaneAlgebra) :
    planeDiracLeft (planeVStar p P (-((2 : ℕ) : ℂ) - 2 * p + 1)) ℓ (testSchwartz hφ hcs) =
      -(2 * Real.pi * ((p : ℂ) + 1)) * (ℓ (planeW p P (-((2 : ℕ) : ℝ) - 2 * p) φ) : ℂ) +
        2 * Real.pi * planeWStar p P (-((2 : ℕ) : ℂ) - 2 * p) ℓ (testSchwartz hφ hcs) := by
  rw [planeVStar, planeDiracLeft_planeOf,
    cliffordDiracLeft_comp_neg (fun ℓ => sphericalVStarCoord 2 p P 𝐠 ℓ _),
    hP.cliffordDiracLeft_sphericalVStar_neg hφ hcs two_pos, hP.sphericalWStarCoord_neg_planeTwist,
    neg_planeTwist_planeW]
  push_cast
  ring

end IsVectorMonogenicHomogeneous

/-! ### The generalized fundamental solution `E_p`: [BDKD06c, §5.2] -/

/-- `P_p(∂)δ` in `ℝ_{2,0}`: `ℓ(P_p(∂)δ) = ∑ₖ ℓ(eₖ)Pₖ(∂)δ`. -/
def planePolyDelta (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) : PlaneDist := fun ℓ =>
  ∑ k, (ℓ (planeGen k) : ℂ) •
    polyDerivOp (EuclideanSpace ℝ (Fin 2)) (P k ∘ euclideanSpaceEquiv 2) p
      (TemperedDistribution.delta 0)

/-- **`E_p = (1/(πa_{2,p}))U*_{−2p−1,p}` is a generalized fundamental solution in `ℝ_{2,0}`**,
`∂E_p = P_p(∂)δ` [BDKD06c, §5.2]: `cliffordDiracLeft_fundamentalP` read through `ψ`, where the sign
of `Cl_{0,2}`'s `−1/(πa_{2,p})` is absorbed by `ψ(xP_p) = −xP_p`. -/
theorem IsVectorMonogenicHomogeneous.planeDiracLeft_fundamentalP {p : ℕ}
    {P : Fin 2 → EuclideanPoint 2 → ℝ} (hP : IsVectorMonogenicHomogeneous p P) :
    planeDiracLeft (fun ℓ => (1 / (Real.pi * cauchyConst 2 p : ℂ)) •
      planeUStar p P (-((2 : ℕ) : ℂ) - 2 * p + 1) ℓ) = planePolyDelta p P := by
  funext ℓ
  have hF := congrFun (hP.cliffordDiracLeft_fundamentalP linearIndependent_euclideanCliffordGenerator
    two_pos) (planeTwist ℓ)
  simp only [planeDiracLeft_smul]
  rw [planeUStar, planeDiracLeft_planeOf,
    cliffordDiracLeft_comp_neg (fun ℓ => sphericalUStarCoord 2 p P 𝐠 ℓ _)]
  have hneg : cliffordDiracLeft (fun ℓ => sphericalUStarCoord 2 p P 𝐠 ℓ
      (-((2 : ℕ) : ℂ) - 2 * p + 1)) (-planeTwist ℓ) =
      -cliffordDiracLeft (fun ℓ => sphericalUStarCoord 2 p P 𝐠 ℓ
        (-((2 : ℕ) : ℂ) - 2 * p + 1)) (planeTwist ℓ) := by
    simp only [cliffordDiracLeft, LinearMap.neg_comp, hP.sphericalUStarCoord_neg two_pos,
      LineDeriv.lineDerivOp_neg, Finset.sum_neg_distrib]
  rw [cliffordDiracLeft_smul] at hF
  dsimp only at hF
  rw [hneg, smul_neg, ← neg_smul, hF]
  simp only [polyDerivLeft, deltaFamily, planePolyDelta, polyDerivOp_smul, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.mulLeft_apply, mul_one, planeTwist, LinearMap.neg_apply,
    AlgHom.toLinearMap_apply, LinearEquiv.coe_coe, involute_gen, map_neg, planeTransfer_gen, neg_neg]

/-! ### `∂ᵖ` of the families: [BDKD06c, Remark 5.8] -/

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
include hP

/-- `∂²U*_λ = 2π(λ − 1)U*_{λ−2}` in `ℝ_{2,0}`. -/
theorem planeDiracLeft_two_planeUStar (s : ℂ) :
    planeDiracLeft (planeDiracLeft (planeUStar p P s)) =
      fun ℓ => (2 * Real.pi * (s - 1) : ℂ) • planeUStar p P (s - 2) ℓ := by
  rw [hP.planeDiracLeft_planeUStar, planeDiracLeft_smul, hP.planeDiracLeft_planeTStar]
  funext ℓ
  rw [smul_smul, show s - 1 - 1 = s - 2 by ring]

/-- `∂^{2j}U*_λ = ∏_{i<j}(2π(λ − 1 − 2i)) U*_{λ−2j}` in `ℝ_{2,0}`. -/
theorem iterate_two_mul_planeDiracLeft_planeUStar (j : ℕ) (s : ℂ) :
    planeDiracLeft^[2 * j] (planeUStar p P s) = fun ℓ =>
      (∏ i ∈ Finset.range j, ((2 * Real.pi : ℂ) * (s - 1 - 2 * (i : ℂ)))) •
        planeUStar p P (s - 2 * (j : ℂ)) ℓ := by
  induction j generalizing s with
  | zero => funext ℓ; simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, Function.iterate_add_apply,
      show planeDiracLeft^[2] (planeUStar p P s) =
        planeDiracLeft (planeDiracLeft (planeUStar p P s)) from rfl,
      hP.planeDiracLeft_two_planeUStar s, iterate_planeDiracLeft_smul, ih]
    funext ℓ
    rw [smul_smul, Finset.prod_range_succ']
    congr 1
    · rw [mul_comm]
      congr 1
      · exact Finset.prod_congr rfl fun i _ => by push_cast; ring
      · simp
    · push_cast; ring_nf

/-- `∂^{2j+1}T*_λ = λ∏_{i<j}(2π(λ − 2 − 2i)) U*_{λ−2j−1}` in `ℝ_{2,0}`. -/
theorem iterate_odd_planeDiracLeft_planeTStar (j : ℕ) (s : ℂ) :
    planeDiracLeft^[2 * j + 1] (planeTStar p P s) = fun ℓ =>
      (s * ∏ i ∈ Finset.range j, ((2 * Real.pi : ℂ) * (s - 2 - 2 * (i : ℂ)))) •
        planeUStar p P (s - 1 - 2 * (j : ℂ)) ℓ := by
  rw [Function.iterate_succ_apply, hP.planeDiracLeft_planeTStar s, iterate_planeDiracLeft_smul,
    hP.iterate_two_mul_planeDiracLeft_planeUStar j]
  funext ℓ
  rw [smul_smul]
  congr 2
  exact Finset.prod_congr rfl fun i _ => by ring

/-- **[BDKD06c, Remark 5.8] in `ℝ_{2,0}`, odd `p`**: `(2/a_{3,p})U*_{−2p−2,p} =
(−1)^{(p−1)/2}Γ((2 + p)/2)/(πΓ(p/2)) ∂ᵖT_{−p−2,p}`, `T_{−p−2,p} = Γ(p/2)/π^{p/2}T*_{−p−2,p}`. -/
theorem planeUStar_eq_iterate_planeTStar (hp : Odd p) :
    (fun ℓ => (2 / (cauchyConst 3 p : ℂ)) • planeUStar p P (-2 * p - 2) ℓ) = fun ℓ =>
      (((-1) ^ (p / 2) * (Real.Gamma ((((2 : ℕ) : ℝ) + p) / 2) /
          (Real.pi ^ (((2 : ℕ) : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2))) : ℝ) : ℂ) •
        planeDiracLeft^[p] (fun ℓ =>
          ((Real.Gamma ((p : ℝ) / 2) / Real.pi ^ ((p : ℝ) / 2) : ℝ) : ℂ) •
            planeTStar p P (-((2 : ℕ) : ℂ) - p) ℓ) ℓ := by
  obtain ⟨j, rfl⟩ := hp
  rw [iterate_planeDiracLeft_smul, hP.iterate_odd_planeDiracLeft_planeTStar j]
  funext ℓ
  simp only [smul_smul]
  rw [show (2 * j + 1) / 2 = j by omega]
  congr 1
  · have h := neg_two_div_cauchyConst_odd 2 j
    have hneg : ∀ x : ℕ → ℝ, ∏ i ∈ Finset.range j, (-(2 * Real.pi) * x i) =
        (-1) ^ j * ∏ i ∈ Finset.range j, (2 * Real.pi * x i) := fun x => by
      rw [show (-1 : ℝ) ^ j = ∏ _i ∈ Finset.range j, (-1 : ℝ) by simp, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by ring
    rw [hneg] at h
    have h' := congrArg (fun x : ℝ => (x : ℂ)) h
    push_cast at h' ⊢
    linear_combination -h'
  · congr 1; push_cast; ring

/-- **[BDKD06c, Remark 5.8] in `ℝ_{2,0}`, even `p`**: `(2/a_{3,p})U*_{−2p−2,p} =
(−1)^{p/2}Γ((3 + p)/2)/(πΓ((p + 1)/2)) ∂ᵖU_{−p−2,p}`,
`U_{−p−2,p} = Γ((p + 1)/2)/π^{(p+1)/2}U*_{−p−2,p}`. -/
theorem planeUStar_eq_iterate_planeUStar (hp : Even p) :
    (fun ℓ => (2 / (cauchyConst 3 p : ℂ)) • planeUStar p P (-2 * p - 2) ℓ) = fun ℓ =>
      (((-1) ^ (p / 2) * (Real.Gamma ((((2 : ℕ) : ℝ) + p + 1) / 2) /
          (Real.pi ^ (((2 : ℕ) : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2))) : ℝ) : ℂ) •
        planeDiracLeft^[p] (fun ℓ =>
          ((Real.Gamma (((p : ℝ) + 1) / 2) / Real.pi ^ (((p : ℝ) + 1) / 2) : ℝ) : ℂ) •
            planeUStar p P (-((2 : ℕ) : ℂ) - p) ℓ) ℓ := by
  obtain ⟨j, hj⟩ := hp
  rw [← two_mul] at hj
  subst hj
  rw [iterate_planeDiracLeft_smul, hP.iterate_two_mul_planeDiracLeft_planeUStar j]
  funext ℓ
  simp only [smul_smul]
  rw [show 2 * j / 2 = j by omega]
  congr 1
  · have h := neg_two_div_cauchyConst_even 2 j
    have hneg : ∀ x : ℕ → ℝ, ∏ i ∈ Finset.range j, (-(2 * Real.pi) * x i) =
        (-1) ^ j * ∏ i ∈ Finset.range j, (2 * Real.pi * x i) := fun x => by
      rw [show (-1 : ℝ) ^ j = ∏ _i ∈ Finset.range j, (-1 : ℝ) by simp, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by ring
    rw [hneg] at h
    have h' := congrArg (fun x : ℝ => (x : ℂ)) h
    push_cast at h' ⊢
    linear_combination -h'
  · congr 1; push_cast; ring

end IsVectorMonogenicHomogeneous

/-! ### §5.1: `L₂` boundedness and Example 5.7 -/

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
include hP

/-- **`T_{−p−2,p} ∗` is bounded on `L₂`** [BDKD06c, §5.1]: the symbol of `T*_{−p−2,p}` (a positive
multiple of `T_{−p−2,p}`), read in `ℝ_{2,0}` through `ℓ`, is a bounded measurable function, so its
Fourier multiplier is bounded on `L²(ℝ²)`. -/
theorem planeTStar_symbol_bounded (ℓ : Module.Dual ℝ PlaneAlgebra) :
    ∃ (σ : EuclideanSpace ℝ (Fin 2) → ℂ) (C : ℝ),
      IsFunctionDist (𝓕 (planeTStar p P (-2 - p) ℓ)) σ ∧ Measurable σ ∧ (∀ ξ, ‖σ ξ‖ ≤ C) ∧
        ∀ f : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure
          (EuclideanSpace ℝ (Fin 2))), ‖fourierMultiplierL2 σ f‖ ≤ C * ‖f‖ := by
  set L := ℓ ∘ₗ planeTransfer.toLinearMap
  set c : ℂ := (-Complex.I) ^ p * radialNormalizer (EuclideanSpace ℝ (Fin 2)) p
  have hF := (hP.isFunctionDist_fourier_tStar_adjoint two_pos).1 L
  obtain ⟨K, hK0, hK⟩ := (hP.isSolidHarmonic_weightT L).exists_abs_le
  have hpoly : ∀ ξ, L (polyAt 2 P 𝐠 ξ) = (weightT P 𝐠 L ∘ euclideanSpaceEquiv 2) ξ := fun ξ => by
    simp [polyAt, weightT]
  set σ : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun ξ => c * ((‖ξ‖ : ℂ) ^ (-(p : ℂ)) * (L (polyAt 2 P 𝐠 ξ) : ℂ))
  have hbd : ∀ ξ, ‖σ ξ‖ ≤ ‖c‖ * K := fun ξ => by
    simp only [σ, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [hpoly, Complex.norm_real, Real.norm_eq_abs]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rcases Nat.eq_zero_or_pos p with rfl | hp
      · simpa using hK 0
      · have hp0 : -(p : ℂ) ≠ 0 := neg_ne_zero.2 (Nat.cast_ne_zero.2 hp.ne')
        rw [norm_zero, Complex.ofReal_zero, Complex.zero_cpow hp0, norm_zero, zero_mul]
        exact hK0
    · have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
      rw [show ((‖ξ‖ : ℂ) ^ (-(p : ℂ))) = ((‖ξ‖ ^ (-(p : ℝ)) : ℝ) : ℂ) by
        rw [Complex.ofReal_cpow hn.le]; push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hn.le _)]
      calc ‖ξ‖ ^ (-(p : ℝ)) * |(weightT P 𝐠 L ∘ euclideanSpaceEquiv 2) ξ|
          ≤ ‖ξ‖ ^ (-(p : ℝ)) * (K * ‖ξ‖ ^ p) :=
            mul_le_mul_of_nonneg_left (hK ξ) (Real.rpow_nonneg hn.le _)
        _ = K := by
          rw [Real.rpow_neg hn.le, Real.rpow_natCast]
          field_simp
  have hmeas : Measurable σ := by
    have h1 : Measurable fun ξ : EuclideanSpace ℝ (Fin 2) => (‖ξ‖ : ℂ) ^ (-(p : ℂ)) :=
      (Complex.measurable_ofReal.comp measurable_norm).pow_const _
    have h2 : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) => (L (polyAt 2 P 𝐠 ξ) : ℂ) := by
      simp only [hpoly]
      exact Complex.continuous_ofReal.comp
        ((hP.isSolidHarmonic_weightT L).contDiff.continuous)
    exact measurable_const.mul (h1.mul h2.measurable)
  refine ⟨σ, ‖c‖ * K, ?_, hmeas, hbd, fun f => norm_fourierMultiplierL2_le hmeas hbd f⟩
  convert hF using 3
  rw [planeTStar, planeOf, Nat.cast_ofNat]

end IsVectorMonogenicHomogeneous

/-- **[BDKD06c, Example 5.7]**: for `P_n = (x + ye₁₂)ⁿe₁ = Re(zⁿ)e₁ − Im(zⁿ)e₂`, the weight of
`U*_{λ,n}` is `ℓ((x − ye₁₂)^{n+1})`: `h_n = (2/a_{3,n})ē₃U*_{−2n−2,n} = (2/a_{3,n})ē₃ Fp
(x − ye₁₂)^{n+1}/r^{2n+3}`. -/
theorem planeUStar_example (n : ℕ) (s : ℂ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    planeUStar n ![fun y => ((⟨y 0, y 1⟩ : ℂ) ^ n).re, fun y => -((⟨y 0, y 1⟩ : ℂ) ^ n).im] s ℓ =
      solidHarmonicTStar (EuclideanSpace ℝ (Fin 2))
        ((fun y => ℓ (planeSpinor ((starRingEnd ℂ) ((⟨y 0, y 1⟩ : ℂ) ^ (n + 1))))) ∘
          euclideanSpaceEquiv 2) (n + 1) (s - 1) := by
  rw [planeUStar_eq]
  congr 2
  funext y
  have h : (∑ k, (![fun y => ((⟨y 0, y 1⟩ : ℂ) ^ n).re,
      fun y => -((⟨y 0, y 1⟩ : ℂ) ^ n).im] : Fin 2 → EuclideanPoint 2 → ℝ) k y • planeGen k) =
        planeSpinor ((⟨y 0, y 1⟩ : ℂ) ^ n) * planeGen 0 := by
    rw [planeSpinor_mul_gen_zero, planeVec_eq_sum]
    simp
  simp only [h, planeVec_mul_spinor_mul_gen, pow_succ']


/-! ### `Q_p` in `ℝ_{2,0}`: [BDKD06c, §2.1] -/

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
include hP

/-- **`Q_p = xP_p/|x|^{2p+2}` is left monogenic off the origin in `ℝ_{2,0}`** [BDKD06c, §2.1]:
it is `−ψ` of `xP_p/|x|^{2+2p}` of `Cl_{0,2}`, an even function (`ĝ = g`), monogenic there as the
inversion of `P_p` (`smoothDirac_outer_left`). -/
theorem planeDirac_outer {x : EuclideanPoint 2} (hx : x ≠ 0) :
    planeDirac (fun y => euclideanNorm y ^ (-(2 * (p : ℝ) + 2)) •
      (planeVec y * ∑ k, P k y • planeGen k)) x = 0 := by
  set g : EuclideanPoint 2 → EuclideanCliffordAlgebra 2 := fun y =>
    -(euclideanNorm y ^ (-(((2 : ℕ) : ℝ) + 2 * p)) •
      (ι (euclideanQuadraticForm 2) y * ∑ k, P k y • 𝐠 k)) with hg
  have hfun : (fun y => euclideanNorm y ^ (-(2 * (p : ℝ) + 2)) •
      (planeVec y * ∑ k, P k y • planeGen k)) = fun y => planeTransfer (g y) := by
    funext y
    rw [hg, map_neg, map_smul, ι_eq_sum_gen, planeTransfer_vector_mul_vector, smul_neg, neg_neg,
      planeVec_eq_sum, ← Fin.sum_univ_two (f := fun j => y j • planeGen j)]
    congr 2
    push_cast
    ring
  have hd := (hP.differentiableAt_outer hx (-(((2 : ℕ) : ℝ) + 2 * p))).1
  have hgd : DifferentiableAt ℝ (cliffordCoordinates g) x := by
    have : cliffordCoordinates g = fun y => -cliffordCoordinates
        (fun y => euclideanNorm y ^ (-(((2 : ℕ) : ℝ) + 2 * p)) •
          (ι (euclideanQuadraticForm 2) y * ∑ k, P k y • 𝐠 k)) y := by
      funext y; simp [cliffordCoordinates, hg]
    rw [this]; exact hd.neg
  have hinv : (fun y => involute (g y)) = g := by
    funext y
    simp only [hg, map_neg, map_smul, map_mul, involute_ι, map_sum, involute_gen, smul_neg,
      Finset.sum_neg_distrib, neg_mul_neg]
  rw [hfun, planeDirac_planeTransfer hgd, hinv, hg, smoothDirac_neg_apply hd,
    hP.smoothDirac_outer_left hx, neg_zero, map_zero]

end IsVectorMonogenicHomogeneous

/-! ### Convolution in `ℝ_{2,0}`: [BDKD06c, (5.3)] -/

/-- **`W = A ∗ B` for `ℝ_{2,0}`-valued tempered distributions**, coordinatewise in the basis
`ψ(e_A)` (`sigTransferBasis 2`): `ℓ(W) = ∑_{I,J} ℓ(ψ(e_I)ψ(e_J)) A_I ∗ B_J`. -/
abbrev IsPlaneConvolution (A B W : PlaneDist) : Prop :=
  IsBasisConvolution (sigTransferBasis 2) A B W

/-- **`AP_p(∂)`** in `ℝ_{2,0}`: `ℓ(AP_p(∂)) = ∑ₖ Pₖ(∂) ℓ(Aeₖ)`. -/
def planePolyDerivRight (P : Fin 2 → EuclideanPoint 2 → ℝ) (p : ℕ) (A : PlaneDist) : PlaneDist :=
  fun ℓ => ∑ k, polyDerivOp (EuclideanSpace ℝ (Fin 2)) (P k ∘ euclideanSpaceEquiv 2) p
    (A (ℓ ∘ₗ LinearMap.mulRight ℝ (planeGen k)))

theorem planePolyDerivRight_smul (P : Fin 2 → EuclideanPoint 2 → ℝ) (p : ℕ) (c : ℂ)
    (A : PlaneDist) :
    planePolyDerivRight P p (fun ℓ => c • A ℓ) = fun ℓ => c • planePolyDerivRight P p A ℓ := by
  funext ℓ
  simp only [planePolyDerivRight, polyDerivOp_smul, Finset.smul_sum]

/-- **`T*_{λ,p}Q_q(∂)` of `ℝ_{2,0}` read in `Cl_{0,2}`**, through `−ℓ ∘ ψ`: `ψ(eᵢeₖ) = −eᵢeₖ`. -/
theorem planePolyDerivRight_planeTStar (Q : Fin 2 → EuclideanPoint 2 → ℝ) (q p : ℕ)
    (P : Fin 2 → EuclideanPoint 2 → ℝ) (s : ℂ) (ℓ : Module.Dual ℝ PlaneAlgebra) :
    planePolyDerivRight Q q (planeTStar p P s) ℓ =
      polyDerivRight 2 Q 𝐠 q (fun L => sphericalTStarDual 2 p P 𝐠 L s)
        (-(ℓ ∘ₗ planeTransfer.toLinearMap)) := by
  simp only [planePolyDerivRight, polyDerivRight, planeTStar, planeOf, LinearMap.comp_assoc,
    planeTwist_mulRight]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  change solidHarmonicTStar _ (weightT P 𝐠 _ ∘ _) p s = solidHarmonicTStar _ (weightT P 𝐠 _ ∘ _) p s
  congr 2
  funext y
  simp only [weightT, planeTwist, LinearMap.neg_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_coe, map_sum, map_smul,
    map_mul, involute_gen, neg_mul_neg, LinearMap.neg_comp]

/-- **A genuine convolution of vector symbols of `Cl_{0,2}`, read in `ℝ_{2,0}`**: when `F[A]`,
`F[B]`, `F[W]` are `c₁|ξ|^aℓ(R₁(ξ))`, `c₂|ξ|^bℓ(R₂(ξ))`, `c₁c₂|ξ|^{a+b}ℓ(R₁(ξ)R₂(ξ))` with `R₁`, `R₂`
vectors, `ψ(A) ∗ ψ(B) = ψ(−W)`: `ψ(R₁)ψ(R₂) = −ψ(R₁R₂)`. -/
theorem isPlaneConvolution_planeOf_of_fourier
    {A B W : Module.Dual ℝ (EuclideanCliffordAlgebra 2) → 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)}
    {c₁ c₂ a b : ℂ} {d₁ d₂ : ℕ} {R₁ R₂ : EuclideanSpace ℝ (Fin 2) → EuclideanCliffordAlgebra 2}
    (hR₁ : ∀ ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra 2), Continuous fun ξ => ℓ (R₁ ξ))
    (hR₂ : ∀ ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra 2), Continuous fun ξ => ℓ (R₂ ξ))
    (hh₁ : ∀ (t : ℝ) ξ, R₁ (t • ξ) = t ^ d₁ • R₁ ξ) (hh₂ : ∀ (t : ℝ) ξ, R₂ (t • ξ) = t ^ d₂ • R₂ ξ)
    (hv₁ : ∀ ξ, ∃ v : Fin 2 → ℝ, R₁ ξ = ∑ j, v j • 𝐠 j)
    (hv₂ : ∀ ξ, ∃ v : Fin 2 → ℝ, R₂ ξ = ∑ j, v j • 𝐠 j)
    (hA : ∀ ℓ, IsFunctionDist (𝓕 (A ℓ)) fun ξ => c₁ * ((‖ξ‖ : ℂ) ^ a * (ℓ (R₁ ξ) : ℂ)))
    (hB : ∀ ℓ, IsFunctionDist (𝓕 (B ℓ)) fun ξ => c₂ * ((‖ξ‖ : ℂ) ^ b * (ℓ (R₂ ξ) : ℂ)))
    (hW : ∀ ℓ, IsFunctionDist (𝓕 (W ℓ))
      fun ξ => c₁ * c₂ * ((‖ξ‖ : ℂ) ^ (a + b) * (ℓ (R₁ ξ * R₂ ξ) : ℂ)))
    (hexp : -((2 : ℕ) : ℝ) < (a + b).re + d₁ + d₂) :
    IsPlaneConvolution (planeOf A) (planeOf B) (planeOf fun L => W (-L)) := by
  have hpsi : ∀ (ℓ : Module.Dual ℝ PlaneAlgebra) ξ,
      (-(ℓ ∘ₗ planeTransfer.toLinearMap)) (R₁ ξ * R₂ ξ) =
        ℓ (planeTransfer (R₁ ξ) * planeTransfer (R₂ ξ)) := fun ℓ ξ => by
    obtain ⟨v, hv⟩ := hv₁ ξ
    obtain ⟨w, hw⟩ := hv₂ ξ
    simp only [LinearMap.neg_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      hv, hw, planeTransfer_vector_mul_vector, map_neg, neg_neg, map_sum, map_smul,
      planeTransfer_gen]
  refine isBasisConvolution_of_fourier (R₁ := fun ξ => planeTransfer (R₁ ξ))
    (R₂ := fun ξ => planeTransfer (R₂ ξ)) (fun ℓ => hR₁ (ℓ ∘ₗ planeTransfer.toLinearMap))
    (fun ℓ => hR₂ (ℓ ∘ₗ planeTransfer.toLinearMap)) (fun t ξ => by rw [hh₁, map_smul])
    (fun t ξ => by rw [hh₂, map_smul]) (fun ℓ => hA _) (fun ℓ => hB _) (fun ℓ => ?_) two_pos
    (by exact_mod_cast hexp)
  have h := hW (-(ℓ ∘ₗ planeTransfer.toLinearMap))
  simp only [hpsi] at h
  exact h

namespace IsVectorMonogenicHomogeneous

variable {p q : ℕ} {P Q : Fin 2 → EuclideanPoint 2 → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
  (hQ : IsVectorMonogenicHomogeneous q Q)
include hP hQ

/-- **`T*_{λ,p} ∗ T*_{μ,q} = c_{2,q}(λ, μ)T*_{λ+μ+2+2q,p}Q_q(∂)`** in `ℝ_{2,0}` for
`λ + μ ≠ −2 − 2q + 2l`, a genuine convolution for `Re λ < −p`, `Re μ < −q`,
`Re(λ + μ) < −2 − p − q` (`isCliffordConvolution_tStar_tStar` read through `ψ`). -/
theorem isPlaneConvolution_planeTStar {s t : ℂ} (hs : s.re < -(p : ℝ)) (ht : t.re < -(q : ℝ))
    (hst : (s + t).re < -((2 : ℕ) : ℝ) - p - q)
    (hpole : ∀ l : ℕ, s + t ≠ -((2 : ℕ) : ℂ) - 2 * q + 2 * l) :
    IsPlaneConvolution (planeTStar p P s) (planeTStar q Q t)
      (fun ℓ => convConstPow 2 q s t •
        planePolyDerivRight Q q (planeTStar p P (s + t + ((2 : ℕ) : ℂ) + 2 * q)) ℓ) := by
  have hb := linearIndependent_euclideanCliffordGenerator (m := 2)
  have h := isPlaneConvolution_planeOf_of_fourier (hP.continuous_dual_polyAt)
    (hQ.continuous_dual_polyAt) hP.polyAt_smul hQ.polyAt_smul
    (fun ξ => ⟨fun k => P k (euclideanSpaceEquiv 2 ξ), rfl⟩)
    (fun ξ => ⟨fun k => Q k (euclideanSpaceEquiv 2 ξ), rfl⟩)
    (fun ℓ => hP.isFunctionDist_fourier_tStar hb two_pos ℓ hs)
    (fun ℓ => hQ.isFunctionDist_fourier_tStar hb two_pos ℓ ht)
    (hP.isFunctionDist_fourier_convConstPow_polyDerivRight hb hQ hb two_pos hst hpole) (by
      simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.natCast_re,
        Complex.mul_re] at hst ⊢
      norm_num at hst ⊢
      linarith)
  have hW : (fun ℓ => convConstPow 2 q s t •
      planePolyDerivRight Q q (planeTStar p P (s + t + ((2 : ℕ) : ℂ) + 2 * q)) ℓ) =
      planeOf fun L => convConstPow 2 q s t • polyDerivRight 2 Q 𝐠 q
        (fun ℓ => sphericalTStarDual 2 p P 𝐠 ℓ (s + t + ((2 : ℕ) : ℂ) + 2 * q)) (-L) := by
    funext ℓ
    rw [planePolyDerivRight_planeTStar]
    rfl
  rw [hW]
  exact h

omit hQ in
/-- **[BDKD06c, (5.3)] in `ℝ_{2,0}`**: `T_{−p−2,p} ∗ T_{−p−2,p} = (−1)ᵖ/2ᵖ π Γ(1)/Γ(p)
[Γ(p/2)/Γ((2 + p)/2)]² T_{−2,p}P_p(∂)`, `p ≥ 1`, with `T_{−p−2,p} = Γ(p/2)/π^{p/2}T*_{−p−2,p}`,
`T_{−2,p} = Γ(p)/πᵖT*_{−2,p}`, a genuine convolution. -/
theorem isPlaneConvolution_hilbertT (hp : 1 ≤ p) :
    IsPlaneConvolution
      (fun ℓ => (Complex.Gamma ((p : ℂ) / 2) / (Real.pi : ℂ) ^ ((p : ℂ) / 2)) •
        planeTStar p P (-((2 : ℕ) : ℂ) - p) ℓ)
      (fun ℓ => (Complex.Gamma ((p : ℂ) / 2) / (Real.pi : ℂ) ^ ((p : ℂ) / 2)) •
        planeTStar p P (-((2 : ℕ) : ℂ) - p) ℓ)
      (fun ℓ => ((-1) ^ p / 2 ^ p * (Real.pi : ℂ) ^ (((2 : ℕ) : ℂ) / 2) *
          Complex.Gamma (((2 : ℕ) : ℂ) / 2) / Complex.Gamma p *
            (Complex.Gamma ((p : ℂ) / 2) / Complex.Gamma ((((2 : ℕ) : ℂ) + p) / 2)) ^ 2) •
        planePolyDerivRight P p (fun ℓ => (Complex.Gamma p / (Real.pi : ℂ) ^ p) •
          planeTStar p P (-((2 : ℕ) : ℂ)) ℓ) ℓ) := by
  have h := (hP.isPlaneConvolution_planeTStar hP (s := -((2 : ℕ) : ℂ) - p)
    (t := -((2 : ℕ) : ℂ) - p) (by simp; linarith) (by simp; linarith) (by simp; linarith)
    (fun l hl => by
      have := congrArg Complex.re hl
      simp at this
      have : (0 : ℝ) ≤ l := l.cast_nonneg
      linarith)).smul (Complex.Gamma ((p : ℂ) / 2) / (Real.pi : ℂ) ^ ((p : ℂ) / 2))
      (Complex.Gamma ((p : ℂ) / 2) / (Real.pi : ℂ) ^ ((p : ℂ) / 2))
  rw [show -((2 : ℕ) : ℂ) - p + (-((2 : ℕ) : ℂ) - p) + ((2 : ℕ) : ℂ) + 2 * p = -((2 : ℕ) : ℂ) by
    ring] at h
  convert h using 2 with ℓ
  rw [planePolyDerivRight_smul, smul_smul, smul_smul, convConstPow_hilbertT hp]

end IsVectorMonogenicHomogeneous

/-- **`(iT_{−3,1}/(2π)) ∗ (iT_{−3,1}/(2π)) = δ`** in `ℝ_{2,0}` for `P = (x₁, x₀)`: there
`ψ(P(ξ))² = |ξ|²`, so `(T_{−3,1}/(2π))^{∗2} = −δ`. -/
theorem isPlaneConvolution_gradientProductPlane_tStar :
    IsPlaneConvolution
      (fun ℓ => (Complex.I * ((1 / (2 * Real.pi) : ℝ) : ℂ)) •
        planeTStar 1 gradientProductPlane (-((2 : ℕ) : ℂ) - ((1 : ℕ) : ℂ)) ℓ)
      (fun ℓ => (Complex.I * ((1 / (2 * Real.pi) : ℝ) : ℂ)) •
        planeTStar 1 gradientProductPlane (-((2 : ℕ) : ℂ) - ((1 : ℕ) : ℂ)) ℓ)
      (fun ℓ => (ℓ 1 : ℂ) • TemperedDistribution.delta 0) := by
  have hP := isVectorMonogenicHomogeneous_gradientProductPlane
  have h := (isPlaneConvolution_planeOf_of_fourier (hP.continuous_dual_polyAt)
    (hP.continuous_dual_polyAt) (fun t ξ => hP.polyAt_smul t ξ) (fun t ξ => hP.polyAt_smul t ξ)
    (fun ξ => ⟨fun k => gradientProductPlane k (euclideanSpaceEquiv 2 ξ), rfl⟩)
    (fun ξ => ⟨fun k => gradientProductPlane k (euclideanSpaceEquiv 2 ξ), rfl⟩)
    isFunctionDist_fourier_gradientProductPlane_tStar
    isFunctionDist_fourier_gradientProductPlane_tStar
    isFunctionDist_fourier_deltaFamily_gradientProductPlane (by norm_num)).smul Complex.I
    Complex.I
  convert h using 2 with ℓ ℓ
  · simp only [planeOf, smul_smul]; rfl
  · simp only [planeOf, smul_smul]; rfl
  · simp only [planeOf, deltaFamily, LinearMap.neg_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, sigTransfer_one, Complex.ofReal_neg, Complex.I_mul_I, smul_smul]
    simp only [neg_mul, neg_neg, one_mul]

/-- **The printed "`T_{−p−2,p} ∗ f` does not satisfy an analogue of `P(4)`" fails in `ℝ_{2,0}`**:
at `p = 1`, `P = (x₁, x₀)`, `(iT_{−3,1}/(2π))^{∗2} = δ`. -/
theorem not_forall_not_isPlaneConvolution_planeTStar_printed :
    ¬ ∀ (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ), IsVectorMonogenicHomogeneous p P →
      1 ≤ p → ¬ ∃ c : ℂ, c ≠ 0 ∧
        IsPlaneConvolution (fun ℓ => c • planeTStar p P (-((2 : ℕ) : ℂ) - p) ℓ)
          (fun ℓ => c • planeTStar p P (-((2 : ℕ) : ℂ) - p) ℓ)
          (fun ℓ => (ℓ 1 : ℂ) • TemperedDistribution.delta 0) := fun h =>
  h 1 gradientProductPlane isVectorMonogenicHomogeneous_gradientProductPlane le_rfl
    ⟨Complex.I * ((1 / (2 * Real.pi) : ℝ) : ℂ), mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.2 (one_div_pos.2 (mul_pos two_pos Real.pi_pos)).ne'),
      isPlaneConvolution_gradientProductPlane_tStar⟩

/-! ### A test function with `∂₁Δφ(0) ≠ 0` -/

/-- `∂₁(y₁ψ)(0) = ψ(0)`. -/
theorem coordDeriv_coord_mul_self_zero {ψ : EuclideanPoint 2 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (k : Fin 2) :
    coordDeriv k (fun y => y k * ψ y) 0 = ψ 0 := by
  rw [coordDeriv_coord_mul hψ k k]; simp

/-- **`∂₁Δ(y₁³ψ)(0) = 6ψ(0)`**. -/
theorem coordDeriv_hessianTrace_cube_zero {ψ : EuclideanPoint 2 → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    coordDeriv 0 (hessianTrace fun y => y 0 * (y 0 * (y 0 * ψ y))) 0 = 6 * ψ 0 := by
  have h1 := contDiff_coord_mul hψ 0
  have h2 := contDiff_coord_mul h1 0
  rw [hessianTrace_coord_mul h2 0,
    coordDeriv_add_const_mul (contDiff_coord_mul (contDiff_hessianTrace h2) 0)
      (contDiff_coordDeriv h2 0) 2 0]
  have hA : coordDeriv 0 (fun y => y 0 * hessianTrace (fun y => y 0 * (y 0 * ψ y)) y) 0 =
      hessianTrace (fun y => y 0 * (y 0 * ψ y)) 0 :=
    coordDeriv_coord_mul_self_zero (contDiff_hessianTrace h2) 0
  have hB : hessianTrace (fun y => y 0 * (y 0 * ψ y)) 0 = 2 * ψ 0 := by
    have := hessianTrace_iterate_coord_mul_zero h1 0 0
    simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq, Nat.cast_one,
      mul_one] at this
    rw [this, coordDeriv_coord_mul_self_zero hψ]
  have hC : coordDeriv 0 (coordDeriv 0 fun y => y 0 * (y 0 * ψ y)) 0 = 2 * ψ 0 := by
    rw [coordDeriv_coord_mul h1 0 0]
    simp only [↓reduceIte, one_mul]
    have e : (fun y : EuclideanPoint 2 => y 0 * ψ y + y 0 * coordDeriv 0 (fun y => y 0 * ψ y) y) =
        fun y => y 0 * ψ y + 1 * (y 0 * coordDeriv 0 (fun y => y 0 * ψ y) y) := by
      funext y; ring
    rw [e, coordDeriv_add_const_mul h1 (contDiff_coord_mul (contDiff_coordDeriv h1 0) 0) 1 0]
    simp only [coordDeriv_coord_mul_self_zero hψ,
      coordDeriv_coord_mul_self_zero (contDiff_coordDeriv h1 0)]
    ring
  beta_reduce
  rw [hA, hB, hC]
  ring

/-- **A compactly supported test function on `ℝ²` with `∂₁Δφ(0) = 6`**: `φ = y₁³b`, `b` a bump equal
to `1` near `0`. -/
theorem exists_test_coordDeriv_hessianTrace_ne :
    ∃ φ : EuclideanPoint 2 → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      coordDeriv 0 (hessianTrace φ) 0 = 6 := by
  let b : ContDiffBump (0 : EuclideanPoint 2) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  refine ⟨fun y => y 0 * (y 0 * (y 0 * b y)), contDiff_coord_mul (contDiff_coord_mul
    (contDiff_coord_mul b.contDiff 0) 0) 0, ?_, ?_⟩
  · exact ((b.hasCompactSupport.mul_left).mul_left).mul_left
  · rw [coordDeriv_hessianTrace_cube_zero b.contDiff, hb0]; norm_num

/-- The scalar coordinate of `ℝ_{2,0}`. -/
theorem planeScalarCoord_spec :
    (((euclideanCliffordBasis 2).coord ∅ ∘ₗ planeTransfer.symm.toLinearMap) (1 : PlaneAlgebra) = 1) ∧
      ((euclideanCliffordBasis 2).coord ∅ ∘ₗ planeTransfer.symm.toLinearMap)
        (planeGen 1 * planeGen 0) = 0 := by
  refine ⟨?_, ?_⟩
  · simp [show planeTransfer.symm 1 = 1 by rw [LinearEquiv.symm_apply_eq, sigTransfer_one],
      euclideanCliffordBasis_repr_one_eq_single]
  · have : planeTransfer.symm (planeGen 1 * planeGen 0) = 𝐠 0 * 𝐠 1 := by
      rw [LinearEquiv.symm_apply_eq, planeTransfer_gen_zero_mul_one, planeGen_one_mul_zero]
    simp [this, euclideanCliffordBasis_repr_generator_mul_empty]

/-- **The printed sign `(−1)^{p+1}` of `U*_{−2p−2l−3,p}` fails** in `ℝ_{2,0}`: at `p = 0`, `P = e₁`,
`l = 1`, the scalar coordinate of `(∂³δ)e₁` on `φ = y₁³b` is `−6 ≠ 0`, and the true sign is
`(−1)^{l+1} = 1` (`planeUStar_testSchwartz_exceptional`). -/
theorem not_planeUStar_testSchwartz_exceptional_printed :
    ¬ ∀ (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ), IsVectorMonogenicHomogeneous p P →
      ∀ (φ : EuclideanPoint 2 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
        (ℓ : Module.Dual ℝ PlaneAlgebra) (l : ℕ),
        planeUStar p P (-((2 : ℕ) : ℂ) - 2 * p - 2 * l - 1) ℓ (testSchwartz hφ hcs) =
          (-1) ^ (p + 1) * (l.factorial : ℂ) * ((Real.pi ^ (((2 : ℕ) : ℝ) / 2 - l) /
            (2 ^ (2 * p + 2 * l + 1) * ((p + l).factorial : ℝ) *
              Real.Gamma ((2 : ℕ) / 2 + p + l + 1)) : ℝ) : ℂ) *
            ((ℓ (∑ i, ∑ k, (-coordDeriv i (hessianTrace^[p + l] (fun x => P k x * φ x)) 0) •
              (planeGen i * planeGen k)) : ℝ) : ℂ) := by
  intro h
  obtain ⟨φ, hφ, hcs, h6⟩ := exists_test_coordDeriv_hessianTrace_ne
  have hP := isVectorMonogenicHomogeneous_const 2 0
  set ℓ₀ := (euclideanCliffordBasis 2).coord ∅ ∘ₗ planeTransfer.symm.toLinearMap
  have ht := hP.planeUStar_testSchwartz_exceptional hφ hcs ℓ₀ 1
  have hp := h 0 _ hP φ hφ hcs ℓ₀ 1
  rw [ht] at hp
  have hX : ℓ₀ (∑ i, ∑ k, (-coordDeriv i (hessianTrace^[0 + 1]
      (fun x => (fun k (_ : EuclideanPoint 2) => if k = (0 : Fin 2) then (1 : ℝ) else 0) k x *
        φ x)) 0) • (planeGen i * planeGen k)) = -6 := by
    have h1 : (fun x : EuclideanPoint 2 => (if (1 : Fin 2) = 0 then (1 : ℝ) else 0) * φ x) =
        fun _ => 0 := by funext x; simp
    have h0 : (fun x : EuclideanPoint 2 => (if True then (1 : ℝ) else 0) * φ x) = φ := by
      funext x; simp
    have hz : ∀ i : Fin 2, coordDeriv i (hessianTrace fun _ : EuclideanPoint 2 => (0 : ℝ)) 0 = 0 :=
      fun i => by rw [hessianTrace_zero_fun]; simp [coordDeriv]
    simp only [Fin.sum_univ_two, zero_add, Function.iterate_one]
    rw [h0, h1, hz, hz, h6]
    simp only [neg_zero, zero_smul, add_zero, map_add, map_smul, planeGen_mul_self, ℓ₀,
      planeScalarCoord_spec.1, planeScalarCoord_spec.2, smul_eq_mul]
    ring
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_add, add_zero] at hp hX
  rw [hX] at hp
  norm_num at hp


theorem planeScalarCoord_spec' :
    ((euclideanCliffordBasis 2).coord ∅ ∘ₗ planeTransfer.symm.toLinearMap)
      (planeGen 0 * planeGen 1) = 0 := by
  have : planeTransfer.symm (planeGen 0 * planeGen 1) = -(𝐠 0 * 𝐠 1) := by
    rw [LinearEquiv.symm_apply_eq, map_neg, planeTransfer_gen_zero_mul_one, neg_neg]
  simp [this, euclideanCliffordBasis_repr_generator_mul_empty]

/-- **The printed sign `(−1)^{p+1}` of `V*_{−2p−2l−3,p}` fails** in `ℝ_{2,0}`: at `p = 0`, `P = e₁`,
`l = 1`, the scalar coordinate of `e₁(∂³δ)` on `φ = y₁³b` is `−6 ≠ 0`, and the true sign is
`(−1)^{l+1} = 1` (`planeVStar_testSchwartz_exceptional`). -/
theorem not_planeVStar_testSchwartz_exceptional_printed :
    ¬ ∀ (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ), IsVectorMonogenicHomogeneous p P →
      ∀ (φ : EuclideanPoint 2 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
        (ℓ : Module.Dual ℝ PlaneAlgebra) (l : ℕ),
        planeVStar p P (-((2 : ℕ) : ℂ) - 2 * p - 2 * l - 1) ℓ (testSchwartz hφ hcs) =
          (-1) ^ (p + 1) * (l.factorial : ℂ) * ((Real.pi ^ (((2 : ℕ) : ℝ) / 2 - l) /
            (2 ^ (2 * p + 2 * l + 1) * ((p + l).factorial : ℝ) *
              Real.Gamma ((2 : ℕ) / 2 + p + l + 1)) : ℝ) : ℂ) *
            ((ℓ (∑ i, ∑ k, (-coordDeriv i (hessianTrace^[p + l] (fun x => P k x * φ x)) 0) •
              (planeGen k * planeGen i)) : ℝ) : ℂ) := by
  intro h
  obtain ⟨φ, hφ, hcs, h6⟩ := exists_test_coordDeriv_hessianTrace_ne
  have hP := isVectorMonogenicHomogeneous_const 2 0
  set ℓ₀ := (euclideanCliffordBasis 2).coord ∅ ∘ₗ planeTransfer.symm.toLinearMap
  have ht := hP.planeVStar_testSchwartz_exceptional hφ hcs ℓ₀ 1
  have hp := h 0 _ hP φ hφ hcs ℓ₀ 1
  rw [ht] at hp
  have hX : ℓ₀ (∑ i, ∑ k, (-coordDeriv i (hessianTrace^[0 + 1]
      (fun x => (fun k (_ : EuclideanPoint 2) => if k = (0 : Fin 2) then (1 : ℝ) else 0) k x *
        φ x)) 0) • (planeGen k * planeGen i)) = -6 := by
    have h1 : (fun x : EuclideanPoint 2 => (if (1 : Fin 2) = 0 then (1 : ℝ) else 0) * φ x) =
        fun _ => 0 := by funext x; simp
    have h0 : (fun x : EuclideanPoint 2 => (if True then (1 : ℝ) else 0) * φ x) = φ := by
      funext x; simp
    have hz : ∀ i : Fin 2, coordDeriv i (hessianTrace fun _ : EuclideanPoint 2 => (0 : ℝ)) 0 = 0 :=
      fun i => by rw [hessianTrace_zero_fun]; simp [coordDeriv]
    simp only [Fin.sum_univ_two, zero_add, Function.iterate_one]
    rw [h0, h1, hz, hz, h6]
    simp only [neg_zero, zero_smul, add_zero, map_add, map_smul, planeGen_mul_self, ℓ₀,
      planeScalarCoord_spec.1, planeScalarCoord_spec', smul_eq_mul]
    ring
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_add, add_zero] at hp hX
  rw [hX] at hp
  norm_num at hp


/-! ### A test function with `Δ³((y₁² − y₂²)φ)(0) ≠ 0` -/

/-- **`Δ³((y₁² − y₂²)φ)(0) = 576`** for `φ = y₁²|y|²b`, `b` a bump equal to `1` near `0`: with
`y₁² − y₂² = 2y₁² − |y|²`, `Δ³(|y|²χ)(0) = 36Δ²χ(0)` twice. -/
theorem exists_test_hessianTrace_sq_sub_sq_ne :
    ∃ φ : EuclideanPoint 2 → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      hessianTrace^[3] (fun y => (y 0 ^ 2 - y 1 ^ 2) * φ y) 0 = 576 := by
  let b : ContDiffBump (0 : EuclideanPoint 2) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  have hb : ContDiff ℝ ∞ fun y => b y := b.contDiff
  have h1 := contDiff_coord_mul hb 0
  have h2 := contDiff_coord_mul h1 0
  have h3 := contDiff_coord_mul h2 0
  have h4 := contDiff_coord_mul h3 0
  have hN := contDiff_normSqPow (m := 2) 1
  refine ⟨fun y => y 0 * (y 0 * (normSqPow 2 1 y * b y)),
    contDiff_coord_mul (contDiff_coord_mul (hN.mul hb) 0) 0,
    ((b.hasCompactSupport.mul_left).mul_left).mul_left, ?_⟩
  have hfun : (fun y : EuclideanPoint 2 => (y 0 ^ 2 - y 1 ^ 2) *
      (y 0 * (y 0 * (normSqPow 2 1 y * b y)))) =
      fun y => normSqPow 2 1 y * (2 * (y 0 * (y 0 * (y 0 * (y 0 * b y))))) +
        (-1) * (normSqPow 2 1 y * (normSqPow 2 1 y * (y 0 * (y 0 * b y)))) := by
    funext y
    simp only [normSqPow, Fin.sum_univ_two, pow_one]
    ring
  have hA : ContDiff ℝ ∞ fun y : EuclideanPoint 2 => 2 * (y 0 * (y 0 * (y 0 * (y 0 * b y)))) :=
    contDiff_const.mul h4
  have hB : ContDiff ℝ ∞ fun y : EuclideanPoint 2 => normSqPow 2 1 y * (y 0 * (y 0 * b y)) :=
    hN.mul h2
  rw [hfun, hessianTrace_iterate_add_const_mul (hN.mul hA) (hN.mul hB)]
  beta_reduce
  have e1 : hessianTrace^[2] (fun y => y 0 * (y 0 * (y 0 * (y 0 * b y)))) 0 =
      2 * (2 : ℕ) * coordDeriv 0 (hessianTrace^[1] fun y => y 0 * (y 0 * (y 0 * b y))) 0 :=
    hessianTrace_iterate_coord_mul_zero h3 0 1
  have e0 : hessianTrace^[1] (fun y => y 0 * (y 0 * b y)) 0 =
      2 * (1 : ℕ) * coordDeriv 0 (hessianTrace^[0] fun y => y 0 * b y) 0 :=
    hessianTrace_iterate_coord_mul_zero h1 0 0
  rw [iterate_hessianTrace_normSq_mul_zero hA 2, iterate_hessianTrace_normSq_mul_zero hB 2,
    hessianTrace_iterate_const_mul h4, iterate_hessianTrace_normSq_mul_zero h2 1]
  beta_reduce
  rw [e1, e0]
  simp only [Function.iterate_one, Function.iterate_zero, id_eq]
  rw [coordDeriv_hessianTrace_cube_zero hb, coordDeriv_coord_mul_self_zero hb, hb0]
  norm_num

/-- `e₁xe₁ = x̃`, the reflection of `x` in the `e₁`-axis. -/
theorem planeGen_zero_mul_planeVec_mul_planeGen_zero (x : Fin 2 → ℝ) :
    planeGen 0 * planeVec x * planeGen 0 = planeVec ![x 0, -x 1] := by
  simp only [planeVec_eq_sum, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc,
    planeGen_mul_self, one_mul, planeGen_one_mul_zero, mul_neg, planeGen_mul_self_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  module

/-- **`⟨xe₁xe₁⟩₀ = x₁² − x₂²`**: the scalar part of `xe₁x` times `e₁`. -/
theorem planeScalarCoord_mulRight_vec_gen_vec (x : Fin 2 → ℝ) :
    ((euclideanCliffordBasis 2).coord ∅ ∘ₗ planeTransfer.symm.toLinearMap ∘ₗ
      LinearMap.mulRight ℝ (planeGen 0)) (planeVec x * planeGen 0 * planeVec x) =
        x 0 ^ 2 - x 1 ^ 2 := by
  have h : planeVec x * planeGen 0 * planeVec x * planeGen 0 =
      planeVec x * planeVec ![x 0, -x 1] := by
    rw [← planeGen_zero_mul_planeVec_mul_planeGen_zero]; simp only [mul_assoc]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply, LinearEquiv.coe_coe]
  rw [h, planeVec_mul_planeVec]
  simp only [map_add, map_smul, planeBivector, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul]
  have e := planeScalarCoord_spec.1
  have e' := planeScalarCoord_spec'
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at e e'
  rw [e, e']
  ring

/-- **The printed sign `(−1)^{p+1}` of `W*_{−2p−2l−2,p}` fails** in `ℝ_{2,0}`: at `p = 0`, `P = e₁`,
`l = 2` (`p + l` even), `ℓ(a) = ⟨ae₁⟩₀` gives the weight `ℓ(xe₁x) = y₁² − y₂²`, and on
`φ = y₁²|y|²b` the value `Δ³((y₁² − y₂²)φ)(0) = 576 ≠ 0`, while the true sign is `(−1)ˡ = 1`
(`planeWStar_testSchwartz_exceptional`). -/
theorem not_planeWStar_testSchwartz_exceptional_printed :
    ¬ ∀ (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ), IsVectorMonogenicHomogeneous p P →
      ∀ (φ : EuclideanPoint 2 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
        (ℓ : Module.Dual ℝ PlaneAlgebra) (l : ℕ),
        planeWStar p P (-((2 : ℕ) : ℂ) - 2 * p - 2 * l) ℓ (testSchwartz hφ hcs) =
          (-1) ^ (p + 1) * (l.factorial : ℂ) * ((Real.pi ^ (((2 : ℕ) : ℝ) / 2 - l) /
            (2 ^ (2 * (p + l + 1)) * ((p + l + 1).factorial : ℝ) *
              Real.Gamma ((2 : ℕ) / 2 + (p + l + 1 : ℕ))) : ℝ) : ℂ) *
            ((hessianTrace^[p + l + 1] (fun x =>
              ℓ (planeVec x * (∑ k, P k x • planeGen k) * planeVec x) * φ x) 0 : ℝ) : ℂ) := by
  intro h
  obtain ⟨φ, hφ, hcs, h576⟩ := exists_test_hessianTrace_sq_sub_sq_ne
  have hP := isVectorMonogenicHomogeneous_const 2 0
  set ℓ := (euclideanCliffordBasis 2).coord ∅ ∘ₗ planeTransfer.symm.toLinearMap ∘ₗ
    LinearMap.mulRight ℝ (planeGen 0)
  have ht := hP.planeWStar_testSchwartz_exceptional hφ hcs ℓ 2
  have hp := h 0 _ hP φ hφ hcs ℓ 2
  rw [ht] at hp
  have hw : (fun x : EuclideanPoint 2 => ℓ (planeVec x * (∑ k, (fun k (_ : EuclideanPoint 2) =>
      if k = (0 : Fin 2) then (1 : ℝ) else 0) k x • planeGen k) * planeVec x) * φ x) =
      fun y => (y 0 ^ 2 - y 1 ^ 2) * φ y := by
    funext x
    simp only [Fin.sum_univ_two, ↓reduceIte, one_smul, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      zero_smul, add_zero]
    rw [planeScalarCoord_mulRight_vec_gen_vec]
  simp only [zero_add] at hp
  rw [hw, h576] at hp
  norm_num [Nat.factorial] at hp
  have hπ : ((Real.pi ^ (-1 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  exact hπ (by linear_combination hp)

end CliffordAnalysis

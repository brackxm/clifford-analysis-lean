/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.MetricDirac
public import ClassicalAnalysis.PotentialTheory.MetricPoisson
public import ClassicalAnalysis.Calculus.ParametricSmoothWeighted
public import CliffordAnalysis.Hardy.CauchyTransformJump

/-!
# The anisotropic Plemelj–Sokhotski formulae

[BDKD07b, §3]: on `ℝ^{m+1} = ℝ × ℝᵐ` with the metric `G̃` and `x = (x⁰, x̲)`,

* `metricPoissonKernel` `P_g(x) = (2/a_{m+1}) x⁰/|x|_g^{m+1}`, `metricConjPoissonKernel`
  `Q_g(x) = (2/a_{m+1}) x̲̄/|x|_g^{m+1}`, and `metricCauchyKernel_eq_split` — **the split**
  `C_g = ½(ē₀e⁰ P_g + ē⁰ Q_g)`; `metricLaplacian_metricPoissonKernel`,
  `metricLaplacian_metricConjPoissonKernel` — **`P_g`, `Q_g` are `g`-harmonic** off the origin,
  read off `C_g` by the linear maps `P_g = C_g + C̄_g`, `Q_g = (g⁰⁰)⁻¹ e⁰(2C_g − ē₀e⁰P_g)`;
* `metricConv` — the convolution `(K ∗ f)(x⁰, x̲) = ∫ K(x⁰, x̲ − y̲) f(y̲) dy̲` over `ℝᵐ`, and
  `smoothPartial_metricConv` — differentiation under the integral in `x⁰ ≠ 0`; hence
  `metricDirac_metricCauchyIntegral` — **the Cauchy integral `𝒞_g[f] = C_g ∗ f` is
  `g`-monogenic** in `x⁰ ≠ 0`, and the Poisson transforms `𝒫_g[f]`, `𝒬_g[f]` are `g`-harmonic;
* `tendsto_integral_metricPoissonKernel_mul` — **`P_g(x⁰, ·) → δ/√det G̃`**;
  `tendsto_integral_metricConjPoissonKernel_mul` — **`Q_g(x⁰, ·) → (H_g + w δ)/√det G̃`**,
  `w = ∑ₖ (G⁻¹u)ₖ eₖ`, with `H_g = √det G̃ (2/a_{m+1}) Pv x̲̄/|x̲|^{m+1}` (`metricHilbertPairing`);
* `tendsto_metricCauchyIntegral_pos`, `tendsto_metricCauchyIntegral_neg` — **the anisotropic
  Plemelj–Sokhotski formulae** `𝒞_g[f](x⁰, ·) → (1/√det G̃)(±½ f + ½ 𝓗_g[f])` as `x⁰ → 0±`,
  `𝓗_g[f] = ē⁰ H_g ∗ f`, by `ē₀e⁰ + ē⁰w = 1` (`metricCauchyRiemann_identity`).

The source prints `Q_g → H_g/√det G̃` and `±½ē₀e⁰f` in the boundary values: both hold when
`u = 0`, the case of [Felsberg] it cites, where `w = 0` and `ē₀e⁰ = 1`; in general the kernel
`Q_g(x⁰, ·)` is centred at `x̲ = −x⁰G⁻¹u` and carries the mass `w/√det G̃` to the origin.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Matrix ClassicalAnalysis Filter Topology MeasureTheory Set
open scoped ContDiff

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (m + 1)

/-! ## The kernels and the split -/

/-- `⟨x, eᵏ⟩_g = xᵏ`. -/
theorem metricInner_dual {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef) (x : Fin n → ℝ)
    (k : Fin n) : metricInner Gt x (Gt⁻¹ *ᵥ Pi.single k 1) = x k := by
  have hU : IsUnit Gt.det := hG.isUnit.map Matrix.detMonoidHom
  rw [metricInner, mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]
  simp [dotProduct, Pi.single_apply]

theorem metricInner_comm {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (x y : Fin n → ℝ) : metricInner Gt x y = metricInner Gt y x := by
  rw [metricInner, metricInner, dotProduct_mulVec, ← mulVec_transpose,
    hG.isHermitian.isSymm.eq, dotProduct_comm]

/-- **The spatial vector** `x̲ = ∑_{k=1}^m xᵏeₖ` of `x = (x⁰, x̲)`. -/
def metricSpatialVector (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (x : EuclideanPoint (m + 1)) :
    EuclideanCliffordAlgebra (m + 1) :=
  metricVector Gt (Fin.cons 0 (Fin.tail x))

/-- `x = x⁰e₀ + x̲`. -/
theorem metricVector_eq_add_spatial (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (x : EuclideanPoint (m + 1)) :
    metricVector Gt x = x 0 • metricBasis Gt 0 + metricSpatialVector Gt x := by
  rw [metricBasis, ← metricVector_smul, metricSpatialVector, ← metricVector_add]
  congr 1
  ext i
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [Fin.tail]

/-- `e⁰` anticommutes with `x̲`: `e⁰x̲ + x̲e⁰ = 0`. -/
theorem metricDualBasis_zero_mul_spatial_add {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) (x : EuclideanPoint (m + 1)) :
    metricDualBasis Gt 0 * metricSpatialVector Gt x +
      metricSpatialVector Gt x * metricDualBasis Gt 0
      = 0 := by
  rw [metricDualBasis, metricSpatialVector, metricVector_mul_add hG, metricInner_comm hG,
    metricInner_dual hG]
  simp

/-- **The metric Poisson kernel** `P_g(x) = (2/a_{m+1}) x⁰/|x|_g^{m+1}`. -/
def metricPoissonKernel (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (x : EuclideanPoint (m + 1)) :
    ℝ :=
  2 / sphereArea (m + 1) * (x 0 * metricSq Gt x ^ (-((m : ℝ) + 1) / 2))

/-- **The metric conjugate Poisson kernel** `Q_g(x) = (2/a_{m+1}) x̲̄/|x|_g^{m+1}`. -/
def metricConjPoissonKernel (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (x : EuclideanPoint (m + 1)) : EuclideanCliffordAlgebra (m + 1) :=
  (2 / sphereArea (m + 1) * metricSq Gt x ^ (-((m : ℝ) + 1) / 2)) •
    cliffordConj (metricSpatialVector Gt x)

theorem cliffordConj_metricVector {n : ℕ} (Gt : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    cliffordConj (metricVector Gt x) = -metricVector Gt x :=
  cliffordConj_ι _

/-- **The split** `C_g = ½(ē₀e⁰ P_g + ē⁰ Q_g)` [BDKD07b, §3]. -/
theorem metricCauchyKernel_eq_split {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) (x : EuclideanPoint (m + 1)) :
    metricCauchyKernel Gt x = (1 / 2 : ℝ) •
      (cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0 *
          algebraMap ℝ _ (metricPoissonKernel Gt x) +
        cliffordConj (metricDualBasis Gt 0) * metricConjPoissonKernel Gt x) := by
  have hanti := metricDualBasis_zero_mul_spatial_add hG x
  have hcomm : cliffordConj (metricSpatialVector Gt x) * metricDualBasis Gt 0 =
      cliffordConj (metricDualBasis Gt 0) * cliffordConj (metricSpatialVector Gt x) := by
    rw [metricSpatialVector, cliffordConj_metricVector, metricDualBasis, cliffordConj_metricVector,
      neg_mul, neg_mul_neg, ← metricDualBasis, ← metricSpatialVector]
    exact (eq_neg_of_add_eq_zero_left hanti).symm
  have hL : metricCauchyKernel Gt x = ((sphereArea (m + 1))⁻¹ *
      metricSq Gt x ^ (-((m : ℝ) + 1) / 2)) • (x 0 • (cliffordConj (metricBasis Gt 0) *
        metricDualBasis Gt 0) + cliffordConj (metricDualBasis Gt 0) *
          cliffordConj (metricSpatialVector Gt x)) := by
    rw [metricCauchyKernel, metricFundamentalSolution, metricVector_eq_add_spatial, map_add,
      map_smul, smul_mul_assoc, smul_mul_assoc, add_mul, smul_mul_assoc, hcomm, smul_smul]
    push_cast
    ring_nf
  rw [hL, metricPoissonKernel, metricConjPoissonKernel, Algebra.algebraMap_eq_smul_one,
    mul_smul_comm, mul_one, mul_smul_comm]
  module

/-! ## `P_g` and `Q_g` are `g`-harmonic -/

/-- **`P_g = C_g + C̄_g`**. -/
theorem algebraMap_metricPoissonKernel {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) (x : EuclideanPoint (m + 1)) :
    algebraMap ℝ (EuclideanCliffordAlgebra (m + 1)) (metricPoissonKernel Gt x) =
      metricCauchyKernel Gt x + cliffordConj (metricCauchyKernel Gt x) := by
  have h := metricVector_mul_add hG x (Gt⁻¹ *ᵥ Pi.single 0 1)
  rw [metricInner_dual hG] at h
  rw [metricCauchyKernel, metricFundamentalSolution, smul_mul_assoc, smul_mul_assoc, map_smul,
    map_smul, cliffordConj_mul, cliffordConj_cliffordConj, ← smul_add, ← smul_add, metricDualBasis,
    cliffordConj_metricVector, cliffordConj_metricVector, neg_mul, neg_mul, ← neg_add, h,
    ← map_neg, metricPoissonKernel, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    smul_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- The linear map recovering `Q_g` from `C_g`:
`c ↦ (g⁰⁰)⁻¹ e⁰(2c − ē₀e⁰(c + c̄))`. -/
def metricConjPoissonOfCauchy (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    EuclideanCliffordAlgebra (m + 1) →ₗ[ℝ] EuclideanCliffordAlgebra (m + 1) :=
  (Gt⁻¹ 0 0)⁻¹ • (LinearMap.mulLeft ℝ (metricDualBasis Gt 0) ∘ₗ
    ((2 : ℝ) • LinearMap.id - LinearMap.mulLeft ℝ (cliffordConj (metricBasis Gt 0) *
      metricDualBasis Gt 0) ∘ₗ (LinearMap.id + cliffordConj)))

/-- **`Q_g = (g⁰⁰)⁻¹ e⁰(2C_g − ē₀e⁰P_g)`**. -/
theorem metricConjPoissonKernel_eq {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) (x : EuclideanPoint (m + 1)) :
    metricConjPoissonKernel Gt x = metricConjPoissonOfCauchy Gt (metricCauchyKernel Gt x) := by
  have hsplit := metricCauchyKernel_eq_split hG x
  have hP := algebraMap_metricPoissonKernel hG x
  have h00 : 0 < Gt⁻¹ 0 0 := hG.inv.diag_pos
  have he := metricDualBasis_mul_cliffordConj hG (0 : Fin (m + 1))
  simp only [metricConjPoissonOfCauchy, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.add_apply,
    LinearMap.mulLeft_apply]
  rw [← hP]
  have h2 : (2 : ℝ) • metricCauchyKernel Gt x -
      cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0 *
        algebraMap ℝ _ (metricPoissonKernel Gt x) =
      cliffordConj (metricDualBasis Gt 0) * metricConjPoissonKernel Gt x := by
    rw [hsplit, smul_smul]
    norm_num
  rw [h2, ← mul_assoc, he,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul,
    inv_mul_cancel₀ h00.ne', one_smul]

theorem contDiffOn_algebraMap_metricPoissonKernel {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) :
    ContDiffOn ℝ ∞ (cliffordCoordinates fun x =>
      algebraMap ℝ (EuclideanCliffordAlgebra (m + 1)) (metricPoissonKernel Gt x)) {0}ᶜ := by
  have h : (cliffordCoordinates fun x =>
      algebraMap ℝ (EuclideanCliffordAlgebra (m + 1)) (metricPoissonKernel Gt x)) =
      fun x => cliffordCoordinateMap (LinearMap.id + cliffordConj :
        EuclideanCliffordAlgebra (m + 1) →ₗ[ℝ] EuclideanCliffordAlgebra (m + 1))
        (cliffordCoordinates (metricCauchyKernel Gt) x) := by
    funext x
    rw [cliffordCoordinates_apply, cliffordCoordinates_apply, cliffordCoordinateMap_apply,
      algebraMap_metricPoissonKernel hG]
    rfl
  rw [h]
  exact (cliffordCoordinateMap _).contDiff.comp_contDiffOn (contDiffOn_metricCauchyKernel hG)

theorem contDiffOn_metricConjPoissonKernel {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) :
    ContDiffOn ℝ ∞ (cliffordCoordinates (metricConjPoissonKernel Gt)) {0}ᶜ := by
  have h : cliffordCoordinates (metricConjPoissonKernel Gt) =
      fun x => cliffordCoordinateMap (metricConjPoissonOfCauchy Gt)
        (cliffordCoordinates (metricCauchyKernel Gt) x) := by
    funext x
    rw [cliffordCoordinates_apply, cliffordCoordinates_apply, cliffordCoordinateMap_apply,
      metricConjPoissonKernel_eq hG]
  rw [h]
  exact (cliffordCoordinateMap _).contDiff.comp_contDiffOn (contDiffOn_metricCauchyKernel hG)

/-- **`P_g` is `g`-harmonic** off the origin [BDKD07b, §3]. -/
theorem metricLaplacian_metricPoissonKernel {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {x : EuclideanPoint (m + 1)} (hx : x ≠ 0) :
    metricLaplacian Gt (fun y => algebraMap ℝ (EuclideanCliffordAlgebra (m + 1))
      (metricPoissonKernel Gt y)) x = 0 := by
  have hfun : (fun y => algebraMap ℝ (EuclideanCliffordAlgebra (m + 1))
      (metricPoissonKernel Gt y)) = fun y => (LinearMap.id + cliffordConj :
        EuclideanCliffordAlgebra (m + 1) →ₗ[ℝ] EuclideanCliffordAlgebra (m + 1))
        (metricCauchyKernel Gt y) := by
    funext y
    rw [algebraMap_metricPoissonKernel hG]
    rfl
  rw [hfun, metricLaplacian_comp_linearMap _ isOpen_compl_singleton
    ((contDiffOn_metricCauchyKernel hG).of_le (by simp)) hx,
    metricLaplacian_metricCauchyKernel hG hx, map_zero]

/-- **`Q_g` is `g`-harmonic** off the origin [BDKD07b, §3]. -/
theorem metricLaplacian_metricConjPoissonKernel {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {x : EuclideanPoint (m + 1)} (hx : x ≠ 0) :
    metricLaplacian Gt (metricConjPoissonKernel Gt) x = 0 := by
  rw [show metricConjPoissonKernel Gt = fun y => metricConjPoissonOfCauchy Gt
      (metricCauchyKernel Gt y) from funext (metricConjPoissonKernel_eq hG),
    metricLaplacian_comp_linearMap _ isOpen_compl_singleton
      ((contDiffOn_metricCauchyKernel hG).of_le (by simp)) hx,
    metricLaplacian_metricCauchyKernel hG hx, map_zero]

/-! ## Convolution over `ℝᵐ` and differentiation under the integral -/

variable (m) in
/-- The embedding `y̲ ↦ (0, y̲)` of `ℝᵐ` in `ℝ^{m+1}`. -/
def consZeroCLM : EuclideanPoint m →L[ℝ] EuclideanPoint (m + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => Fin.cons 0 y
      map_add' := fun y z => by
        ext i
        refine Fin.cases ?_ (fun k => ?_) i <;> simp
      map_smul' := fun c y => by
        ext i
        refine Fin.cases ?_ (fun k => ?_) i
        · simp only [Fin.cons_zero, RingHom.id_apply, Pi.smul_apply, smul_zero]
        · simp only [Fin.cons_succ, RingHom.id_apply, Pi.smul_apply] }

theorem consZeroCLM_apply (y : EuclideanPoint m) : consZeroCLM m y = Fin.cons 0 y := rfl

/-- **The convolution over `ℝᵐ`** `(K ∗ f)(x⁰, x̲) = ∫ K(x⁰, x̲ − y̲) f(y̲) dy̲`, in coordinates. -/
def metricConv (K : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1))
    (f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)) (x : EuclideanPoint (m + 1)) :
    EuclideanCliffordAlgebra (m + 1) :=
  (𝔈).symm (∫ y, 𝔈 (K (x - Fin.cons 0 y) * f y))

/-- The open set `x⁰ ≠ 0`. -/
def offHyperplane (m : ℕ) : Set (EuclideanPoint (m + 1)) := {x | x 0 ≠ 0}

theorem isOpen_offHyperplane : IsOpen (offHyperplane m) :=
  isOpen_ne_fun (continuous_apply 0) continuous_const

theorem offHyperplane_subset : offHyperplane m ⊆ {0}ᶜ := fun x hx h => hx (by
  rw [Set.mem_singleton_iff.1 h]; rfl)

theorem sub_cons_mem_offHyperplane {x : EuclideanPoint (m + 1)} (hx : x ∈ offHyperplane m)
    (y : EuclideanPoint m) : x - Fin.cons 0 y ∈ offHyperplane m := by
  simpa [offHyperplane] using hx

/-- The data of a convolution: a kernel smooth off the hyperplane and a continuous weight of
compact support. -/
structure MetricConvData (K : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1))
    (f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)) : Prop where
  kernel : ContDiffOn ℝ ∞ (cliffordCoordinates K) (offHyperplane m)
  weight : Continuous fun y => 𝔈 (f y)
  support : HasCompactSupport fun y => 𝔈 (f y)

theorem MetricConvData.partialKernel {K : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)}
    {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)} (h : MetricConvData K f)
    (k : Fin (m + 1)) : MetricConvData (smoothPartial k K) f := by
  refine ⟨?_, h.weight, h.support⟩
  have heq : Set.EqOn (cliffordCoordinates (smoothPartial k K))
      (fun z => fderiv ℝ (cliffordCoordinates K) z (Pi.single k 1)) (offHyperplane m) :=
    fun z hz => cliffordCoordinates_smoothPartial_apply k K z
      ((h.kernel.contDiffAt (isOpen_offHyperplane.mem_nhds hz)).differentiableAt (by simp))
  refine ContDiffOn.congr ?_ heq
  exact (h.kernel.fderiv_of_isOpen isOpen_offHyperplane (by simp)).clm_apply contDiffOn_const

/-- The kernel in the variables `(x, y̲)`, in coordinates. -/
def metricConvKernel (K : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1))
    (p : EuclideanPoint (m + 1) × EuclideanPoint m) : EuclideanCliffordCoordinates (m + 1) :=
  cliffordCoordinates K (p.1 - consZeroCLM m p.2)

theorem contDiffOn_metricConvKernel {K : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)}
    (hK : ContDiffOn ℝ ∞ (cliffordCoordinates K) (offHyperplane m)) :
    ContDiffOn ℝ ∞ (metricConvKernel K) {p | p.1 ∈ offHyperplane m} := by
  have hlin : ContDiff ℝ ∞ fun p : EuclideanPoint (m + 1) × EuclideanPoint m =>
      p.1 - consZeroCLM m p.2 :=
    contDiff_fst.sub ((consZeroCLM m).contDiff.comp contDiff_snd)
  refine hK.comp hlin.contDiffOn fun p hp => ?_
  simpa [consZeroCLM_apply] using sub_cons_mem_offHyperplane hp p.2

theorem isOpen_offHyperplane_prod :
    IsOpen {p : EuclideanPoint (m + 1) × EuclideanPoint m | p.1 ∈ offHyperplane m} :=
  isOpen_offHyperplane.preimage continuous_fst

theorem cliffordCoordinates_metricConv
    (K : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1))
    (f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)) :
    cliffordCoordinates (metricConv K f) = fun x =>
      ∫ y, cliffordMulCoord (m + 1) (metricConvKernel K (x, y)) (𝔈 (f y)) := by
  funext x
  simp only [cliffordCoordinates_apply, metricConv, LinearEquiv.apply_symm_apply,
    metricConvKernel, consZeroCLM_apply, cliffordMulCoord_apply]

/-- **The convolution is smooth off the hyperplane**. -/
theorem MetricConvData.contDiffOn {K : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)}
    {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)} (h : MetricConvData K f) :
    ContDiffOn ℝ ∞ (cliffordCoordinates (metricConv K f)) (offHyperplane m) := by
  rw [cliffordCoordinates_metricConv]
  exact contDiffOn_integral_clm_apply isOpen_offHyperplane_prod
    (contDiffOn_metricConvKernel h.kernel)
    h.support.isCompact (h.weight.integrable_of_hasCompactSupport h.support)
    (fun y hy => image_eq_zero_of_notMem_tsupport (f := fun y => 𝔈 (f y)) hy)
    (cliffordMulCoord (m + 1))
    isOpen_offHyperplane fun x hx _ _ => hx

/-- **Differentiation under the integral**: `∂ₖ(K ∗ f) = (∂ₖK) ∗ f` off the hyperplane. -/
theorem MetricConvData.smoothPartial_metricConv
    {K : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)}
    {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)} (h : MetricConvData K f)
    (k : Fin (m + 1)) {x : EuclideanPoint (m + 1)} (hx : x ∈ offHyperplane m) :
    smoothPartial k (metricConv K f) x = metricConv (smoothPartial k K) f x := by
  have hd : DifferentiableAt ℝ (fun y => 𝔈 (metricConv K f y)) x :=
    (h.contDiffOn.contDiffAt (isOpen_offHyperplane.mem_nhds hx)).differentiableAt (by simp)
  rw [smoothPartial_eq_fderiv k hd]
  congr 1
  have hfd := fderiv_integral_clm_apply_apply (μ := volume) isOpen_offHyperplane_prod
    (contDiffOn_metricConvKernel h.kernel) h.support.isCompact
    (h.weight.integrable_of_hasCompactSupport h.support)
    (fun y hy => image_eq_zero_of_notMem_tsupport (f := fun y => 𝔈 (f y)) hy)
    (cliffordMulCoord (m + 1))
    isOpen_offHyperplane (fun x hx _ _ => hx) hx (Pi.single k 1)
  have hc := congrFun (cliffordCoordinates_metricConv K f)
  simp only [cliffordCoordinates_apply] at hc
  rw [show (fun y => 𝔈 (metricConv K f y)) = fun x =>
      ∫ y, cliffordMulCoord (m + 1) (metricConvKernel K (x, y)) (𝔈 (f y)) from funext hc, hfd]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hz := sub_cons_mem_offHyperplane hx y
  have hKd : DifferentiableAt ℝ (cliffordCoordinates K) (x - Fin.cons 0 y) :=
    (h.kernel.contDiffAt (isOpen_offHyperplane.mem_nhds hz)).differentiableAt (by simp)
  have hlin : HasFDerivAt (fun p : EuclideanPoint (m + 1) × EuclideanPoint m =>
      p.1 - consZeroCLM m p.2) ((ContinuousLinearMap.fst ℝ _ _) -
        (consZeroCLM m).comp (ContinuousLinearMap.snd ℝ _ _)) (x, y) :=
    (hasFDerivAt_fst).sub ((consZeroCLM m).hasFDerivAt.comp _ hasFDerivAt_snd)
  have hK' : fderiv ℝ (metricConvKernel K) (x, y) (Pi.single k 1, 0) =
      fderiv ℝ (cliffordCoordinates K) (x - Fin.cons 0 y) (Pi.single k 1) := by
    have hKd' : HasFDerivAt (cliffordCoordinates K)
        (fderiv ℝ (cliffordCoordinates K) (x - Fin.cons 0 y))
        ((fun p : EuclideanPoint (m + 1) × EuclideanPoint m => p.1 - consZeroCLM m p.2) (x, y)) :=
      hKd.hasFDerivAt
    have hcomp := (hKd'.comp (x, y) hlin).fderiv
    rw [show metricConvKernel K = cliffordCoordinates K ∘ fun p => p.1 - consZeroCLM m p.2
      from rfl, hcomp]
    simp
  dsimp only
  rw [hK', ← cliffordMulCoord_apply, ← cliffordCoordinates_apply (smoothPartial k K),
    cliffordCoordinates_smoothPartial_apply k K _ hKd]
  rfl

/-- The integrand of the convolution is integrable off the hyperplane. -/
theorem MetricConvData.integrable {K : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)}
    {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)} (h : MetricConvData K f)
    {x : EuclideanPoint (m + 1)} (hx : x ∈ offHyperplane m) :
    Integrable fun y => 𝔈 (K (x - Fin.cons 0 y) * f y) := by
  have hKc : Continuous fun y : EuclideanPoint m => cliffordCoordinates K (x - Fin.cons 0 y) := by
    refine h.kernel.continuousOn.comp_continuous
      ((continuous_const.sub (consZeroCLM m).continuous)) fun y => ?_
    simpa [consZeroCLM_apply] using sub_cons_mem_offHyperplane hx y
  have hfun : (fun y => 𝔈 (K (x - Fin.cons 0 y) * f y)) =
      fun y => cliffordMulCoord (m + 1) (cliffordCoordinates K (x - Fin.cons 0 y)) (𝔈 (f y)) := by
    funext y
    rw [cliffordCoordinates_apply, cliffordMulCoord_apply]
  rw [hfun]
  refine Continuous.integrable_of_hasCompactSupport
    (((cliffordMulCoord (m + 1)).continuous.comp hKc).clm_apply h.weight) ?_
  exact h.support.mono fun y hy h0 => hy (by simp [h0])

/-- `a (K ∗ f) = (aK) ∗ f`. -/
theorem MetricConvData.mul_metricConv
    {K : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)}
    {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)} (h : MetricConvData K f)
    {x : EuclideanPoint (m + 1)} (hx : x ∈ offHyperplane m) (a : EuclideanCliffordAlgebra (m + 1)) :
    a * metricConv K f x = metricConv (fun z => a * K z) f x := by
  have hc := ContinuousLinearMap.integral_comp_comm
    (cliffordCoordinateMap (LinearMap.mulLeft ℝ a)) (h.integrable hx)
  apply (𝔈).injective
  have hM : ∀ v, 𝔈 (a * (𝔈).symm v) = cliffordCoordinateMap (LinearMap.mulLeft ℝ a) v := by
    intro v
    rw [← LinearMap.mulLeft_apply (R := ℝ), ← cliffordCoordinateMap_apply,
      LinearEquiv.apply_symm_apply]
  rw [metricConv, metricConv, LinearEquiv.apply_symm_apply, hM, ← hc]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [cliffordCoordinateMap_apply, LinearMap.mulLeft_apply, mul_assoc]

/-- Convolution is additive in the kernel. -/
theorem metricConv_add {K₁ K₂ : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)}
    {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)} (h₁ : MetricConvData K₁ f)
    (h₂ : MetricConvData K₂ f) {x : EuclideanPoint (m + 1)} (hx : x ∈ offHyperplane m) :
    metricConv (fun z => K₁ z + K₂ z) f x = metricConv K₁ f x + metricConv K₂ f x := by
  simp only [metricConv, add_mul, map_add]
  rw [integral_add (h₁.integrable hx) (h₂.integrable hx), map_add]

/-- Convolution with kernels agreeing off the hyperplane. -/
theorem metricConv_congr {K₁ K₂ : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)}
    (hK : Set.EqOn K₁ K₂ (offHyperplane m))
    (f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1))
    {x : EuclideanPoint (m + 1)} (hx : x ∈ offHyperplane m) :
    metricConv K₁ f x = metricConv K₂ f x := by
  simp only [metricConv]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun y => by
    simp only [hK (sub_cons_mem_offHyperplane hx y)])

theorem metricConv_zero (f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1))
    (x : EuclideanPoint (m + 1)) : metricConv (fun _ => 0) f x = 0 := by
  simp [metricConv]

/-- Convolution commutes with finite sums of kernels. -/
theorem metricConv_finsetSum {ι : Type*} (s : Finset ι)
    {K : ι → EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)}
    {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (h : ∀ i, MetricConvData (K i) f) {x : EuclideanPoint (m + 1)} (hx : x ∈ offHyperplane m) :
    metricConv (fun z => ∑ i ∈ s, K i z) f x = ∑ i ∈ s, metricConv (K i) f x := by
  simp only [metricConv, Finset.sum_mul, map_sum]
  rw [integral_finsetSum _ fun i _ => (h i).integrable hx, map_sum]

/-- The data survive a linear map applied to the kernel. -/
theorem MetricConvData.map {K : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)}
    {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)} (h : MetricConvData K f)
    (T : EuclideanCliffordAlgebra (m + 1) →ₗ[ℝ] EuclideanCliffordAlgebra (m + 1)) :
    MetricConvData (fun z => T (K z)) f := by
  refine ⟨?_, h.weight, h.support⟩
  have hc : cliffordCoordinates (fun z => T (K z)) =
      fun z => cliffordCoordinateMap T (cliffordCoordinates K z) := by
    funext z
    rw [cliffordCoordinates_apply, cliffordCoordinates_apply, cliffordCoordinateMap_apply]
  rw [hc]
  exact (cliffordCoordinateMap T).contDiff.comp_contDiffOn h.kernel

theorem MetricConvData.mulLeft {K : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)}
    {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)} (h : MetricConvData K f)
    (a : EuclideanCliffordAlgebra (m + 1)) : MetricConvData (fun z => a * K z) f :=
  h.map (LinearMap.mulLeft ℝ a)

theorem MetricConvData.smul {K : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)}
    {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)} (h : MetricConvData K f) (c : ℝ) :
    MetricConvData (fun z => c • K z) f :=
  h.map (c • LinearMap.id)

theorem MetricConvData.add {K₁ K₂ : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)}
    {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)} (h₁ : MetricConvData K₁ f)
    (h₂ : MetricConvData K₂ f) : MetricConvData (fun z => K₁ z + K₂ z) f := by
  refine ⟨?_, h₁.weight, h₁.support⟩
  have hc : cliffordCoordinates (fun z => K₁ z + K₂ z) =
      fun z => cliffordCoordinates K₁ z + cliffordCoordinates K₂ z := by
    funext z
    simp [cliffordCoordinates_apply]
  rw [hc]
  exact h₁.kernel.add h₂.kernel

/-- `c (K ∗ f) = (cK) ∗ f` for real `c`. -/
theorem MetricConvData.smul_metricConv
    {K : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)}
    {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)} (h : MetricConvData K f)
    {x : EuclideanPoint (m + 1)} (hx : x ∈ offHyperplane m) (c : ℝ) :
    c • metricConv K f x = metricConv (fun z => c • K z) f x := by
  rw [Algebra.smul_def, h.mul_metricConv hx]
  simp only [← Algebra.smul_def]

/-- **`∂_g(K ∗ f) = (∂_g K) ∗ f`** off the hyperplane. -/
theorem MetricConvData.metricDirac_metricConv (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {K : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)}
    {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)} (h : MetricConvData K f)
    {x : EuclideanPoint (m + 1)} (hx : x ∈ offHyperplane m) :
    metricDirac Gt (metricConv K f) x = metricConv (metricDirac Gt K) f x := by
  rw [metricDirac, show metricDirac Gt K = fun z => ∑ k, metricDualBasis Gt k * smoothPartial k K z
    from rfl, metricConv_finsetSum _ (fun k => (h.partialKernel k).mulLeft
      (metricDualBasis Gt k)) hx]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h.smoothPartial_metricConv k hx, (h.partialKernel k).mul_metricConv hx]

/-- **`Δ_g(K ∗ f) = (Δ_g K) ∗ f`** off the hyperplane. -/
theorem MetricConvData.metricLaplacian_metricConv (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {K : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)}
    {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)} (h : MetricConvData K f)
    {x : EuclideanPoint (m + 1)} (hx : x ∈ offHyperplane m) :
    metricLaplacian Gt (metricConv K f) x = metricConv (metricLaplacian Gt K) f x := by
  have hev : ∀ l, smoothPartial l (metricConv K f) =ᶠ[𝓝 x] metricConv (smoothPartial l K) f :=
    fun l => eventually_of_mem (isOpen_offHyperplane.mem_nhds hx) fun y hy =>
      h.smoothPartial_metricConv l hy
  have h2 : ∀ k l, smoothPartial k (smoothPartial l (metricConv K f)) x =
      metricConv (smoothPartial k (smoothPartial l K)) f x := fun k l => by
    rw [(smoothPartial_eventuallyEq_of_eventuallyEq k (hev l)).eq_of_nhds,
      (h.partialKernel l).smoothPartial_metricConv k hx]
  have hdata : ∀ k l,
      MetricConvData (fun z => Gt⁻¹ k l • smoothPartial k (smoothPartial l K) z) f :=
    fun k l => ((h.partialKernel l).partialKernel k).smul (Gt⁻¹ k l)
  have hrow : ∀ k, MetricConvData
      (fun z => ∑ l, Gt⁻¹ k l • smoothPartial k (smoothPartial l K) z) f := by
    intro k
    refine ⟨?_, h.weight, h.support⟩
    have hc : cliffordCoordinates (fun z => ∑ l, Gt⁻¹ k l • smoothPartial k (smoothPartial l K) z)
        = fun z => ∑ l, cliffordCoordinates (fun z =>
          Gt⁻¹ k l • smoothPartial k (smoothPartial l K) z) z := by
      funext z
      simp [cliffordCoordinates_apply, map_sum]
    rw [hc]
    exact ContDiffOn.sum fun l _ => (hdata k l).kernel
  simp only [metricLaplacian, h2]
  change _ = metricConv (fun z => ∑ k, (fun z => ∑ l, Gt⁻¹ k l •
    smoothPartial k (smoothPartial l K) z) z) f x
  rw [metricConv_finsetSum _ hrow hx]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [metricConv_finsetSum _ (hdata k) hx]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact ((h.partialKernel l).partialKernel k).smul_metricConv hx _

/-! ## The Cauchy integral and the Poisson transforms -/

/-- **The metrodynamical Cauchy integral** `𝒞_g[f] = C_g ∗ f`. -/
def metricCauchyIntegral (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)) :
    EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1) :=
  metricConv (metricCauchyKernel Gt) f

/-- **The metrodynamical Poisson transform** `𝒫_g[f] = P_g ∗ f`. -/
def metricPoissonTransform (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)) :
    EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1) :=
  metricConv (fun z => algebraMap ℝ _ (metricPoissonKernel Gt z)) f

/-- **The metrodynamical conjugate Poisson transform** `𝒬_g[f] = Q_g ∗ f`. -/
def metricConjPoissonTransform (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)) :
    EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1) :=
  metricConv (metricConjPoissonKernel Gt) f

theorem metricConvData_metricCauchyKernel {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : Continuous fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y)) :
    MetricConvData (metricCauchyKernel Gt) f :=
  ⟨(contDiffOn_metricCauchyKernel hG).mono offHyperplane_subset, hf, hfc⟩

theorem metricConvData_metricPoissonKernel {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : Continuous fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y)) :
    MetricConvData (fun z => algebraMap ℝ (EuclideanCliffordAlgebra (m + 1))
      (metricPoissonKernel Gt z)) f :=
  ⟨(contDiffOn_algebraMap_metricPoissonKernel hG).mono offHyperplane_subset, hf, hfc⟩

theorem metricConvData_metricConjPoissonKernel {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : Continuous fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y)) :
    MetricConvData (metricConjPoissonKernel Gt) f :=
  ⟨(contDiffOn_metricConjPoissonKernel hG).mono offHyperplane_subset, hf, hfc⟩

/-- **The Cauchy integral is `g`-monogenic** off `x⁰ = 0` [BDKD07b, §3]. -/
theorem metricMonogenicOn_metricCauchyIntegral {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : Continuous fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y)) :
    MetricMonogenicOn Gt (metricCauchyIntegral Gt f) (offHyperplane m) := by
  have h := metricConvData_metricCauchyKernel hG hf hfc
  refine ⟨h.contDiffOn.of_le (by simp), fun x hx => ?_⟩
  rw [metricCauchyIntegral, h.metricDirac_metricConv Gt hx,
    metricConv_congr (K₂ := fun _ => 0) (fun z hz => metricDirac_metricCauchyKernel hG
      (offHyperplane_subset hz)) f hx, metricConv_zero]

/-- **The Poisson transform is `g`-harmonic** off `x⁰ = 0` [BDKD07b, §3]. -/
theorem metricHarmonicOn_metricPoissonTransform {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : Continuous fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y)) :
    MetricHarmonicOn Gt (metricPoissonTransform Gt f) (offHyperplane m) := by
  have h := metricConvData_metricPoissonKernel hG hf hfc
  refine ⟨h.contDiffOn.of_le (by simp), fun x hx => ?_⟩
  rw [metricPoissonTransform, h.metricLaplacian_metricConv Gt hx,
    metricConv_congr (K₂ := fun _ => 0) (fun z hz => metricLaplacian_metricPoissonKernel hG
      (offHyperplane_subset hz)) f hx, metricConv_zero]

/-- **The conjugate Poisson transform is `g`-harmonic** off `x⁰ = 0` [BDKD07b, §3]. -/
theorem metricHarmonicOn_metricConjPoissonTransform {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : Continuous fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y)) :
    MetricHarmonicOn Gt (metricConjPoissonTransform Gt f) (offHyperplane m) := by
  have h := metricConvData_metricConjPoissonKernel hG hf hfc
  refine ⟨h.contDiffOn.of_le (by simp), fun x hx => ?_⟩
  rw [metricConjPoissonTransform, h.metricLaplacian_metricConv Gt hx,
    metricConv_congr (K₂ := fun _ => 0) (fun z hz => metricLaplacian_metricConjPoissonKernel hG
      (offHyperplane_subset hz)) f hx, metricConv_zero]

/-- **`𝒞_g[f] = (ē₀e⁰/2) 𝒫_g[f] + (ē⁰/2) 𝒬_g[f]`** off `x⁰ = 0` [BDKD07b, §3]. -/
theorem metricCauchyIntegral_eq_split {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : Continuous fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y))
    {x : EuclideanPoint (m + 1)} (hx : x ∈ offHyperplane m) :
    metricCauchyIntegral Gt f x =
      (1 / 2 : ℝ) • (cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0 *
          metricPoissonTransform Gt f x +
        cliffordConj (metricDualBasis Gt 0) * metricConjPoissonTransform Gt f x) := by
  have hP := metricConvData_metricPoissonKernel hG hf hfc
  have hQ := metricConvData_metricConjPoissonKernel hG hf hfc
  rw [metricPoissonTransform, metricConjPoissonTransform, hP.mul_metricConv hx,
    hQ.mul_metricConv hx, ← metricConv_add (hP.mulLeft _) (hQ.mulLeft _) hx,
    ((hP.mulLeft _).add (hQ.mulLeft _)).smul_metricConv hx, metricCauchyIntegral]
  exact metricConv_congr (fun z _ => metricCauchyKernel_eq_split hG z) f hx

/-! ## The kernels on the hyperplanes `x⁰ = t` -/

/-- `J = a_{m+1}/2`. -/
theorem poissonMass_eq_half_sphereArea : poissonMass m = sphereArea (m + 1) / 2 := by
  have h := integral_two_mul_one_add_euclideanNormSq_rpow (n := m)
  have hsq : ∀ y : EuclideanPoint m, euclideanNormSq y = y ⬝ᵥ y :=
    fun y => by simp [euclideanNormSq, dotProduct, sq]
  simp only [hsq, integral_const_mul] at h
  rw [poissonMass]
  linarith

theorem metricPoissonKernel_cons (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (t : ℝ)
    (y : EuclideanPoint m) :
    metricPoissonKernel Gt (Fin.cons t y) =
      2 / sphereArea (m + 1) * metricPoissonScalar Gt t y := by
  simp [metricPoissonKernel, metricPoissonScalar]

/-- `x̲ = ∑ₖ yₖ e_{k+1}` for `x = (0, y̲)`. -/
theorem metricVector_cons_zero (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (y : EuclideanPoint m) :
    metricVector Gt (Fin.cons 0 y) = ∑ k : Fin m, y k • metricBasis Gt k.succ := by
  rw [metricVector_eq_sum, Fin.sum_univ_succ]
  simp

/-- `Q_g(t, y̲) = −(2/a_{m+1}) ∑ₖ qₖ(t, y̲) e_{k+1}`. -/
theorem metricConjPoissonKernel_cons (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (t : ℝ)
    (y : EuclideanPoint m) :
    metricConjPoissonKernel Gt (Fin.cons t y) = ∑ k : Fin m,
      (-(2 / sphereArea (m + 1)) * metricConjPoissonScalar Gt k t y) • metricBasis Gt k.succ := by
  rw [metricConjPoissonKernel, metricSpatialVector, Fin.tail_cons, cliffordConj_metricVector,
    metricVector_cons_zero, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, ← neg_smul, metricConjPoissonScalar]
  congr 1
  ring

theorem cons_sub_cons (t : ℝ) (x y : EuclideanPoint m) :
    (Fin.cons t x : EuclideanPoint (m + 1)) - Fin.cons 0 y = Fin.cons t (x - y) := by
  ext i
  refine Fin.cases ?_ (fun k => ?_) i <;> simp

/-- The coordinates of a product, expanded in the second factor. -/
theorem coords_mul_eq_sum (a b : EuclideanCliffordAlgebra (m + 1)) :
    𝔈 (a * b) = ∑ A, 𝔈 b A • 𝔈 (a * euclideanCliffordMonomial (m + 1) A) := by
  conv_lhs => rw [← sum_coord_smul_euclideanCliffordMonomial b]
  simp [Finset.mul_sum, map_sum, map_smul]

theorem continuous_metricConjPoissonScalar {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) (k : Fin m) {t : ℝ} (ht : t ≠ 0) :
    Continuous (metricConjPoissonScalar Gt k t) := by
  have hc : Continuous fun y : EuclideanPoint m => (Fin.cons t y : EuclideanPoint (m + 1)) :=
    continuous_const.finCons continuous_id
  refine (continuous_apply k).mul (((continuous_metricSq Gt).comp hc).rpow_const fun y =>
    Or.inl (metricSq_pos hG ?_).ne')
  intro h
  exact ht (by simpa using congrFun h 0)

/-- A finite sum of scalar integrals against constant vectors converges termwise. -/
theorem tendsto_integral_sum_smul {X ι : Type*} [MeasurableSpace X] {μ : ℝ → Measure X}
    (s : Finset ι) {l : Filter ℝ} {g : ι → ℝ → X → ℝ} {L : ι → ℝ}
    {v : ι → EuclideanCliffordCoordinates (m + 1)}
    (hint : ∀ᶠ t in l, ∀ i ∈ s, Integrable (g i t) (μ t))
    (hlim : ∀ i ∈ s, Tendsto (fun t => ∫ x, g i t x ∂(μ t)) l (𝓝 (L i))) :
    Tendsto (fun t => ∫ x, ∑ i ∈ s, g i t x • v i ∂(μ t)) l (𝓝 (∑ i ∈ s, L i • v i)) := by
  refine (tendsto_finsetSum s fun i hi => (hlim i hi).smul_const (v i)).congr' ?_
  filter_upwards [hint] with t ht
  rw [integral_finsetSum _ fun i hi => (ht i hi).smul_const (v i)]
  exact Finset.sum_congr rfl fun i _ => (integral_smul_const _ _).symm

/-! ## The distributional limits of the kernels -/

/-- **`P_g(x⁰, ·) → δ/√det G̃`** as `x⁰ → 0+` [BDKD07b, §3]. -/
theorem tendsto_integral_metricPoissonKernel_mul {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {φ : EuclideanPoint m → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun t => ∫ y, metricPoissonKernel Gt (Fin.cons t y) * φ y) (𝓝[>] 0)
      (𝓝 (φ 0 / √Gt.det)) := by
  have h := (tendsto_integral_metricPoissonScalar_mul hG hφ hc).const_mul (2 / sphereArea (m + 1))
  have ha : sphereArea (m + 1) ≠ 0 := (sphereMeasure_real_univ_pos m.succ_pos).ne'
  rw [poissonMass_eq_half_sphereArea] at h
  convert h using 2
  · simp only [metricPoissonKernel_cons, mul_assoc, integral_const_mul]
  · field_simp

/-- **`P_g(x⁰, ·) → −δ/√det G̃`** as `x⁰ → 0−`. -/
theorem tendsto_integral_metricPoissonKernel_mul_neg {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {φ : EuclideanPoint m → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun t => ∫ y, metricPoissonKernel Gt (Fin.cons t y) * φ y) (𝓝[<] 0)
      (𝓝 (-(φ 0 / √Gt.det))) := by
  have h := (tendsto_integral_metricPoissonScalar_mul_neg hG hφ hc).const_mul
    (2 / sphereArea (m + 1))
  have ha : sphereArea (m + 1) ≠ 0 := (sphereMeasure_real_univ_pos m.succ_pos).ne'
  rw [poissonMass_eq_half_sphereArea] at h
  convert h using 2
  · simp only [metricPoissonKernel_cons, mul_assoc, integral_const_mul]
  · field_simp

theorem metricSq_cons_zero {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    (z : EuclideanPoint m) : metricSq Gt (Fin.cons 0 z) = metricSq (spatialBlock Gt) z := by
  rw [metricSq_cons hG.isHermitian (posDef_spatialBlock hG)]
  simp

/-- **The Hilbert kernel** `H_g(x̲) = √det G̃ (2/a_{m+1}) x̲̄/|x̲|^{m+1}` [BDKD07b, §3]. -/
def metricHilbertKernel (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (z : EuclideanPoint m) :
    EuclideanCliffordAlgebra (m + 1) :=
  √Gt.det • ((2 / sphereArea (m + 1) * metricSq Gt (Fin.cons 0 z) ^ (-((m : ℝ) + 1) / 2)) •
    cliffordConj (metricVector Gt (Fin.cons 0 z)))

theorem metricHilbertKernel_eq_sum {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    (z : EuclideanPoint m) :
    metricHilbertKernel Gt z = ∑ k : Fin m, (√Gt.det * -(2 / sphereArea (m + 1)) *
      (z k * metricSq (spatialBlock Gt) z ^ (-((m : ℝ) + 1) / 2))) • metricBasis Gt k.succ := by
  rw [metricHilbertKernel, cliffordConj_metricVector, metricVector_cons_zero, metricSq_cons_zero hG,
    smul_neg, smul_neg, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, smul_smul, ← neg_smul]
  congr 1
  ring

/-- The ellipsoids `|z|_G > ε`. -/
def metricOuter (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (ε : ℝ) : Set (EuclideanPoint m) :=
  {z | ε < √(metricSq (spatialBlock Gt) z)}

/-- **The distribution `H_g`**, `⟨H_g, φ⟩ = lim_{ε→0+} ∫_{|x̲|_G>ε} H_g(x̲) φ(x̲) dx̲`. -/
def metricHilbertPairing (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (φ : EuclideanPoint m → ℝ) :
    EuclideanCliffordAlgebra (m + 1) :=
  (𝔈).symm (limUnder (𝓝[>] 0) fun ε => ∫ z in metricOuter Gt ε, φ z • 𝔈 (metricHilbertKernel Gt z))

/-- **The principal value `⟨H_g, φ⟩` exists**, and its value in the frame `e_{k+1}`. -/
theorem tendsto_metricHilbertPairing {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Tendsto (fun ε => ∫ z in metricOuter Gt ε, φ z • 𝔈 (metricHilbertKernel Gt z)) (𝓝[>] 0)
        (𝓝 (𝔈 (metricHilbertPairing Gt φ))) ∧
      𝔈 (metricHilbertPairing Gt φ) = ∑ k : Fin m, (√Gt.det * -(2 / sphereArea (m + 1)) *
        metricConjPoissonLimit (spatialBlock Gt) k φ) • 𝔈 (metricBasis Gt k.succ) := by
  have hpt : ∀ z, φ z • 𝔈 (metricHilbertKernel Gt z) = ∑ k : Fin m, (√Gt.det *
      -(2 / sphereArea (m + 1)) * (z k * metricSq (spatialBlock Gt) z ^ (-((m : ℝ) + 1) / 2) *
        φ z)) • 𝔈 (metricBasis Gt k.succ) := fun z => by
    rw [metricHilbertKernel_eq_sum hG, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_smul]
    congr 1
    ring
  have h := tendsto_integral_sum_smul (m := m) (μ := fun ε => volume.restrict (metricOuter Gt ε))
    Finset.univ (l := 𝓝[>] 0) (g := fun k ε z => √Gt.det * -(2 / sphereArea (m + 1)) *
      (z k * metricSq (spatialBlock Gt) z ^ (-((m : ℝ) + 1) / 2) * φ z))
    (L := fun k => √Gt.det * -(2 / sphereArea (m + 1)) *
      metricConjPoissonLimit (spatialBlock Gt) k φ) (v := fun k => 𝔈 (metricBasis Gt k.succ))
    (eventually_nhdsWithin_of_forall fun ε hε k _ =>
      (integrableOn_metricConj_of_pos _ k hφ.continuous hc hε).const_mul _)
    (fun k _ => by
      simp only [integral_const_mul]
      exact (tendsto_setIntegral_metricConjPoissonScalar_zero (posDef_spatialBlock hG) k hφ
        hc).const_mul _)
  simp only [← hpt] at h
  have heq : 𝔈 (metricHilbertPairing Gt φ) = ∑ k : Fin m, (√Gt.det * -(2 / sphereArea (m + 1)) *
      metricConjPoissonLimit (spatialBlock Gt) k φ) • 𝔈 (metricBasis Gt k.succ) := by
    rw [metricHilbertPairing, LinearEquiv.apply_symm_apply]
    exact h.limUnder_eq
  exact ⟨heq ▸ h, heq⟩

/-- **The shift vector** `w = ∑ₖ (G⁻¹u)ₖ eₖ`. -/
def metricShiftVector (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    EuclideanCliffordAlgebra (m + 1) :=
  metricVector Gt (Fin.cons 0 (metricShift Gt))

theorem coords_metricShiftVector (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    𝔈 (metricShiftVector Gt) = ∑ k : Fin m, metricShift Gt k • 𝔈 (metricBasis Gt k.succ) := by
  rw [metricShiftVector, metricVector_cons_zero, map_sum]
  simp only [map_smul]

/-- The limit of `Q_g(x⁰, ·)` along a filter `l` of `x⁰ ≠ 0` from the limits
`qₖ(x⁰, ·) → Lₖ − σ (J/√det G̃) wₖ δ` of its components: `(H_g + σ w δ)/√det G̃`. -/
theorem tendsto_integral_metricConjPoissonKernel_mul_of_scalar
    {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) {l : Filter ℝ} (hl : ∀ᶠ t in l, t ≠ 0)
    {σ : ℝ} (hQ : ∀ k, Tendsto (fun t => ∫ y, metricConjPoissonScalar Gt k t y * φ y) l
      (𝓝 (metricConjPoissonLimit (spatialBlock Gt) k φ -
        σ * (poissonMass m / √Gt.det * metricShift Gt k * φ 0)))) :
    Tendsto (fun t => ∫ y, φ y • 𝔈 (metricConjPoissonKernel Gt (Fin.cons t y))) l
      (𝓝 (𝔈 ((√Gt.det)⁻¹ • (metricHilbertPairing Gt φ + σ • φ 0 • metricShiftVector Gt)))) := by
  have ha : sphereArea (m + 1) ≠ 0 := (sphereMeasure_real_univ_pos m.succ_pos).ne'
  have hd : √Gt.det ≠ 0 := (Real.sqrt_pos.2 hG.det_pos).ne'
  have hpt : ∀ t y, φ y • 𝔈 (metricConjPoissonKernel Gt (Fin.cons t y)) = ∑ k : Fin m,
      (-(2 / sphereArea (m + 1)) * (metricConjPoissonScalar Gt k t y * φ y)) •
        𝔈 (metricBasis Gt k.succ) := fun t y => by
    rw [metricConjPoissonKernel_cons, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_smul]
    congr 1
    ring
  have h := tendsto_integral_sum_smul (m := m) (μ := fun _ => volume) Finset.univ
    (l := l) (g := fun k t y => -(2 / sphereArea (m + 1)) *
      (metricConjPoissonScalar Gt k t y * φ y))
    (L := fun k => -(2 / sphereArea (m + 1)) * (metricConjPoissonLimit (spatialBlock Gt) k φ -
      σ * (poissonMass m / √Gt.det * metricShift Gt k * φ 0)))
    (v := fun k => 𝔈 (metricBasis Gt k.succ))
    (hl.mono fun t ht k _ =>
      (((continuous_metricConjPoissonScalar hG k ht).mul hφ.continuous
        ).integrable_of_hasCompactSupport hc.mul_left).const_mul _)
    (fun k _ => by
      simp only [integral_const_mul]
      exact (hQ k).const_mul _)
  simp only [← hpt] at h
  convert h using 2
  rw [map_smul, map_add, map_smul, map_smul, (tendsto_metricHilbertPairing hG hφ hc).2,
    coords_metricShiftVector, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul (φ 0), smul_smul σ, ← add_smul, smul_smul, poissonMass_eq_half_sphereArea]
  congr 1
  field_simp
  ring

/-- **`Q_g(x⁰, ·) → (H_g + w δ)/√det G̃`** as `x⁰ → 0+` [BDKD07b, §3], corrected: the printed
`H_g/√det G̃` misses `w δ/√det G̃`, `w = ∑ₖ (G⁻¹u)ₖ eₖ`. -/
theorem tendsto_integral_metricConjPoissonKernel_mul {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Tendsto (fun t => ∫ y, φ y • 𝔈 (metricConjPoissonKernel Gt (Fin.cons t y))) (𝓝[>] 0)
      (𝓝 (𝔈 ((√Gt.det)⁻¹ • (metricHilbertPairing Gt φ + φ 0 • metricShiftVector Gt)))) := by
  simpa using tendsto_integral_metricConjPoissonKernel_mul_of_scalar hG hφ hc (l := 𝓝[>] 0) (σ := 1)
    (eventually_nhdsWithin_of_forall fun _ ht => ne_of_gt ht) fun k => by
      simpa using tendsto_integral_metricConjPoissonScalar_mul hG k hφ hc

/-- **`Q_g(x⁰, ·) → (H_g − w δ)/√det G̃`** as `x⁰ → 0−`. -/
theorem tendsto_integral_metricConjPoissonKernel_mul_neg
    {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Tendsto (fun t => ∫ y, φ y • 𝔈 (metricConjPoissonKernel Gt (Fin.cons t y))) (𝓝[<] 0)
      (𝓝 (𝔈 ((√Gt.det)⁻¹ • (metricHilbertPairing Gt φ - φ 0 • metricShiftVector Gt)))) := by
  simpa [← sub_eq_add_neg] using tendsto_integral_metricConjPoissonKernel_mul_of_scalar hG hφ hc
    (l := 𝓝[<] 0) (σ := -1) (eventually_nhdsWithin_of_forall fun _ ht => ne_of_lt ht) fun k => by
      simpa using tendsto_integral_metricConjPoissonScalar_mul_neg hG k hφ hc

/-! ## The boundary values of the transforms -/

/-- `ē₀e⁰ + ē⁰w = 1`: the coefficient of `f` in the boundary values is `1`. -/
theorem metricCauchyRiemann_identity {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) :
    cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0 +
      cliffordConj (metricDualBasis Gt 0) * metricShiftVector Gt = 1 := by
  have hc := schurComplement_mul_inv_zero_zero hG
  -- `e₀ = w + c e⁰`
  have hv : (Pi.single 0 1 : Fin (m + 1) → ℝ) =
      Fin.cons 0 (metricShift Gt) + schurComplement Gt • (Gt⁻¹ *ᵥ Pi.single 0 1) := by
    ext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [hc]
    · have := inv_succ_zero hG k
      simp only [Pi.single_apply, Fin.succ_ne_zero, ite_false, Pi.add_apply, Fin.cons_succ,
        Pi.smul_apply, smul_eq_mul]
      rw [show (Gt⁻¹ *ᵥ Pi.single 0 1) k.succ = Gt⁻¹ k.succ 0 by
        simp [mulVec, dotProduct, Pi.single_apply], this]
      linear_combination (metricShift Gt k) * hc
  have he0 : metricBasis Gt 0 =
      metricShiftVector Gt + schurComplement Gt • metricDualBasis Gt 0 := by
    rw [metricBasis, hv, metricVector_add, metricVector_smul]
    rfl
  have hanti : metricShiftVector Gt * metricDualBasis Gt 0 +
      metricDualBasis Gt 0 * metricShiftVector Gt = 0 := by
    rw [metricShiftVector, metricDualBasis, metricVector_mul_add hG, metricInner_dual hG]
    simp
  have hsq := metricVector_mul_self hG (Gt⁻¹ *ᵥ Pi.single 0 1)
  rw [← metricDualBasis, metricSq, ← metricInner, metricInner_dual_dual hG] at hsq
  rw [he0, map_add, map_smul, metricShiftVector, cliffordConj_metricVector, ← metricShiftVector,
    metricDualBasis, cliffordConj_metricVector, ← metricDualBasis, add_mul, smul_mul_assoc,
    neg_mul, neg_mul, neg_mul, hsq]
  have h1 : -(metricShiftVector Gt * metricDualBasis Gt 0) +
      -(metricDualBasis Gt 0 * metricShiftVector Gt) = 0 := by rw [← neg_add, hanti, neg_zero]
  rw [add_right_comm, h1, zero_add, map_neg, neg_neg, Algebra.algebraMap_eq_smul_one, smul_smul,
    hc, one_smul]

/-- **The convolution `H_g ∗ f`**,
`(H_g ∗ f)(x̲) = lim_{ε→0+} ∫_{|z̲|_G>ε} H_g(z̲) f(x̲ − z̲) dz̲`. -/
def metricHilbertConv (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)) (x : EuclideanPoint m) :
    EuclideanCliffordAlgebra (m + 1) :=
  (𝔈).symm (limUnder (𝓝[>] 0) fun ε =>
    ∫ z in metricOuter Gt ε, 𝔈 (metricHilbertKernel Gt z * f (x - z)))

/-- **The anisotropic Hilbert transform** `𝓗_g[f] = ē⁰ H_g ∗ f` [BDKD07b, §4]. -/
def metricHilbertTransform (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)) (x : EuclideanPoint m) :
    EuclideanCliffordAlgebra (m + 1) :=
  cliffordConj (metricDualBasis Gt 0) * metricHilbertConv Gt f x

/-- The frame products `e_{k+1} ε_A`, in coordinates. -/
abbrev metricFrameCoord (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (p : Fin m × Finset (Fin (m + 1))) : EuclideanCliffordCoordinates (m + 1) :=
  𝔈 (metricBasis Gt p.1.succ * euclideanCliffordMonomial (m + 1) p.2)

theorem coords_sum_smul_mul_eq {c : Fin m → ℝ} (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (F : EuclideanCliffordAlgebra (m + 1)) :
    𝔈 ((∑ k : Fin m, c k • metricBasis Gt k.succ) * F) =
      ∑ p : Fin m × Finset (Fin (m + 1)), (c p.1 * 𝔈 F p.2) • metricFrameCoord Gt p := by
  rw [Finset.sum_mul, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, map_smul, coords_mul_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [smul_smul]

/-- The scalar data `z̲ ↦ (f(x̲ − z̲))_A`. -/
theorem contDiff_coord_comp_sub {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : ContDiff ℝ 1 fun y => 𝔈 (f y)) (x : EuclideanPoint m) (A : Finset (Fin (m + 1))) :
    ContDiff ℝ 1 fun z => 𝔈 (f (x - z)) A :=
  (contDiff_apply ℝ (fun _ => ℝ) A).comp (hf.comp (contDiff_const.sub contDiff_id))

theorem hasCompactSupport_coord_comp_sub {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hfc : HasCompactSupport fun y => 𝔈 (f y)) (x : EuclideanPoint m) (A : Finset (Fin (m + 1))) :
    HasCompactSupport fun z => 𝔈 (f (x - z)) A := by
  have h : HasCompactSupport fun z => 𝔈 (f (x - z)) := by
    have := hfc.comp_homeomorph (Homeomorph.subLeft x)
    exact this
  exact h.comp_left (g := fun v : EuclideanCliffordCoordinates (m + 1) => v A) rfl

/-- **`H_g ∗ f` exists** for `f` of class `C¹` with compact support, and its value in the frame. -/
theorem tendsto_metricHilbertConv {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)} (hf : ContDiff ℝ 1 fun y => 𝔈 (f y))
    (hfc : HasCompactSupport fun y => 𝔈 (f y)) (x : EuclideanPoint m) :
    Tendsto (fun ε => ∫ z in metricOuter Gt ε, 𝔈 (metricHilbertKernel Gt z * f (x - z))) (𝓝[>] 0)
        (𝓝 (𝔈 (metricHilbertConv Gt f x))) ∧
      𝔈 (metricHilbertConv Gt f x) = ∑ p : Fin m × Finset (Fin (m + 1)),
        (√Gt.det * -(2 / sphereArea (m + 1)) * metricConjPoissonLimit (spatialBlock Gt) p.1
          (fun z => 𝔈 (f (x - z)) p.2)) • metricFrameCoord Gt p := by
  have hpt : ∀ z, 𝔈 (metricHilbertKernel Gt z * f (x - z)) = ∑ p : Fin m × Finset (Fin (m + 1)),
      (√Gt.det * -(2 / sphereArea (m + 1)) * (z p.1 * metricSq (spatialBlock Gt) z ^
        (-((m : ℝ) + 1) / 2) * 𝔈 (f (x - z)) p.2)) • metricFrameCoord Gt p := fun z => by
    rw [metricHilbertKernel_eq_sum hG, coords_sum_smul_mul_eq]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    ring
  have h := tendsto_integral_sum_smul (m := m) (μ := fun ε => volume.restrict (metricOuter Gt ε))
    Finset.univ (l := 𝓝[>] 0) (g := fun p ε z => √Gt.det * -(2 / sphereArea (m + 1)) *
      (z p.1 * metricSq (spatialBlock Gt) z ^ (-((m : ℝ) + 1) / 2) * 𝔈 (f (x - z)) p.2))
    (L := fun p => √Gt.det * -(2 / sphereArea (m + 1)) *
      metricConjPoissonLimit (spatialBlock Gt) p.1 (fun z => 𝔈 (f (x - z)) p.2))
    (v := metricFrameCoord Gt)
    (eventually_nhdsWithin_of_forall fun ε hε p _ =>
      (integrableOn_metricConj_of_pos _ p.1 (contDiff_coord_comp_sub hf x p.2).continuous
        (hasCompactSupport_coord_comp_sub hfc x p.2) hε).const_mul _)
    (fun p _ => by
      simp only [integral_const_mul]
      exact (tendsto_setIntegral_metricConjPoissonScalar_zero (posDef_spatialBlock hG) p.1
        (contDiff_coord_comp_sub hf x p.2)
          (hasCompactSupport_coord_comp_sub hfc x p.2)).const_mul _)
  simp only [← hpt] at h
  have heq : 𝔈 (metricHilbertConv Gt f x) = ∑ p : Fin m × Finset (Fin (m + 1)),
      (√Gt.det * -(2 / sphereArea (m + 1)) * metricConjPoissonLimit (spatialBlock Gt) p.1
        (fun z => 𝔈 (f (x - z)) p.2)) • metricFrameCoord Gt p := by
    rw [metricHilbertConv, LinearEquiv.apply_symm_apply]
    exact h.limUnder_eq
  exact ⟨heq ▸ h, heq⟩

theorem cons_sub_cons_sub (t : ℝ) (x z : EuclideanPoint m) :
    (Fin.cons t x : EuclideanPoint (m + 1)) - Fin.cons 0 (x - z) = Fin.cons t z := by
  rw [cons_sub_cons, sub_sub_cancel]

/-- The transforms on the hyperplane `x⁰ = t`, after `y̲ = x̲ − z̲`. -/
theorem coords_metricConv_cons (K : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1))
    (f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)) (t : ℝ) (x : EuclideanPoint m) :
    𝔈 (metricConv K f (Fin.cons t x)) = ∫ z, 𝔈 (K (Fin.cons t z) * f (x - z)) := by
  have h := integral_sub_left_eq_self (fun y : EuclideanPoint m =>
    𝔈 (K ((Fin.cons t x : EuclideanPoint (m + 1)) - (Fin.cons 0 y : EuclideanPoint (m + 1))) *
      f y)) (volume : Measure (EuclideanPoint m)) x
  rw [metricConv, LinearEquiv.apply_symm_apply, ← h]
  simp only [cons_sub_cons_sub]

theorem continuous_metricPoissonKernel_cons {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {t : ℝ} (ht : t ≠ 0) :
    Continuous fun z : EuclideanPoint m => metricPoissonKernel Gt (Fin.cons t z) := by
  have hc : Continuous fun y : EuclideanPoint m => (Fin.cons t y : EuclideanPoint (m + 1)) :=
    continuous_const.finCons continuous_id
  simp only [metricPoissonKernel_cons, metricPoissonScalar]
  refine continuous_const.mul (continuous_const.mul (((continuous_metricSq Gt).comp hc).rpow_const
    fun y => Or.inl (metricSq_pos hG ?_).ne'))
  intro h
  exact ht (by simpa using congrFun h 0)

theorem coords_eq_sum_monomial (F : EuclideanCliffordAlgebra (m + 1)) :
    𝔈 F = ∑ A, 𝔈 F A • 𝔈 (euclideanCliffordMonomial (m + 1) A) := by
  conv_lhs => rw [← sum_coord_smul_euclideanCliffordMonomial F]
  simp [map_sum, map_smul]

/-- The boundary limit of `𝒫_g[f]` along a filter `l` of `x⁰ ≠ 0` from the limit
`P_g(x⁰, ·) → σ δ/√det G̃` on continuous functions of compact support: `σ f/√det G̃`. -/
theorem tendsto_metricPoissonTransform_of_kernel {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : ContDiff ℝ 1 fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y))
    (x : EuclideanPoint m) {l : Filter ℝ} (hl : ∀ᶠ t in l, t ≠ 0) {σ : ℝ}
    (hP : ∀ φ : EuclideanPoint m → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun t => ∫ y, metricPoissonKernel Gt (Fin.cons t y) * φ y) l
        (𝓝 (σ * (φ 0 / √Gt.det)))) :
    Tendsto (fun t => 𝔈 (metricPoissonTransform Gt f (Fin.cons t x))) l
      (𝓝 (𝔈 (σ • (√Gt.det)⁻¹ • f x))) := by
  have hpt : ∀ t z, 𝔈 (algebraMap ℝ (EuclideanCliffordAlgebra (m + 1))
      (metricPoissonKernel Gt (Fin.cons t z)) * f (x - z)) = ∑ A,
        (metricPoissonKernel Gt (Fin.cons t z) * 𝔈 (f (x - z)) A) •
          𝔈 (euclideanCliffordMonomial (m + 1) A) := fun t z => by
    rw [coords_mul_eq_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, smul_smul, mul_comm]
  have h := tendsto_integral_sum_smul (m := m) (μ := fun _ => volume) Finset.univ
    (l := l) (g := fun A t z => metricPoissonKernel Gt (Fin.cons t z) * 𝔈 (f (x - z)) A)
    (L := fun A => σ * (𝔈 (f (x - 0)) A / √Gt.det))
    (v := fun A => 𝔈 (euclideanCliffordMonomial (m + 1) A))
    (hl.mono fun t ht A _ =>
      ((continuous_metricPoissonKernel_cons hG ht).mul
        (contDiff_coord_comp_sub hf x A).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_coord_comp_sub hfc x A).mul_left)
    (fun A _ => hP _ (contDiff_coord_comp_sub hf x A).continuous
      (hasCompactSupport_coord_comp_sub hfc x A))
  simp only [← hpt] at h
  simp only [metricPoissonTransform, coords_metricConv_cons]
  convert h using 2
  rw [map_smul, map_smul, coords_eq_sum_monomial (f x), Finset.smul_sum, Finset.smul_sum, sub_zero]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  ring

/-- **`𝒫_g[f](x⁰, ·) → f/√det G̃`** as `x⁰ → 0+` [BDKD07b, §3]. -/
theorem tendsto_metricPoissonTransform {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : ContDiff ℝ 1 fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y))
    (x : EuclideanPoint m) :
    Tendsto (fun t => 𝔈 (metricPoissonTransform Gt f (Fin.cons t x))) (𝓝[>] 0)
      (𝓝 (𝔈 ((√Gt.det)⁻¹ • f x))) := by
  simpa using tendsto_metricPoissonTransform_of_kernel hG hf hfc x (l := 𝓝[>] 0) (σ := 1)
    (eventually_nhdsWithin_of_forall fun _ ht => ne_of_gt ht)
    fun φ hφ hc => by simpa using tendsto_integral_metricPoissonKernel_mul hG hφ hc

/-- **`𝒫_g[f](x⁰, ·) → −f/√det G̃`** as `x⁰ → 0−`. -/
theorem tendsto_metricPoissonTransform_neg {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : ContDiff ℝ 1 fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y))
    (x : EuclideanPoint m) :
    Tendsto (fun t => 𝔈 (metricPoissonTransform Gt f (Fin.cons t x))) (𝓝[<] 0)
      (𝓝 (𝔈 (-((√Gt.det)⁻¹ • f x)))) := by
  simpa using tendsto_metricPoissonTransform_of_kernel hG hf hfc x (l := 𝓝[<] 0) (σ := -1)
    (eventually_nhdsWithin_of_forall fun _ ht => ne_of_lt ht)
    fun φ hφ hc => by simpa using tendsto_integral_metricPoissonKernel_mul_neg hG hφ hc

theorem coords_metricConjPoissonKernel_mul (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (t : ℝ)
    (z : EuclideanPoint m) (F : EuclideanCliffordAlgebra (m + 1)) :
    𝔈 (metricConjPoissonKernel Gt (Fin.cons t z) * F) = ∑ p : Fin m × Finset (Fin (m + 1)),
      (-(2 / sphereArea (m + 1)) * (metricConjPoissonScalar Gt p.1 t z * 𝔈 F p.2)) •
        metricFrameCoord Gt p := by
  rw [metricConjPoissonKernel_cons, coords_sum_smul_mul_eq]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  ring

theorem coords_metricShiftVector_mul (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (F : EuclideanCliffordAlgebra (m + 1)) :
    𝔈 (metricShiftVector Gt * F) = ∑ p : Fin m × Finset (Fin (m + 1)),
      (metricShift Gt p.1 * 𝔈 F p.2) • metricFrameCoord Gt p := by
  rw [metricShiftVector, metricVector_cons_zero, coords_sum_smul_mul_eq]

/-- **`𝒬_g[f](x⁰, ·) → (H_g ∗ f + w f)/√det G̃`** as `x⁰ → 0±`, the sign `±` on `w f`
[BDKD07b, §3], corrected (the printed `H_g ∗ f/√det G̃` misses `± w f/√det G̃`). -/
theorem tendsto_metricConjPoissonTransform {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : ContDiff ℝ 1 fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y))
    (x : EuclideanPoint m) :
    Tendsto (fun t => 𝔈 (metricConjPoissonTransform Gt f (Fin.cons t x))) (𝓝[>] 0)
        (𝓝 (𝔈 ((√Gt.det)⁻¹ • (metricHilbertConv Gt f x + metricShiftVector Gt * f x)))) ∧
      Tendsto (fun t => 𝔈 (metricConjPoissonTransform Gt f (Fin.cons t x))) (𝓝[<] 0)
        (𝓝 (𝔈 ((√Gt.det)⁻¹ • (metricHilbertConv Gt f x - metricShiftVector Gt * f x)))) := by
  have ha : sphereArea (m + 1) ≠ 0 := (sphereMeasure_real_univ_pos m.succ_pos).ne'
  have hd : √Gt.det ≠ 0 := (Real.sqrt_pos.2 hG.det_pos).ne'
  have hint : ∀ t : ℝ, t ≠ 0 → ∀ p : Fin m × Finset (Fin (m + 1)), Integrable fun z =>
      -(2 / sphereArea (m + 1)) * (metricConjPoissonScalar Gt p.1 t z * 𝔈 (f (x - z)) p.2) :=
    fun t ht p => (((continuous_metricConjPoissonScalar hG p.1 ht).mul
      (contDiff_coord_comp_sub hf x p.2).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_coord_comp_sub hfc x p.2).mul_left).const_mul _
  have hH := (tendsto_metricHilbertConv hG hf hfc x).2
  simp only [metricConjPoissonTransform, coords_metricConv_cons, coords_metricConjPoissonKernel_mul]
  have key : ∀ {l : Filter ℝ}, (∀ᶠ t in l, t ≠ 0) → ∀ σ : ℝ, (∀ p : Fin m × Finset (Fin (m + 1)),
      Tendsto (fun t => ∫ z, metricConjPoissonScalar Gt p.1 t z * 𝔈 (f (x - z)) p.2) l
        (𝓝 (metricConjPoissonLimit (spatialBlock Gt) p.1 (fun z => 𝔈 (f (x - z)) p.2) -
          σ * (poissonMass m / √Gt.det * metricShift Gt p.1 * 𝔈 (f (x - 0)) p.2)))) →
      Tendsto (fun t => ∫ z, ∑ p : Fin m × Finset (Fin (m + 1)), (-(2 / sphereArea (m + 1)) *
          (metricConjPoissonScalar Gt p.1 t z * 𝔈 (f (x - z)) p.2)) • metricFrameCoord Gt p) l
        (𝓝 (𝔈 ((√Gt.det)⁻¹ • (metricHilbertConv Gt f x + σ • (metricShiftVector Gt * f x))))) := by
    intro l hl σ hQ
    have h := tendsto_integral_sum_smul (m := m) (μ := fun _ => volume) Finset.univ
      (l := l) (g := fun p t z => -(2 / sphereArea (m + 1)) *
        (metricConjPoissonScalar Gt p.1 t z * 𝔈 (f (x - z)) p.2))
      (L := fun p => -(2 / sphereArea (m + 1)) * (metricConjPoissonLimit (spatialBlock Gt) p.1
        (fun z => 𝔈 (f (x - z)) p.2) - σ * (poissonMass m / √Gt.det * metricShift Gt p.1 *
          𝔈 (f (x - 0)) p.2))) (v := metricFrameCoord Gt)
      (hl.mono fun t ht p _ => hint t ht p)
      (fun p _ => by
        simp only [integral_const_mul]
        exact (hQ p).const_mul _)
    convert h using 2
    rw [map_smul, map_add, map_smul, hH, coords_metricShiftVector_mul, Finset.smul_sum,
      ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_smul σ, ← add_smul, smul_smul, poissonMass_eq_half_sphereArea, sub_zero]
    congr 1
    field_simp
    ring
  constructor
  · simpa using key (l := 𝓝[>] 0) (eventually_nhdsWithin_of_forall fun _ ht => ne_of_gt ht)
      1 fun p => by
        simpa using tendsto_integral_metricConjPoissonScalar_mul hG p.1
          (contDiff_coord_comp_sub hf x p.2) (hasCompactSupport_coord_comp_sub hfc x p.2)
  · simpa [← sub_eq_add_neg] using
      key (l := 𝓝[<] 0) (eventually_nhdsWithin_of_forall fun _ ht => ne_of_lt ht)
        (-1) fun p => by
        simpa using tendsto_integral_metricConjPoissonScalar_mul_neg hG p.1
          (contDiff_coord_comp_sub hf x p.2) (hasCompactSupport_coord_comp_sub hfc x p.2)

/-- Left multiplication is continuous in coordinates. -/
theorem tendsto_coords_mul_left {l : Filter ℝ} {F : ℝ → EuclideanCliffordAlgebra (m + 1)}
    {b : EuclideanCliffordAlgebra (m + 1)} (h : Tendsto (fun t => 𝔈 (F t)) l (𝓝 (𝔈 b)))
    (a : EuclideanCliffordAlgebra (m + 1)) :
    Tendsto (fun t => 𝔈 (a * F t)) l (𝓝 (𝔈 (a * b))) := by
  have hc := ((cliffordCoordinateMap (LinearMap.mulLeft ℝ a)).continuous.tendsto _).comp h
  simpa only [Function.comp_def, cliffordCoordinateMap_apply, LinearMap.mulLeft_apply] using hc

/-- **The anisotropic Plemelj–Sokhotski formulae** [BDKD07b, §§3–4], corrected:
`𝒞_g[f](x⁰, ·) → (1/√det G̃)(±½f + ½𝓗_g[f])` as `x⁰ → 0±`, for `f` of class `C¹` with compact
support (the printed `±½ē₀e⁰f` is `±½f`: `ē₀e⁰ + ē⁰w = 1`). -/
theorem tendsto_metricCauchyIntegral {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : ContDiff ℝ 1 fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y))
    (x : EuclideanPoint m) :
    Tendsto (fun t => 𝔈 (metricCauchyIntegral Gt f (Fin.cons t x))) (𝓝[>] 0)
        (𝓝 (𝔈 ((√Gt.det)⁻¹ • ((1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • metricHilbertTransform Gt f x)))) ∧
      Tendsto (fun t => 𝔈 (metricCauchyIntegral Gt f (Fin.cons t x))) (𝓝[<] 0)
        (𝓝 (𝔈 ((√Gt.det)⁻¹ •
          (-((1 / 2 : ℝ) • f x) + (1 / 2 : ℝ) • metricHilbertTransform Gt f x)))) := by
  have hcont := hf.continuous
  have hsplit : ∀ t : ℝ, t ≠ 0 → 𝔈 (metricCauchyIntegral Gt f (Fin.cons t x)) =
      (1 / 2 : ℝ) • (𝔈 (cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0 *
        metricPoissonTransform Gt f (Fin.cons t x)) + 𝔈 (cliffordConj (metricDualBasis Gt 0) *
          metricConjPoissonTransform Gt f (Fin.cons t x))) := fun t ht => by
    rw [metricCauchyIntegral_eq_split hG hcont hfc (by simpa [offHyperplane] using ht), map_smul,
      map_add]
  have hI := metricCauchyRiemann_identity hG
  obtain ⟨hQp, hQn⟩ := tendsto_metricConjPoissonTransform hG hf hfc x
  have key : ∀ σ : ℝ, ∀ H w F : EuclideanCliffordAlgebra (m + 1),
      cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0 * F +
        cliffordConj (metricDualBasis Gt 0) * (w * F) = F →
      (√Gt.det)⁻¹ • (σ • ((1 / 2 : ℝ) • F) +
        (1 / 2 : ℝ) • (cliffordConj (metricDualBasis Gt 0) * H))
        = (1 / 2 : ℝ) • (cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0 *
          (σ • ((√Gt.det)⁻¹ • F)) + cliffordConj (metricDualBasis Gt 0) *
            ((√Gt.det)⁻¹ • (H + σ • (w * F)))) := by
    intro σ H w F hw
    simp only [mul_smul_comm, mul_add]
    conv_lhs => rw [← hw]
    module
  have hwf : cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0 * f x +
      cliffordConj (metricDualBasis Gt 0) * (metricShiftVector Gt * f x) = f x := by
    rw [← mul_assoc, ← add_mul, hI, one_mul]
  constructor
  · have h := ((tendsto_coords_mul_left (tendsto_metricPoissonTransform hG hf hfc x)
      (cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0)).add
      (tendsto_coords_mul_left hQp (cliffordConj (metricDualBasis Gt 0)))).const_smul
        (1 / 2 : ℝ)
    have h' := h.congr' (eventually_nhdsWithin_of_forall (s := Ioi (0 : ℝ)) fun t ht =>
      (hsplit t (ne_of_gt ht)).symm)
    convert h' using 2
    have := key 1 (metricHilbertConv Gt f x) (metricShiftVector Gt) (f x) hwf
    simp only [one_smul] at this
    simp only [metricHilbertTransform]
    rw [this, map_smul, map_add]
  · have h := ((tendsto_coords_mul_left (tendsto_metricPoissonTransform_neg hG hf hfc x)
      (cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0)).add
      (tendsto_coords_mul_left hQn (cliffordConj (metricDualBasis Gt 0)))).const_smul
        (1 / 2 : ℝ)
    have h' := h.congr' (eventually_nhdsWithin_of_forall (s := Iio (0 : ℝ)) fun t ht =>
      (hsplit t (ne_of_lt ht)).symm)
    convert h' using 2
    have := key (-1) (metricHilbertConv Gt f x) (metricShiftVector Gt) (f x) hwf
    simp only [neg_smul, one_smul] at this
    simp only [metricHilbertTransform, sub_eq_add_neg]
    rw [this, map_smul, map_add]

/-! ## The case `u = 0` and the printed boundary values -/

/-- **For `u = 0`, `ē₀e⁰ = 1`** [BDKD07b, §4] (the case of [Felsberg], `g₀₁ = g₀₂ = 0`). -/
theorem cliffordConj_metricBasis_mul_metricDualBasis_of_mixedRow_eq_zero
    {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef) (hu : mixedRow Gt = 0) :
    cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0 = 1 := by
  have h := metricCauchyRiemann_identity hG
  have hw : metricShiftVector Gt = 0 := by
    rw [metricShiftVector, metricShift, hu, mulVec_zero]
    have : (Fin.cons 0 (0 : Fin m → ℝ) : Fin (m + 1) → ℝ) = 0 := by
      ext i; refine Fin.cases ?_ (fun k => ?_) i <;> simp
    rw [this, metricVector_zero]
  rwa [hw, mul_zero, add_zero] at h

theorem metricVector_ne_zero {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    {x : Fin n → ℝ} (hx : x ≠ 0) : metricVector Gt x ≠ 0 := by
  intro h
  have h2 := metricVector_mul_self hG x
  rw [h, zero_mul, Algebra.algebraMap_eq_smul_one] at h2
  have := (smul_eq_zero.1 h2.symm).resolve_right euclideanClifford_one_ne_zero
  exact (metricSq_pos hG hx).ne' (neg_eq_zero.1 this)

/-- **The witness metric** `G̃ = (2, e₁ᵀ; e₁, 1)` on `ℝ^{m+2}`: positive definite, with `u = e₁`. -/
def witnessMetric (m : ℕ) : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ :=
  blockMetric 2 (Pi.single 0 1) 1

theorem posDef_witnessMetric : (witnessMetric m).PosDef :=
  posDef_blockMetric PosDef.one (by simp)

theorem metricShift_witnessMetric : metricShift (witnessMetric m) = Pi.single 0 1 := by
  rw [metricShift, witnessMetric, spatialBlock_blockMetric, mixedRow_blockMetric, inv_one,
    one_mulVec]

theorem metricShiftVector_witnessMetric_ne_zero : metricShiftVector (witnessMetric m) ≠ 0 := by
  rw [metricShiftVector, metricShift_witnessMetric]
  refine metricVector_ne_zero posDef_witnessMetric fun h => ?_
  have := congrFun h (Fin.succ 0)
  simp at this

/-- `ē⁰w ≠ 0` for the witness metric. -/
theorem cliffordConj_metricDualBasis_mul_metricShiftVector_ne_zero :
    cliffordConj (metricDualBasis (witnessMetric m) 0) * metricShiftVector (witnessMetric m) ≠
      0 := by
  intro h
  have h2 := congrArg (fun a => metricDualBasis (witnessMetric m) 0 * a) h
  simp only [← mul_assoc, metricDualBasis_mul_cliffordConj posDef_witnessMetric, mul_zero,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h2
  exact metricShiftVector_witnessMetric_ne_zero
    ((smul_eq_zero.1 h2).resolve_left (posDef_witnessMetric.inv.diag_pos (i := 0)).ne')

variable (m) in
/-- A bump about the origin of `ℝ^{m+1}`, `1` near `0`. -/
def spatialBump : ContDiffBump (0 : EuclideanPoint (m + 1)) := ⟨1, 2, one_pos, one_lt_two⟩

theorem spatialBump_zero : spatialBump m 0 = 1 :=
  (spatialBump m).one_of_mem_closedBall (by simp [spatialBump])

/-- **The printed `Q_g → H_g/√det G̃` fails** [BDKD07b, §3]: for the witness metric and a bump,
the limit has the extra `w φ(0)/√det G̃`, `w ≠ 0`. -/
theorem not_tendsto_integral_metricConjPoissonKernel_printed :
    ¬ ∀ (Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ), Gt.PosDef →
      ∀ φ : EuclideanPoint (m + 1) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Tendsto (fun t => ∫ y, φ y • euclideanCliffordCoordinateEquiv (m + 1 + 1)
          (metricConjPoissonKernel Gt (Fin.cons t y))) (𝓝[>] 0)
          (𝓝 (euclideanCliffordCoordinateEquiv (m + 1 + 1)
            ((√Gt.det)⁻¹ • metricHilbertPairing Gt φ))) := by
  intro h
  have hG := posDef_witnessMetric (m := m)
  have hb : ContDiff ℝ ∞ (spatialBump m) := (spatialBump m).contDiff (n := ⊤)
  have hbc := (spatialBump m).hasCompactSupport
  have h1 := h _ hG _ hb hbc
  have h2 := tendsto_integral_metricConjPoissonKernel_mul hG (hb.of_le (by simp)) hbc
  have heq := tendsto_nhds_unique h2 h1
  rw [spatialBump_zero, one_smul, smul_add, map_add, add_eq_left] at heq
  have hd : (√(witnessMetric m).det)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hG.det_pos).ne'
  rw [map_smul] at heq
  exact metricShiftVector_witnessMetric_ne_zero
    ((euclideanCliffordCoordinateEquiv (m + 1 + 1)).injective
    (((smul_eq_zero.1 heq).resolve_left hd).trans (map_zero _).symm))

theorem contDiff_bump_smul_one :
    ContDiff ℝ 1 fun y => euclideanCliffordCoordinateEquiv (m + 1 + 1)
      ((spatialBump m) y • (1 : EuclideanCliffordAlgebra (m + 1 + 1))) := by
  simp only [map_smul]
  exact (((spatialBump m).contDiff (n := ⊤)).of_le (by simp)).smul contDiff_const

theorem hasCompactSupport_bump_smul_one :
    HasCompactSupport fun y => euclideanCliffordCoordinateEquiv (m + 1 + 1)
      ((spatialBump m) y • (1 : EuclideanCliffordAlgebra (m + 1 + 1))) := by
  simp only [map_smul]
  exact (spatialBump m).hasCompactSupport.smul_right

/-- **The printed `𝒬_g[f] → H_g ∗ f/√det G̃` fails** [BDKD07b, §3]. -/
theorem not_tendsto_metricConjPoissonTransform_printed :
    ¬ ∀ (Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ), Gt.PosDef →
      ∀ f : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1 + 1),
      ContDiff ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (m + 1 + 1) (f y)) →
      HasCompactSupport (fun y => euclideanCliffordCoordinateEquiv (m + 1 + 1) (f y)) →
      ∀ x, Tendsto (fun t => euclideanCliffordCoordinateEquiv (m + 1 + 1)
          (metricConjPoissonTransform Gt f (Fin.cons t x))) (𝓝[>] 0)
          (𝓝 (euclideanCliffordCoordinateEquiv (m + 1 + 1)
            ((√Gt.det)⁻¹ • metricHilbertConv Gt f x))) := by
  intro h
  have hG := posDef_witnessMetric (m := m)
  have h1 := h _ hG _ contDiff_bump_smul_one hasCompactSupport_bump_smul_one 0
  have h2 := (tendsto_metricConjPoissonTransform hG contDiff_bump_smul_one
    hasCompactSupport_bump_smul_one 0).1
  have heq := tendsto_nhds_unique h2 h1
  rw [spatialBump_zero, one_smul, mul_one, smul_add, map_add, add_eq_left, map_smul] at heq
  have hd : (√(witnessMetric m).det)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hG.det_pos).ne'
  exact metricShiftVector_witnessMetric_ne_zero
    ((euclideanCliffordCoordinateEquiv (m + 1 + 1)).injective
    (((smul_eq_zero.1 heq).resolve_left hd).trans (map_zero _).symm))

/-- **The printed Plemelj–Sokhotski formulae fail** [BDKD07b, §§3–4]: with `±½ē₀e⁰f` in place of
`±½f`, at `x⁰ → 0+` and at `x⁰ → 0−`. -/
theorem not_tendsto_metricCauchyIntegral_printed :
    (¬ ∀ (Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ), Gt.PosDef →
      ∀ f : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1 + 1),
      ContDiff ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (m + 1 + 1) (f y)) →
      HasCompactSupport (fun y => euclideanCliffordCoordinateEquiv (m + 1 + 1) (f y)) →
      ∀ x, Tendsto (fun t => euclideanCliffordCoordinateEquiv (m + 1 + 1)
          (metricCauchyIntegral Gt f (Fin.cons t x))) (𝓝[>] 0)
          (𝓝 (euclideanCliffordCoordinateEquiv (m + 1 + 1) ((√Gt.det)⁻¹ •
            ((1 / 2 : ℝ) • (cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0 * f x) +
              (1 / 2 : ℝ) • metricHilbertTransform Gt f x))))) ∧
    (¬ ∀ (Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ), Gt.PosDef →
      ∀ f : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1 + 1),
      ContDiff ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (m + 1 + 1) (f y)) →
      HasCompactSupport (fun y => euclideanCliffordCoordinateEquiv (m + 1 + 1) (f y)) →
      ∀ x, Tendsto (fun t => euclideanCliffordCoordinateEquiv (m + 1 + 1)
          (metricCauchyIntegral Gt f (Fin.cons t x))) (𝓝[<] 0)
          (𝓝 (euclideanCliffordCoordinateEquiv (m + 1 + 1) ((√Gt.det)⁻¹ •
            (-((1 / 2 : ℝ) • (cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0 * f x)) +
              (1 / 2 : ℝ) • metricHilbertTransform Gt f x))))) := by
  have hG := posDef_witnessMetric (m := m)
  have hd : (√(witnessMetric m).det)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hG.det_pos).ne'
  have hI := metricCauchyRiemann_identity hG
  have hne := cliffordConj_metricDualBasis_mul_metricShiftVector_ne_zero (m := m)
  have hlim := tendsto_metricCauchyIntegral hG contDiff_bump_smul_one
    hasCompactSupport_bump_smul_one 0
  set A := cliffordConj (metricBasis (witnessMetric m) 0) * metricDualBasis (witnessMetric m) 0
  set B := cliffordConj (metricDualBasis (witnessMetric m) 0) * metricShiftVector (witnessMetric m)
  have hAB : (1 : EuclideanCliffordAlgebra (m + 1 + 1)) - A = B := by rw [← hI]; abel
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have heq := tendsto_nhds_unique hlim.1 (h _ hG _ contDiff_bump_smul_one
      hasCompactSupport_bump_smul_one 0)
    simp only [spatialBump_zero, one_smul, mul_one] at heq
    have h0 := (euclideanCliffordCoordinateEquiv (m + 1 + 1)).injective heq
    have h3 : (√(witnessMetric m).det)⁻¹ • ((1 / 2 : ℝ) • B) = 0 := by
      rw [← hAB, smul_sub, smul_sub]
      have := congrArg (fun v => v - (√(witnessMetric m).det)⁻¹ •
        ((1 / 2 : ℝ) • metricHilbertTransform (witnessMetric m)
          (fun y => (spatialBump m) y • (1 : EuclideanCliffordAlgebra (m + 1 + 1))) 0)) h0
      simp only [smul_add, add_sub_cancel_right] at this
      rw [this, sub_self]
    exact hne ((smul_eq_zero.1 ((smul_eq_zero.1 h3).resolve_left hd)).resolve_left (by norm_num))
  · have heq := tendsto_nhds_unique hlim.2 (h _ hG _ contDiff_bump_smul_one
      hasCompactSupport_bump_smul_one 0)
    simp only [spatialBump_zero, one_smul, mul_one] at heq
    have h0 := (euclideanCliffordCoordinateEquiv (m + 1 + 1)).injective heq
    have h3 : (√(witnessMetric m).det)⁻¹ • ((1 / 2 : ℝ) • B) = 0 := by
      rw [← hAB, smul_sub, smul_sub]
      have := congrArg (fun v => v - (√(witnessMetric m).det)⁻¹ •
        ((1 / 2 : ℝ) • metricHilbertTransform (witnessMetric m)
          (fun y => (spatialBump m) y • (1 : EuclideanCliffordAlgebra (m + 1 + 1))) 0)) h0
      simp only [smul_add, add_sub_cancel_right, smul_neg, neg_inj] at this
      rw [this, sub_self]
    exact hne ((smul_eq_zero.1 ((smul_eq_zero.1 h3).resolve_left hd)).resolve_left (by norm_num))

end CliffordAnalysis

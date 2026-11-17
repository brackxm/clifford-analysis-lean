/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.MetricClifford
public import CliffordAnalysis.Spherical.FinitePartRadialDirac
public import CliffordAnalysis.Harmonic.CauchyTransform

/-!
# The anisotropic Dirac and Laplace operators and their fundamental solutions

[BDKD07b, §2], in the model of `CliffordAnalysis/Euclidean/MetricClifford.lean` (`Cl_{0,n}` with
the covariant basis `eₖ = ι(L std_k)`, `LᵀL = G̃`):

* `metricDirac` — **`∂_g = ∑ₖ eᵏ ∂ₓₖ`**; `metricLaplacian` — **`Δ_g = ∑ₖₗ gᵏˡ ∂ₓₖ ∂ₓₗ`**;
  `metricDirac_metricDirac` — **`Δ_g = −∂_g∂_g`** on `C²` functions;
* `metricDirac_comp_metricFactor` — **the transfer**: `∂_g(F ∘ L) = (∂F) ∘ L`, the Euclidean Dirac
  operator of `Cl_{0,n}`; `metricLaplacian_comp_linearMap` — `Δ_g(T ∘ f) = T(Δ_g f)`, `T` linear;
* `metricLaplacian_eq_zero_of_metricDirac` — **a `g`-monogenic function is `g`-harmonic**, and so is
  every component, through a cutoff (`CliffordContDiffOn.exists_cliffordContDiff_eventuallyEq`);
* `metricFundamentalSolution` — `E_g(x) = (1/a_n) x̄/|x|_g^n`, `E_g = E ∘ L`
  (`metricFundamentalSolution_eq_comp`); `metricDistributionalDirac` — `∂_g` on distributions;
  `metricDistributionalDirac_cliffordOfFun_metricFundamentalSolution` — **`∂_g E_g = δ/√det G̃`**,
  by the change of variables `x = L⁻¹y` in `⟨∂_g E_g, φ⟩` and `∂E = δ`;
* `integral_metricNewtonKernel_mul_metricLaplacian` — **`Δ_g F_g = δ/√det G̃`**,
  `F_g(x) = −1/((n − 2) a_n) |x|_g^{2−n}`, `n ≥ 3`;
* `metricCauchyRiemann` — `D_g = ē₀∂_g = ē₀e⁰∂ₓ₀ + ē₀∂̲_g`; `metricCauchyKernel` — `C_g = E_g e⁰`,
  `metricDistributionalCauchyRiemann_cliffordOfFun_metricCauchyKernel` —
  **`D_g C_g = ē₀e⁰δ/√det G̃`**.

The printed `∂_g E_g = δ`, `Δ_g F_g = δ` and `D_g C_g = ē₀e⁰δ` hold only for `det G̃ = 1`: the
factor `1/√det G̃` is the Jacobian of `x = L⁻¹y`, the one [BDKD07b, §3] finds in `P_g → δ/√det G̃`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Matrix ClassicalAnalysis Filter Topology MeasureTheory Set
open scoped ContDiff Distributions

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## The operators -/

/-- **The anisotropic Dirac operator** `∂_g f = ∑ₖ eᵏ ∂ₓₖ f`. -/
def metricDirac (Gt : Matrix (Fin n) (Fin n) ℝ) (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  ∑ k, metricDualBasis Gt k * smoothPartial k f x

/-- **The anisotropic Laplace operator** `Δ_g f = ∑ₖ ∑ₗ gᵏˡ ∂ₓₖ ∂ₓₗ f`. -/
def metricLaplacian (Gt : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) (x : EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  ∑ k, ∑ l, Gt⁻¹ k l • smoothPartial k (smoothPartial l f) x

/-- **`g`-monogenic in `Ω`**: continuously differentiable with `∂_g f = 0` in `Ω`. -/
def MetricMonogenicOn (Gt : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) (Ω : Set (EuclideanPoint n)) : Prop :=
  ContDiffOn ℝ 1 (cliffordCoordinates f) Ω ∧ ∀ x ∈ Ω, metricDirac Gt f x = 0

/-- **`g`-harmonic in `Ω`**: of class `C²` with `Δ_g f = 0` in `Ω`. -/
def MetricHarmonicOn (Gt : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) (Ω : Set (EuclideanPoint n)) : Prop :=
  ContDiffOn ℝ 2 (cliffordCoordinates f) Ω ∧ ∀ x ∈ Ω, metricLaplacian Gt f x = 0

/-- The contraction of a symmetric family against `eᵏeˡ`: `∑ₖₗ eᵏeˡ Xₖₗ = −∑ₖₗ gᵏˡ Xₖₗ`. -/
theorem sum_metricDualBasis_mul_mul_of_symm {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (X : Fin n → Fin n → EuclideanCliffordAlgebra n) (hX : ∀ k l, X k l = X l k) :
    ∑ k, ∑ l, metricDualBasis Gt k * (metricDualBasis Gt l * X k l) =
      -∑ k, ∑ l, Gt⁻¹ k l • X k l := by
  set S := ∑ k, ∑ l, metricDualBasis Gt k * (metricDualBasis Gt l * X k l)
  have hswap : S = ∑ k, ∑ l, metricDualBasis Gt l * (metricDualBasis Gt k * X k l) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hX]
  have h2 : S + S = ∑ k, ∑ l, (-2 * Gt⁻¹ k l) • X k l := by
    conv_lhs => arg 2; rw [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_assoc, ← mul_assoc, ← add_mul, metricDualBasis_mul_add hG,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have h3 : (2 : ℝ) • S = (2 : ℝ) • -∑ k, ∑ l, Gt⁻¹ k l • X k l := by
    rw [two_smul, h2, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul, ← neg_smul]
    congr 1
    ring
  exact smul_right_injective _ two_ne_zero h3

/-- **`Δ_g = −∂_g∂_g`** on `C²` functions [BDKD07b, §2]. -/
theorem metricDirac_metricDirac {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiff 2 f) :
    metricDirac Gt (metricDirac Gt f) = fun x => -metricLaplacian Gt f x := by
  funext x
  have h1 : ∀ l, CliffordContDiff 1 (smoothPartial l f) := fun l => hf.smoothPartial l
  have hinner : ∀ k, smoothPartial k (metricDirac Gt f) x =
      ∑ l, metricDualBasis Gt l * smoothPartial k (smoothPartial l f) x := by
    intro k
    have hsum := smoothPartial_sum_of_cliffordContDiff k Finset.univ
      (g := fun l y => metricDualBasis Gt l • smoothPartial l f y)
      (fun l _ => (h1 l).clifford_smul _)
    have := congrFun hsum x
    rw [show metricDirac Gt f = fun y => ∑ l, metricDualBasis Gt l • smoothPartial l f y from rfl,
      this]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smoothPartial_clifford_smul_of_cliffordContDiff k (h1 l)]
    rfl
  rw [metricDirac]
  simp only [hinner, Finset.mul_sum]
  rw [sum_metricDualBasis_mul_mul_of_symm hG _ fun k l => by
    rw [smoothPartial_comm_of_cliffordContDiff k l hf], metricLaplacian]

/-! ## Locality through a cutoff -/

theorem metricDirac_eventuallyEq (Gt : Matrix (Fin n) (Fin n) ℝ)
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n}
    (h : f =ᶠ[𝓝 x] g) : metricDirac Gt f =ᶠ[𝓝 x] metricDirac Gt g := by
  have hall : ∀ᶠ y in 𝓝 x, ∀ k, smoothPartial k f y = smoothPartial k g y :=
    eventually_all.2 fun k => smoothPartial_eventuallyEq_of_eventuallyEq k h
  filter_upwards [hall] with y hy
  simp only [metricDirac, hy]

theorem metricLaplacian_eventuallyEq (Gt : Matrix (Fin n) (Fin n) ℝ)
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n}
    (h : f =ᶠ[𝓝 x] g) : metricLaplacian Gt f =ᶠ[𝓝 x] metricLaplacian Gt g := by
  have hall : ∀ᶠ y in 𝓝 x, ∀ k l, smoothPartial k (smoothPartial l f) y =
      smoothPartial k (smoothPartial l g) y :=
    eventually_all.2 fun k => eventually_all.2 fun l =>
      smoothPartial_eventuallyEq_of_eventuallyEq k
        (smoothPartial_eventuallyEq_of_eventuallyEq l h)
  filter_upwards [hall] with y hy
  simp only [metricLaplacian, hy]

/-- **`Δ_g = −∂_g∂_g` at a point**, for `f` of class `C²` near it. -/
theorem metricDirac_metricDirac_apply {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint n)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 (cliffordCoordinates f) U) {x : EuclideanPoint n}
    (hx : x ∈ U) : metricDirac Gt (metricDirac Gt f) x = -metricLaplacian Gt f x := by
  obtain ⟨g, hg, hfg⟩ := CliffordContDiffOn.exists_cliffordContDiff_eventuallyEq hf hU hx
  have h1 := metricDirac_eventuallyEq Gt (metricDirac_eventuallyEq Gt hfg)
  have h2 := metricLaplacian_eventuallyEq Gt hfg
  rw [h1.eq_of_nhds, h2.eq_of_nhds, metricDirac_metricDirac hG hg]

/-- **A `g`-monogenic function is `g`-harmonic** [BDKD07b, §2], for `f` of class `C²` (the source
asks `C¹`). -/
theorem metricLaplacian_eq_zero_of_metricDirac {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint n)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 (cliffordCoordinates f) U)
    (hD : ∀ x ∈ U, metricDirac Gt f x = 0) {x : EuclideanPoint n} (hx : x ∈ U) :
    metricLaplacian Gt f x = 0 := by
  have h0 : metricDirac Gt f =ᶠ[𝓝 x] fun _ => 0 :=
    eventually_of_mem (hU.mem_nhds hx) fun y hy => hD y hy
  have h1 := (metricDirac_eventuallyEq Gt h0).eq_of_nhds
  have h2 : metricDirac Gt (fun _ : EuclideanPoint n => (0 : EuclideanCliffordAlgebra n)) x =
      0 := by
    simp [metricDirac, smoothPartial_const]
  rw [h2, metricDirac_metricDirac_apply hG hU hf hx, neg_eq_zero] at h1
  exact h1

/-! ## The components of a `g`-harmonic function -/

/-- The coordinate derivatives act componentwise: `∂ₖ (f_A e_∅) = (∂ₖf)_A e_∅`. -/
theorem smoothPartial_algebraMap_coord (i : Fin n)
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) (A : Finset (Fin n)) :
    smoothPartial i (fun y => algebraMap ℝ (EuclideanCliffordAlgebra n) (𝔈 (f y) A)) =
      fun x => algebraMap ℝ (EuclideanCliffordAlgebra n) (𝔈 (smoothPartial i f x) A) := by
  funext x
  have h1 : ∀ c : ℝ, 𝔈 (algebraMap ℝ (EuclideanCliffordAlgebra n) c) = c • 𝔈 1 := fun c => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul]
  apply (euclideanCliffordCoordinateEquiv n).injective
  funext B
  simp only [smoothPartial, LinearEquiv.apply_symm_apply, h1, Pi.smul_apply, smul_eq_mul]
  exact deriv_mul_const_field _

/-- **A `g`-monogenic function is `g`-harmonic, and so are its components** [BDKD07b, §2], for `f`
of class `C²` (the source asks `C¹`): each `f_A e_∅` is `g`-harmonic. -/
theorem metricHarmonicOn_of_metricMonogenicOn {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint n)}
    (hU : IsOpen U) (hf2 : ContDiffOn ℝ 2 (cliffordCoordinates f) U)
    (hf : MetricMonogenicOn Gt f U) :
    MetricHarmonicOn Gt f U ∧
      ∀ A, MetricHarmonicOn Gt
        (fun y => algebraMap ℝ (EuclideanCliffordAlgebra n) (𝔈 (f y) A)) U := by
  have hΔ : ∀ x ∈ U, metricLaplacian Gt f x = 0 := fun x hx =>
    metricLaplacian_eq_zero_of_metricDirac hG hU hf2 hf.2 hx
  refine ⟨⟨hf2, hΔ⟩, fun A => ⟨?_, fun x hx => ?_⟩⟩
  · have h1 : cliffordCoordinates (fun y => algebraMap ℝ (EuclideanCliffordAlgebra n) (𝔈 (f y) A)) =
        fun y => 𝔈 (f y) A • 𝔈 1 := by
      funext y
      rw [cliffordCoordinates_apply, Algebra.algebraMap_eq_smul_one, map_smul]
    rw [h1]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ)
      A).contDiff.comp_contDiffOn hf2).smul contDiffOn_const
  · simp only [metricLaplacian, smoothPartial_algebraMap_coord]
    have h := hΔ x hx
    rw [metricLaplacian] at h
    have h2 : 𝔈 (∑ k, ∑ l, Gt⁻¹ k l • smoothPartial k (smoothPartial l f) x) A = 0 := by
      rw [h, map_zero, Pi.zero_apply]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
    simp only [Algebra.smul_def, ← map_mul, ← map_sum]
    rw [show ∑ k, ∑ l, Gt⁻¹ k l * 𝔈 (smoothPartial k (smoothPartial l f) x) A = 0 from h2,
      map_zero]

/-! ## The transfer to `Cl_{0,n}` -/

/-- `L G̃⁻¹ Lᵀ = 1`. -/
theorem metricFactor_mul_inv_mul_transpose {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef) :
    metricFactor Gt * Gt⁻¹ * (metricFactor Gt)ᵀ = 1 := by
  have hU : IsUnit (metricFactor Gt).det := isUnit_iff_ne_zero.2 (det_metricFactor_ne_zero hG)
  have hUT : IsUnit (metricFactor Gt)ᵀ.det := by rwa [det_transpose]
  rw [show Gt⁻¹ = ((metricFactor Gt)ᵀ * metricFactor Gt)⁻¹ by
      rw [metricFactor_transpose_mul_self hG], Matrix.mul_inv_rev, ← Matrix.mul_assoc,
    mul_nonsing_inv _ hU, Matrix.one_mul, nonsing_inv_mul _ hUT]

/-- `∑ₖ Lⱼₖ eᵏ = ε_j`, the `j`th orthonormal generator. -/
theorem sum_metricFactor_smul_metricDualBasis {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (j : Fin n) :
    ∑ k, metricFactor Gt j k • metricDualBasis Gt k =
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) := by
  have hv : ∀ v : Fin n → ℝ, ∑ k, v k • (Pi.single k 1 : Fin n → ℝ) = v := fun v => by
    ext i; simp [Pi.single_apply]
  have h1 : ∑ k, metricFactor Gt j k • (metricFactor Gt *ᵥ (Gt⁻¹ *ᵥ Pi.single k 1)) =
      (metricFactor Gt * Gt⁻¹ * (metricFactor Gt)ᵀ) *ᵥ Pi.single j 1 := by
    rw [← Matrix.mulVec_mulVec, ← hv ((metricFactor Gt)ᵀ *ᵥ Pi.single j 1), mulVec_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mulVec_smul, mulVec_mulVec]
    congr 1
    simp [mulVec, dotProduct, Pi.single_apply]
  simp only [metricDualBasis, metricVector, ← map_smul, ← map_sum]
  rw [h1, metricFactor_mul_inv_mul_transpose hG, one_mulVec]
  rfl

/-- **The transfer of the Dirac operator**: `∂_g(F ∘ L) = (∂F) ∘ L` wherever `F` is
differentiable at `Lx`. -/
theorem metricDirac_comp_metricFactor {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    {F : EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n}
    (hF : DifferentiableAt ℝ (cliffordCoordinates F) (metricFactor Gt *ᵥ x)) :
    metricDirac Gt (fun y => F (metricFactor Gt *ᵥ y)) x =
      smoothDirac F (metricFactor Gt *ᵥ x) := by
  have hchain : ∀ k, smoothPartial k (fun y => F (metricFactor Gt *ᵥ y)) x =
      ∑ j, metricFactor Gt j k • smoothPartial j F (metricFactor Gt *ᵥ x) := fun k =>
    smoothPartial_comp_linearSubstMap_apply (metricFactor Gt) k hF
  simp only [metricDirac, hchain, Finset.mul_sum, mul_smul_comm]
  rw [Finset.sum_comm]
  simp only [smoothDirac, ← smul_mul_assoc, ← Finset.sum_mul, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => by
    rw [sum_metricFactor_smul_metricDualBasis hG]

/-! ## Linear maps commute with `Δ_g` -/

/-- **`Δ_g(T ∘ f) = T(Δ_g f)`** for a real-linear `T`, `f` of class `C²` near the point. -/
theorem metricLaplacian_comp_linearMap {Gt : Matrix (Fin n) (Fin n) ℝ}
    (T : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint n)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 (cliffordCoordinates f) U) {x : EuclideanPoint n}
    (hx : x ∈ U) : metricLaplacian Gt (fun y => T (f y)) x = T (metricLaplacian Gt f x) := by
  obtain ⟨g, hg, hgf⟩ := CliffordContDiffOn.exists_cliffordContDiff_eventuallyEq hf hU hx
  replace hgf := hgf.symm
  have hTg : (fun y => T (g y)) =ᶠ[𝓝 x] fun y => T (f y) := hgf.fun_comp T
  rw [← (metricLaplacian_eventuallyEq Gt hTg).eq_of_nhds,
    ← (metricLaplacian_eventuallyEq Gt hgf).eq_of_nhds]
  have h1 : ∀ l, smoothPartial l (fun y => T (g y)) = fun y => T (smoothPartial l g y) :=
    fun l => smoothPartial_comp_linearMap_of_cliffordContDiff l (hg.of_le (by norm_num)) T
  have h2 : ∀ k l, smoothPartial k (smoothPartial l (fun y => T (g y))) x =
      T (smoothPartial k (smoothPartial l g) x) := fun k l => by
    rw [h1 l, smoothPartial_comp_linearMap_of_cliffordContDiff k (hg.smoothPartial l) T]
  simp only [metricLaplacian, h2, map_sum, map_smul]

/-! ## The fundamental solution and the Cauchy kernel -/

variable (n) in
/-- `a_n`, the area of the unit sphere `S^{n−1}` of `ℝⁿ`. -/
abbrev sphereArea : ℝ := (sphereMeasure n).real univ

/-- **The fundamental solution of `∂_g`** `E_g(x) = (1/a_n) x̄/|x|_g^n` [BDKD07b, §2]. -/
def metricFundamentalSolution (Gt : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  (sphereArea n)⁻¹ • (metricSq Gt x ^ (-(n : ℝ) / 2) • cliffordConj (metricVector Gt x))

/-- **`E_g = E ∘ L`**, `E` the fundamental solution of `Cl_{0,n}`. -/
theorem metricFundamentalSolution_eq_comp {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (x : EuclideanPoint n) :
    metricFundamentalSolution Gt x = fundamentalSolution n (metricFactor Gt *ᵥ x) := by
  have hsq : ∀ y : EuclideanPoint n, euclideanNormSq y = y ⬝ᵥ y :=
    fun y => by simp [euclideanNormSq, dotProduct, sq]
  rw [metricFundamentalSolution, fundamentalSolution, cauchyKernel_eq_smul_ι, hsq,
    ← metricSq_eq_dotProduct hG, metricVector, cliffordConj_ι,
    smul_neg, neg_smul, smul_neg]

theorem metricFactor_mulVec_ne_zero {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    {x : EuclideanPoint n} (hx : x ≠ 0) : metricFactor Gt *ᵥ x ≠ 0 :=
  fun h => hx (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2
    (isUnit_iff_ne_zero.2 (det_metricFactor_ne_zero hG))) (h.trans (mulVec_zero _).symm))

/-- `E_g` is smooth off the origin. -/
theorem contDiffOn_metricFundamentalSolution {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef) :
    ContDiffOn ℝ ∞ (cliffordCoordinates (metricFundamentalSolution Gt)) {0}ᶜ := by
  intro x hx
  have h := (smoothTwoSidedMonogenicOnNhd_fundamentalSolution _
    (metricFactor_mulVec_ne_zero hG hx)).smoothMonogenicAt.1
  have hcomp : cliffordCoordinates (metricFundamentalSolution Gt) =
      cliffordCoordinates (fundamentalSolution n) ∘ fun y => metricFactor Gt *ᵥ y := by
    funext y
    simp [cliffordCoordinates_apply, metricFundamentalSolution_eq_comp hG]
  rw [hcomp]
  exact (ContDiffAt.comp x h
    (Matrix.mulVecLin (metricFactor Gt)).toContinuousLinearMap.contDiff.contDiffAt
    ).contDiffWithinAt

/-- **`E_g` is `g`-monogenic off the origin**: `∂_g E_g = 0` for `x ≠ 0`. -/
theorem metricDirac_metricFundamentalSolution {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    {x : EuclideanPoint n} (hx : x ≠ 0) : metricDirac Gt (metricFundamentalSolution Gt) x = 0 := by
  have h := (smoothTwoSidedMonogenicOnNhd_fundamentalSolution _
    (metricFactor_mulVec_ne_zero hG hx)).smoothMonogenicAt
  have hfun : metricFundamentalSolution Gt =
      fun y => fundamentalSolution n (metricFactor Gt *ᵥ y) :=
    funext (metricFundamentalSolution_eq_comp hG)
  rw [hfun, metricDirac_comp_metricFactor hG (h.1.differentiableAt (by simp)), h.2]

/-- `∂_g(f c) = (∂_g f) c` for a constant `c`, at a point of differentiability. -/
theorem metricDirac_mul_const {Gt : Matrix (Fin n) (Fin n) ℝ}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) (c : EuclideanCliffordAlgebra n) :
    metricDirac Gt (fun y => f y * c) x = metricDirac Gt f x * c := by
  simp only [metricDirac, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (fun y => f y * c) = fun y => LinearMap.mulRight ℝ c (f y) from rfl,
    smoothPartial_comp_linearMap_apply k _ hf, LinearMap.mulRight_apply, mul_assoc]

theorem contDiffOn_mul_const {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint n)} {k : WithTop ℕ∞}
    (hf : ContDiffOn ℝ k (cliffordCoordinates f) U) (c : EuclideanCliffordAlgebra n) :
    ContDiffOn ℝ k (cliffordCoordinates fun y => f y * c) U := by
  have h : cliffordCoordinates (fun y => f y * c) =
      fun y => cliffordCoordinateMap (LinearMap.mulRight ℝ c) (cliffordCoordinates f y) := by
    funext y
    rw [cliffordCoordinates_apply, cliffordCoordinates_apply, cliffordCoordinateMap_apply]
    rfl
  rw [h]
  exact (cliffordCoordinateMap _).contDiff.comp_contDiffOn hf

variable {m : ℕ}

/-- **The Cauchy kernel** `C_g(x) = (1/a_{m+1}) x̄ e⁰/|x|_g^{m+1} = E_g(x) e⁰` [BDKD07b, §2]. -/
def metricCauchyKernel (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (x : EuclideanPoint (m + 1)) :
    EuclideanCliffordAlgebra (m + 1) :=
  metricFundamentalSolution Gt x * metricDualBasis Gt 0

theorem contDiffOn_metricCauchyKernel {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) :
    ContDiffOn ℝ ∞ (cliffordCoordinates (metricCauchyKernel Gt)) {0}ᶜ :=
  contDiffOn_mul_const (contDiffOn_metricFundamentalSolution hG) _

/-- **`C_g` is `g`-monogenic off the origin**. -/
theorem metricDirac_metricCauchyKernel {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {x : EuclideanPoint (m + 1)} (hx : x ≠ 0) :
    metricDirac Gt (metricCauchyKernel Gt) x = 0 := by
  have hd : DifferentiableAt ℝ (cliffordCoordinates (metricFundamentalSolution Gt)) x :=
    ((contDiffOn_metricFundamentalSolution hG).contDiffAt
      (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
  rw [show metricCauchyKernel Gt = fun y => metricFundamentalSolution Gt y * metricDualBasis Gt 0
    from rfl, metricDirac_mul_const hd, metricDirac_metricFundamentalSolution hG hx, zero_mul]

/-- **`C_g` is `g`-harmonic off the origin**. -/
theorem metricLaplacian_metricCauchyKernel {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {x : EuclideanPoint (m + 1)} (hx : x ≠ 0) :
    metricLaplacian Gt (metricCauchyKernel Gt) x = 0 :=
  metricLaplacian_eq_zero_of_metricDirac hG isOpen_compl_singleton
    ((contDiffOn_metricCauchyKernel hG).of_le (by simp))
    (fun _ hy => metricDirac_metricCauchyKernel hG hy) hx

/-! ## The distributional fundamental solutions -/

/-- **The anisotropic Dirac operator on distributions**, `∂_g T = ∑ₖ eᵏ ∂ₓₖ T`. -/
def metricDistributionalDirac (Gt : Matrix (Fin n) (Fin n) ℝ) :
    CliffordDistribution n →L[ℝ] CliffordDistribution n :=
  ∑ k : Fin n,
    (Distribution.mapCLM (cliffordCoordinateMap
      (LinearMap.mulLeft ℝ (metricDualBasis Gt k)))).comp
      (Distribution.lineDerivCLM (standardBasisVector k))

theorem metricDistributionalDirac_apply (Gt : Matrix (Fin n) (Fin n) ℝ) (T : CliffordDistribution n)
    (φ : 𝓓(euclideanOpens n, ℝ)) :
    metricDistributionalDirac Gt T φ =
      ∑ k : Fin n, cliffordCoordinateMap (LinearMap.mulLeft ℝ (metricDualBasis Gt k))
        (-T (TestFunction.lineDerivCLM ℝ (standardBasisVector k) φ)) := by
  simp [metricDistributionalDirac, Distribution.mapCLM_apply, Distribution.lineDerivCLM_apply]

/-- The test function `φ ∘ A`. -/
def testFunctionCompMulVec (A : Matrix (Fin n) (Fin n) ℝ) (φ : 𝓓(euclideanOpens n, ℝ))
    (hA : A.det ≠ 0) : 𝓓(euclideanOpens n, ℝ) :=
  ⟨fun y => φ (A *ᵥ y), φ.contDiff.comp (Matrix.mulVecLin A).toContinuousLinearMap.contDiff,
    hasCompactSupport_comp_mulVec φ.hasCompactSupport hA, by simp⟩

theorem testFunctionCompMulVec_apply (A : Matrix (Fin n) (Fin n) ℝ) (φ : 𝓓(euclideanOpens n, ℝ))
    (hA : A.det ≠ 0) (y : EuclideanPoint n) : testFunctionCompMulVec A φ hA y = φ (A *ᵥ y) := rfl

/-- The line derivative of a test function is its Fréchet derivative. -/
theorem testFunction_lineDerivCLM_apply (φ : 𝓓(euclideanOpens n, ℝ)) (v y : EuclideanPoint n) :
    (TestFunction.lineDerivCLM ℝ v φ : 𝓓(euclideanOpens n, ℝ)) y = fderiv ℝ φ y v := by
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
    ((φ.contDiff.differentiable (by simp)) y).lineDeriv_eq_fderiv]

/-- The chain rule for a test function: `∂ⱼ(φ ∘ A) = ∑ₖ Aₖⱼ (∂ₖφ) ∘ A`. -/
theorem fderiv_testFunctionCompMulVec (A : Matrix (Fin n) (Fin n) ℝ)
    (φ : 𝓓(euclideanOpens n, ℝ)) (hA : A.det ≠ 0) (j : Fin n) (y : EuclideanPoint n) :
    fderiv ℝ (testFunctionCompMulVec A φ hA) y (standardBasisVector j) =
      ∑ k, A k j * fderiv ℝ φ (A *ᵥ y) (standardBasisVector k) := by
  have hφd : ∀ z, DifferentiableAt ℝ φ z := fun z => (φ.contDiff.differentiable (by simp)) z
  have hcomp : (testFunctionCompMulVec A φ hA : EuclideanPoint n → ℝ) =
      φ ∘ (Matrix.mulVecLin A).toContinuousLinearMap := rfl
  rw [hcomp, ((hφd _).hasFDerivAt.comp y (ContinuousLinearMap.hasFDerivAt _)).fderiv]
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply]
  have hv : A *ᵥ standardBasisVector j = ∑ k, A k j • standardBasisVector k := by
    ext i
    simp [standardBasisVector, mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
  rw [hv, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]

theorem locallyIntegrable_cliffordCoordinates_metricFundamentalSolution
    {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef) :
    LocallyIntegrable (cliffordCoordinates (metricFundamentalSolution Gt)) := by
  have h := locallyIntegrable_comp_mulVec (det_metricFactor_ne_zero hG)
    (locallyIntegrable_cliffordCoordinates_fundamentalSolution (n := n))
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp [cliffordCoordinates_apply, metricFundamentalSolution_eq_comp hG]

/-- `eᵏ = ∑ⱼ (L⁻¹)ₖⱼ εⱼ`. -/
theorem metricDualBasis_eq_sum_inv {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef) (k : Fin n) :
    metricDualBasis Gt k = ∑ j, (metricFactor Gt)⁻¹ k j •
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) := by
  have hU : IsUnit (metricFactor Gt).det := isUnit_iff_ne_zero.2 (det_metricFactor_ne_zero hG)
  have hinv : metricFactor Gt * Gt⁻¹ = ((metricFactor Gt)⁻¹)ᵀ := by
    have h := metricFactor_mul_inv_mul_transpose hG
    have hUT : IsUnit (metricFactor Gt)ᵀ.det := by rwa [det_transpose]
    calc metricFactor Gt * Gt⁻¹ = metricFactor Gt * Gt⁻¹ * (metricFactor Gt)ᵀ *
          ((metricFactor Gt)ᵀ)⁻¹ := by
          rw [Matrix.mul_assoc _ (metricFactor Gt)ᵀ, mul_nonsing_inv _ hUT, Matrix.mul_one]
      _ = ((metricFactor Gt)⁻¹)ᵀ := by rw [h, Matrix.one_mul, transpose_nonsing_inv]
  rw [metricDualBasis, metricVector, mulVec_mulVec, hinv, ι_eq_sum_smul_generator]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp [mulVec, dotProduct, Pi.single_apply]

/-- **`∂_g E_g = δ/√det G̃`** [BDKD07b, §2] (the printed `δ` misses `1/√det G̃`), `n ≥ 1`. -/
theorem metricDistributionalDirac_cliffordOfFun_metricFundamentalSolution (hn : 0 < n)
    {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef) :
    metricDistributionalDirac Gt (cliffordOfFun (metricFundamentalSolution Gt)) =
      (√Gt.det)⁻¹ • cliffordDelta n := by
  set L := metricFactor Gt
  have hL := det_metricFactor_ne_zero hG
  have hLi : L⁻¹.det ≠ 0 := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hL
  have hloc := locallyIntegrable_cliffordCoordinates_metricFundamentalSolution hG
  have hlocE := locallyIntegrable_cliffordCoordinates_fundamentalSolution (n := n)
  ext φ : 1
  set ψ := testFunctionCompMulVec L⁻¹ φ hLi
  have hE := distributionalDirac_cliffordOfFun_fundamentalSolution_apply hn ψ
  rw [distributionalDirac_apply] at hE
  simp [Distribution.mapCLM_apply, Distribution.lineDerivCLM_apply] at hE
  have hofE : ∀ χ : 𝓓(euclideanOpens n, ℝ), cliffordOfFun (fundamentalSolution n) χ =
      ∫ y, χ y • cliffordCoordinates (fundamentalSolution n) y := fun χ =>
    Distribution.ofFun_apply (hlocE.locallyIntegrableOn _)
  have hofEg : ∀ χ : 𝓓(euclideanOpens n, ℝ), cliffordOfFun (metricFundamentalSolution Gt) χ =
      ∫ x, χ x • cliffordCoordinates (metricFundamentalSolution Gt) x := fun χ =>
    Distribution.ofFun_apply (hloc.locallyIntegrableOn _)
  set dφ : Fin n → EuclideanPoint n → ℝ := fun k x => fderiv ℝ φ x (standardBasisVector k)
  set J : Fin n → EuclideanCliffordCoordinates n := fun k =>
    ∫ y, dφ k (L⁻¹ *ᵥ y) • cliffordCoordinates (fundamentalSolution n) y
  -- the change of variables
  have hcv : ∀ k, (∫ x, dφ k x • cliffordCoordinates (metricFundamentalSolution Gt) x) =
      (√Gt.det)⁻¹ • J k := by
    intro k
    have h := integral_comp_mulVec hLi
      (fun x => dφ k x • cliffordCoordinates (metricFundamentalSolution Gt) x)
    have hpt : ∀ y, dφ k (L⁻¹ *ᵥ y) •
        cliffordCoordinates (metricFundamentalSolution Gt) (L⁻¹ *ᵥ y) =
        dφ k (L⁻¹ *ᵥ y) • cliffordCoordinates (fundamentalSolution n) y := fun y => by
      have hU : IsUnit L.det := isUnit_iff_ne_zero.2 hL
      rw [cliffordCoordinates_apply, cliffordCoordinates_apply,
        metricFundamentalSolution_eq_comp hG, mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]
    simp only [hpt] at h
    have h2 : (∫ x, dφ k x • cliffordCoordinates (metricFundamentalSolution Gt) x) =
        |L⁻¹.det| • J k := by
      rw [show J k = _ from h, smul_smul, mul_inv_cancel₀ (abs_pos.2 hLi).ne', one_smul]
    rw [h2, det_nonsing_inv, Ring.inverse_eq_inv', abs_inv, abs_det_metricFactor hG]
  -- the frames
  have hM : ∀ a : EuclideanCliffordAlgebra n, ∀ v,
      cliffordCoordinateMap (LinearMap.mulLeft ℝ a) v = 𝔈 (a * (𝔈).symm v) := fun _ _ => rfl
  have hgen : ∀ j, cliffordGeneratorCoordinateMap n j =
      cliffordCoordinateMap (LinearMap.mulLeft ℝ
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j))) := fun _ => rfl
  have hframe : ∑ j, cliffordGeneratorCoordinateMap n j (∑ k, L⁻¹ k j • J k) =
      ∑ k, cliffordCoordinateMap (LinearMap.mulLeft ℝ (metricDualBasis Gt k)) (J k) := by
    simp only [hgen, map_sum, map_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hM, metricDualBasis_eq_sum_inv hG, Finset.sum_mul, smul_mul_assoc, map_sum,
      map_smul]
    rfl
  -- the Euclidean integrals in terms of `J`
  have hdψ : ∀ j, (∫ y, (TestFunction.lineDerivCLM ℝ (standardBasisVector j) ψ :
      𝓓(euclideanOpens n, ℝ)) y • cliffordCoordinates (fundamentalSolution n) y) =
      ∑ k, L⁻¹ k j • J k := by
    intro j
    have hint : ∀ k, Integrable fun y =>
        dφ k (L⁻¹ *ᵥ y) • cliffordCoordinates (fundamentalSolution n) y := by
      intro k
      set χ := testFunctionCompMulVec L⁻¹
        (TestFunction.lineDerivCLM ℝ (standardBasisVector k) φ : 𝓓(euclideanOpens n, ℝ)) hLi
      have hχ : (χ : EuclideanPoint n → ℝ) = fun y => dφ k (L⁻¹ *ᵥ y) := by
        funext y
        rw [testFunctionCompMulVec_apply, testFunction_lineDerivCLM_apply]
      have h := hlocE.integrable_smul_left_of_hasCompactSupport χ.continuous χ.hasCompactSupport
      rw [hχ] at h
      exact h
    simp only [testFunction_lineDerivCLM_apply, ψ, fderiv_testFunctionCompMulVec, Finset.sum_smul]
    rw [integral_finsetSum _ fun k _ => ((hint k).smul (L⁻¹ k j)).congr
      (Eventually.of_forall fun y => by simp only [Pi.smul_apply, smul_smul, dφ])]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [dφ, smul_smul]
  simp only [hofE, hdψ] at hE
  rw [hframe] at hE
  rw [metricDistributionalDirac_apply]
  have hk : ∀ k, cliffordOfFun (metricFundamentalSolution Gt)
      (TestFunction.lineDerivCLM ℝ (standardBasisVector k) φ) = (√Gt.det)⁻¹ • J k := fun k => by
    rw [hofEg]
    simp only [testFunction_lineDerivCLM_apply]
    exact hcv k
  simp only [hk, map_neg, map_smul]
  have hψ0 : ψ 0 = φ 0 := by simp [ψ, testFunctionCompMulVec_apply]
  rw [Finset.sum_neg_distrib, ← Finset.smul_sum, ← smul_neg, hE, hψ0, _root_.smul_apply,
    cliffordDelta_apply]

/-! ## The fundamental solution of `Δ_g` -/

/-- **The anisotropic Laplacian of a real function**, `Δ_g φ = ∑ₖₗ gᵏˡ ∂ₖ∂ₗ φ`. -/
def metricLaplacianReal (Gt : Matrix (Fin n) (Fin n) ℝ) (φ : EuclideanPoint n → ℝ)
    (x : EuclideanPoint n) : ℝ :=
  ∑ k, ∑ l, Gt⁻¹ k l * coordDeriv k (coordDeriv l φ) x

/-- **The fundamental solution of `Δ_g`** `F_g(x) = −1/((n − 2) a_n) |x|_g^{2−n}`
[BDKD07b, §2], `n = m + 1`. -/
def metricNewtonKernel (Gt : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanPoint n) : ℝ :=
  -(((n : ℝ) - 2) * sphereArea n)⁻¹ * metricSq Gt x ^ ((2 - (n : ℝ)) / 2)

/-- The chain rule for `∂ⱼ(φ ∘ A)`. -/
theorem coordDeriv_comp_mulVec (A : Matrix (Fin n) (Fin n) ℝ) {φ : EuclideanPoint n → ℝ}
    (hφ : Differentiable ℝ φ) (j : Fin n) :
    coordDeriv j (fun y => φ (A *ᵥ y)) = fun y => ∑ k, A k j * coordDeriv k φ (A *ᵥ y) := by
  funext y
  have hcomp : (fun y => φ (A *ᵥ y)) = φ ∘ (Matrix.mulVecLin A).toContinuousLinearMap := rfl
  rw [coordDeriv, hcomp, ((hφ _).hasFDerivAt.comp y (ContinuousLinearMap.hasFDerivAt _)).fderiv]
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply]
  have hv : A *ᵥ (Pi.single j 1 : Fin n → ℝ) = ∑ k, A k j • (Pi.single k 1 : Fin n → ℝ) := by
    ext i
    simp [mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
  rw [hv, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, coordDeriv]

theorem coordDeriv_const_mul (c : ℝ) {φ : EuclideanPoint n → ℝ} (hφ : Differentiable ℝ φ)
    (j : Fin n) : coordDeriv j (fun y => c * φ y) = fun y => c * coordDeriv j φ y := by
  funext y
  rw [coordDeriv, fderiv_const_mul (hφ y)]
  rfl

/-- **The second-order chain rule**: `Δ(φ ∘ L⁻¹) = (Δ_g φ) ∘ L⁻¹`. -/
theorem hessianTrace_comp_inv_metricFactor {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    {φ : EuclideanPoint n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y : EuclideanPoint n) :
    hessianTrace (fun y => φ ((metricFactor Gt)⁻¹ *ᵥ y)) y =
      metricLaplacianReal Gt φ ((metricFactor Gt)⁻¹ *ᵥ y) := by
  set A := (metricFactor Gt)⁻¹
  have hψ : ContDiff ℝ ∞ fun y => φ (A *ᵥ y) :=
    hφ.comp (Matrix.mulVecLin A).toContinuousLinearMap.contDiff
  have hd : ∀ k, ContDiff ℝ ∞ (coordDeriv k φ) := fun k => contDiff_coordDeriv hφ k
  rw [hessianTrace_eq_sum_coordDeriv hψ]
  have h1 : ∀ j, coordDeriv j (coordDeriv j fun y => φ (A *ᵥ y)) y =
      ∑ k, ∑ l, A k j * A l j * coordDeriv l (coordDeriv k φ) (A *ᵥ y) := by
    intro j
    rw [coordDeriv_comp_mulVec A (hφ.differentiable (by simp)),
      coordDeriv_sum (f := fun k y => A k j * coordDeriv k φ (A *ᵥ y)) (fun k =>
        contDiff_const.mul ((hd k).comp (Matrix.mulVecLin A).toContinuousLinearMap.contDiff))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coordDeriv_const_mul (φ := fun y => coordDeriv k φ (A *ᵥ y)) _ (((hd k).comp
      (Matrix.mulVecLin A).toContinuousLinearMap.contDiff).differentiable (by simp)),
      coordDeriv_comp_mulVec A ((hd k).differentiable (by simp))]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  simp only [h1]
  have hinv : Gt⁻¹ = A * Aᵀ := by
    rw [show Gt⁻¹ = ((metricFactor Gt)ᵀ * metricFactor Gt)⁻¹ by
      rw [metricFactor_transpose_mul_self hG], Matrix.mul_inv_rev, transpose_nonsing_inv]
  rw [metricLaplacianReal, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_mul, hinv, coordDeriv_comm hφ]
  congr 1

/-- **`Δ_g F_g = δ/√det G̃`** [BDKD07b, §2] (the printed `δ` misses `1/√det G̃`), `n ≥ 3`:
`∫ F_g Δ_g φ = φ(0)/√det G̃` for every test function `φ`. -/
theorem integral_metricNewtonKernel_mul_metricLaplacian (hn : 3 ≤ n)
    {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef) {φ : EuclideanPoint n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    ∫ x, metricNewtonKernel Gt x * metricLaplacianReal Gt φ x = φ 0 / √Gt.det := by
  set A := (metricFactor Gt)⁻¹
  have hL := det_metricFactor_ne_zero hG
  have hA : A.det ≠ 0 := by rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hL
  have hU : IsUnit (metricFactor Gt).det := isUnit_iff_ne_zero.2 hL
  set ψ : EuclideanPoint n → ℝ := fun y => φ (A *ᵥ y)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (Matrix.mulVecLin A).toContinuousLinearMap.contDiff
  have hψc : HasCompactSupport ψ := hasCompactSupport_comp_mulVec hcs hA
  have h := integral_comp_mulVec hA (fun x => metricNewtonKernel Gt x * metricLaplacianReal Gt φ x)
  have hpt : ∀ y, metricNewtonKernel Gt (A *ᵥ y) * metricLaplacianReal Gt φ (A *ᵥ y) =
      -(((n : ℝ) - 2) * sphereArea n)⁻¹ * (euclideanNorm y ^ (2 - (n : ℝ)) * hessianTrace ψ y) := by
    intro y
    rw [hessianTrace_comp_inv_metricFactor hG hφ, metricNewtonKernel, metricSq_eq_dotProduct hG,
      mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec, euclideanNorm, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (euclideanNormSq_nonneg y),
      show euclideanNormSq y = y ⬝ᵥ y by simp [euclideanNormSq, dotProduct, sq]]
    ring_nf
    rfl
  simp only [hpt, integral_const_mul] at h
  have hn0 : 0 < n := by omega
  have hs : -(n : ℝ) < 2 - n := by linarith
  have hH : ContDiff ℝ ∞ (hessianTrace ψ) := by
    rw [hessianTrace_eq_sum_coordDeriv hψ]
    exact ContDiff.sum fun i _ => contDiff_coordDeriv (contDiff_coordDeriv hψ i) i
  have hHc : HasCompactSupport (hessianTrace ψ) := by
    refine (hψc.iteratedFDeriv (𝕜 := ℝ) 2).mono ?_
    intro x hx
    contrapose! hx
    simp [hessianTrace, Function.notMem_support.1 hx]
  rw [← radialFinitePart_eq_integral hn0 hH hHc hs, radialFinitePart_hessianTrace hψ hψc] at h
  have hψ0 : ψ 0 = φ 0 := by simp [ψ]
  rw [hψ0] at h
  have ha : sphereArea n ≠ 0 := (sphereMeasure_real_univ_pos hn0).ne'
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hval : -(((n : ℝ) - 2) * sphereArea n)⁻¹ * ((2 - (n : ℝ)) * (sphereArea n * φ 0)) =
      φ 0 := by
    field_simp
    ring
  rw [hval] at h
  have hdet : |A.det| = (√Gt.det)⁻¹ := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv', abs_inv, abs_det_metricFactor hG]
  have h2 := congrArg (fun z => |A.det| • z) h
  simp only [smul_smul, mul_inv_cancel₀ (abs_pos.2 hA).ne', one_smul] at h2
  rw [← h2, hdet, smul_eq_mul, div_eq_inv_mul]

/-! ## The anisotropic Cauchy–Riemann operator -/

/-- **The `m`-dimensional Dirac operator in the `G`-metric** `∂̲_g = ∑_{k=1}^m eᵏ ∂ₓₖ`. -/
def metricSpatialDirac (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (f : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)) (x : EuclideanPoint (m + 1)) :
    EuclideanCliffordAlgebra (m + 1) :=
  ∑ k : Fin m, metricDualBasis Gt k.succ * smoothPartial k.succ f x

/-- **The anisotropic Cauchy–Riemann operator** `D_g = ē₀∂_g`. -/
def metricCauchyRiemann (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (f : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)) (x : EuclideanPoint (m + 1)) :
    EuclideanCliffordAlgebra (m + 1) :=
  cliffordConj (metricBasis Gt 0) * metricDirac Gt f x

/-- **`D_g = ē₀e⁰∂ₓ₀ + ē₀∂̲_g`** [BDKD07b, §2]. -/
theorem metricCauchyRiemann_eq (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (f : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)) (x : EuclideanPoint (m + 1)) :
    metricCauchyRiemann Gt f x =
      cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0 * smoothPartial 0 f x +
        cliffordConj (metricBasis Gt 0) * metricSpatialDirac Gt f x := by
  rw [metricCauchyRiemann, metricDirac, Fin.sum_univ_succ, mul_add, mul_assoc]
  rfl

/-- `ē₀ e₀ = g₀₀`. -/
theorem cliffordConj_metricBasis_mul_self {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (k : Fin n) :
    metricBasis Gt k * cliffordConj (metricBasis Gt k) = algebraMap ℝ _ (Gt k k) := by
  rw [metricBasis, metricVector, cliffordConj_ι, mul_neg, ← metricVector,
    metricVector_mul_self hG, map_neg, neg_neg, metricSq]
  simp [mulVec, dotProduct, Pi.single_apply]

/-- **`g`-monogenicity through `D_g`**: `D_g f = 0` exactly where `∂_g f = 0`, `ē₀` being
invertible. -/
theorem metricCauchyRiemann_eq_zero_iff {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) (f : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1))
    (x : EuclideanPoint (m + 1)) :
    metricCauchyRiemann Gt f x = 0 ↔ metricDirac Gt f x = 0 := by
  constructor
  · intro h
    have h2 := congrArg (fun a => metricBasis Gt 0 * a) h
    simp only [metricCauchyRiemann, ← mul_assoc, cliffordConj_metricBasis_mul_self hG,
      mul_zero, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h2
    exact (smul_eq_zero.1 h2).resolve_left (hG.diag_pos (i := 0)).ne'
  · intro h
    rw [metricCauchyRiemann, h, mul_zero]

/-- **The anisotropic Cauchy–Riemann operator on distributions**, `D_g T = ē₀ ∂_g T`. -/
def metricDistributionalCauchyRiemann (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    CliffordDistribution (m + 1) →L[ℝ] CliffordDistribution (m + 1) :=
  (Distribution.mapCLM (cliffordCoordinateMap
    (LinearMap.mulLeft ℝ (cliffordConj (metricBasis Gt 0))))).comp (metricDistributionalDirac Gt)

/-- **`D_g C_g = ē₀e⁰δ/√det G̃`** [BDKD07b, §2] (the printed `ē₀e⁰δ` misses `1/√det G̃`). -/
theorem metricDistributionalCauchyRiemann_cliffordOfFun_metricCauchyKernel
    {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    (φ : 𝓓(euclideanOpens (m + 1), ℝ)) :
    metricDistributionalCauchyRiemann Gt (cliffordOfFun (metricCauchyKernel Gt)) φ =
      ((√Gt.det)⁻¹ * φ 0) • euclideanCliffordCoordinateEquiv (m + 1)
        (cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0) := by
  set R := cliffordCoordinateMap (LinearMap.mulRight ℝ (metricDualBasis Gt 0))
  have hloc := locallyIntegrable_cliffordCoordinates_metricFundamentalSolution hG
  have hcoord : cliffordCoordinates (metricCauchyKernel Gt) =
      fun x => R (cliffordCoordinates (metricFundamentalSolution Gt) x) := by
    funext x
    rw [cliffordCoordinates_apply, cliffordCoordinates_apply, cliffordCoordinateMap_apply]
    rfl
  have hlocC : LocallyIntegrable (cliffordCoordinates (metricCauchyKernel Gt)) := by
    rw [hcoord, locallyIntegrable_iff]
    intro K hK
    exact R.integrable_comp ((locallyIntegrable_iff.1 hloc) K hK)
  have hR : cliffordOfFun (metricCauchyKernel Gt) =
      Distribution.mapCLM R (cliffordOfFun (metricFundamentalSolution Gt)) := by
    ext χ : 1
    rw [Distribution.mapCLM_apply, cliffordOfFun, cliffordOfFun,
      Distribution.ofFun_apply (hlocC.locallyIntegrableOn _),
      Distribution.ofFun_apply (hloc.locallyIntegrableOn _),
      ← ContinuousLinearMap.integral_comp_comm R
        (χ.integrable_smul (hloc.locallyIntegrableOn _)), hcoord]
    simp only [map_smul]
  have hcomm : ∀ (a : EuclideanCliffordAlgebra (m + 1)) v,
      cliffordCoordinateMap (LinearMap.mulLeft ℝ a) (R v) =
        R (cliffordCoordinateMap (LinearMap.mulLeft ℝ a) v) := by
    intro a v
    obtain ⟨b, rfl⟩ := (euclideanCliffordCoordinateEquiv (m + 1)).surjective v
    simp only [R, cliffordCoordinateMap_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      mul_assoc]
  rw [metricDistributionalCauchyRiemann, ContinuousLinearMap.comp_apply, Distribution.mapCLM_apply,
    hR, metricDistributionalDirac_apply]
  simp only [Distribution.mapCLM_apply, map_neg, hcomm]
  have hsum : (∑ k, -R (cliffordCoordinateMap (LinearMap.mulLeft ℝ (metricDualBasis Gt k))
      (cliffordOfFun (metricFundamentalSolution Gt)
        (TestFunction.lineDerivCLM ℝ (standardBasisVector k) φ)))) =
      R (metricDistributionalDirac Gt (cliffordOfFun (metricFundamentalSolution Gt)) φ) := by
    rw [metricDistributionalDirac_apply, map_sum]
    simp only [map_neg]
  rw [hsum,
    metricDistributionalDirac_cliffordOfFun_metricFundamentalSolution (Nat.succ_pos m) hG,
    _root_.smul_apply, cliffordDelta_apply, smul_smul]
  simp only [R, map_smul, cliffordCoordinateMap_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, one_mul]

/-! ## The printed fundamental solutions -/

variable (n) in
/-- A smooth bump about the origin, `1` on the unit ball. -/
def originBump : ContDiffBump (0 : EuclideanPoint n) := ⟨1, 2, one_pos, one_lt_two⟩

variable (n) in
/-- The bump as a test function. -/
def originBumpTest : 𝓓(euclideanOpens n, ℝ) :=
  ⟨originBump n, (originBump n).contDiff, (originBump n).hasCompactSupport, by simp⟩

theorem originBump_zero : originBump n 0 = 1 :=
  (originBump n).one_of_mem_closedBall (by simp [originBump])

theorem originBumpTest_zero : originBumpTest n 0 = 1 := originBump_zero

/-- `4·1` is a metric with `√det = 2ⁿ`. -/
theorem posDef_four_smul_one : ((4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
  PosDef.one.smul (by norm_num)

theorem sqrt_det_four_smul_one : √((4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).det = 2 ^ n := by
  rw [det_smul, det_one, mul_one, Fintype.card_fin, show (4 : ℝ) ^ n = (2 ^ n) ^ 2 by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num, Real.sqrt_sq (by positivity)]

theorem eq_zero_of_smul_eq_self {E : Type*} [AddCommGroup E] [Module ℝ E] {a : ℝ} (ha : a ≠ 1)
    {v : E} (h : a • v = v) : v = 0 := by
  have h2 : (a - 1) • v = 0 := by rw [sub_smul, one_smul, h, sub_self]
  exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 ha)

theorem euclideanCliffordCoordinateEquiv_one_ne_zero : 𝔈 (1 : EuclideanCliffordAlgebra n) ≠ 0 :=
  fun h => euclideanClifford_one_ne_zero ((𝔈).injective (h.trans (map_zero _).symm))

/-- **The printed `∂_g E_g = δ` fails** [BDKD07b, §2], `n ≥ 1`: for `G̃ = 4·1`,
`∂_g E_g = 2⁻ⁿ δ`. -/
theorem exists_metricDistributionalDirac_metricFundamentalSolution_ne (hn : 0 < n) :
    ∃ Gt : Matrix (Fin n) (Fin n) ℝ, Gt.PosDef ∧
      metricDistributionalDirac Gt (cliffordOfFun (metricFundamentalSolution Gt)) ≠
        cliffordDelta n := by
  refine ⟨(4 : ℝ) • 1, posDef_four_smul_one, fun h => ?_⟩
  rw [metricDistributionalDirac_cliffordOfFun_metricFundamentalSolution hn posDef_four_smul_one,
    sqrt_det_four_smul_one] at h
  have h1 := congrArg (fun T => T (originBumpTest n)) h
  simp only [_root_.smul_apply, cliffordDelta_apply, originBumpTest_zero, one_smul] at h1
  have h3 : (1 : ℝ) < 2 ^ n := one_lt_pow₀ (by norm_num) hn.ne'
  exact euclideanCliffordCoordinateEquiv_one_ne_zero
    (eq_zero_of_smul_eq_self (by rw [Ne, inv_eq_one]; exact h3.ne') h1)

/-- **The printed `Δ_g F_g = δ` fails** [BDKD07b, §2], `n ≥ 3`: for `G̃ = 4·1`,
`∫ F_g Δ_g φ = 2⁻ⁿ φ(0)`. -/
theorem exists_integral_metricNewtonKernel_mul_metricLaplacian_ne (hn : 3 ≤ n) :
    ∃ Gt : Matrix (Fin n) (Fin n) ℝ, Gt.PosDef ∧ ∃ φ : EuclideanPoint n → ℝ, ContDiff ℝ ∞ φ ∧
      HasCompactSupport φ ∧ ∫ x, metricNewtonKernel Gt x * metricLaplacianReal Gt φ x ≠ φ 0 := by
  refine ⟨(4 : ℝ) • 1, posDef_four_smul_one, originBump n, (originBump n).contDiff,
    (originBump n).hasCompactSupport, ?_⟩
  rw [integral_metricNewtonKernel_mul_metricLaplacian hn posDef_four_smul_one
    (originBump n).contDiff (originBump n).hasCompactSupport, sqrt_det_four_smul_one,
    originBump_zero]
  have h3 : (1 : ℝ) < 2 ^ n := one_lt_pow₀ (by norm_num) (by omega)
  intro h
  rw [div_eq_one_iff_eq (by positivity)] at h
  linarith

/-- `e⁰ ē⁰ = g⁰⁰`. -/
theorem metricDualBasis_mul_cliffordConj {Gt : Matrix (Fin n) (Fin n) ℝ}
    (hG : Gt.PosDef) (k : Fin n) :
    metricDualBasis Gt k * cliffordConj (metricDualBasis Gt k) = algebraMap ℝ _ (Gt⁻¹ k k) := by
  rw [metricDualBasis, metricVector, cliffordConj_ι, mul_neg, ← metricVector,
    metricVector_mul_self hG, map_neg, neg_neg, metricSq, ← metricInner, metricInner_dual_dual hG]

theorem metricDualBasis_ne_zero {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef) (k : Fin n) :
    metricDualBasis Gt k ≠ 0 := by
  intro h
  have h2 := metricDualBasis_mul_cliffordConj hG k
  rw [h, zero_mul] at h2
  exact euclideanClifford_one_ne_zero (by
    have h00 : 0 < Gt⁻¹ k k := hG.inv.diag_pos
    have := congrArg (fun a => (Gt⁻¹ k k)⁻¹ • a) h2
    simp only [smul_zero, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ h00.ne',
      one_smul] at this
    exact this.symm)

/-- `ē₀e⁰ ≠ 0`. -/
theorem cliffordConj_metricBasis_mul_metricDualBasis_ne_zero
    {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef) :
    cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0 ≠ 0 := by
  intro h
  have h2 := congrArg (fun a => metricBasis Gt 0 * a) h
  simp only [← mul_assoc, cliffordConj_metricBasis_mul_self hG, mul_zero,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h2
  exact metricDualBasis_ne_zero hG 0
    ((smul_eq_zero.1 h2).resolve_left (hG.diag_pos (i := 0)).ne')

/-- **The printed `D_g C_g = ē₀e⁰δ` fails** [BDKD07b, §2]: for `G̃ = 4·1`,
`D_g C_g = 2^{−(m+1)} ē₀e⁰δ`. -/
theorem exists_metricDistributionalCauchyRiemann_metricCauchyKernel_ne :
    ∃ Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, Gt.PosDef ∧ ∃ φ : 𝓓(euclideanOpens (m + 1), ℝ),
      metricDistributionalCauchyRiemann Gt (cliffordOfFun (metricCauchyKernel Gt)) φ ≠
        φ 0 • euclideanCliffordCoordinateEquiv (m + 1)
          (cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0) := by
  refine ⟨(4 : ℝ) • 1, posDef_four_smul_one, originBumpTest (m + 1), fun h => ?_⟩
  rw [metricDistributionalCauchyRiemann_cliffordOfFun_metricCauchyKernel posDef_four_smul_one,
    sqrt_det_four_smul_one, originBumpTest_zero, mul_one, one_smul] at h
  have hne := cliffordConj_metricBasis_mul_metricDualBasis_ne_zero
    (posDef_four_smul_one (n := m + 1))
  have h3 : (1 : ℝ) < 2 ^ (m + 1) := one_lt_pow₀ (by norm_num) (by omega)
  exact hne ((euclideanCliffordCoordinateEquiv (m + 1)).injective
    ((eq_zero_of_smul_eq_self (by rw [Ne, inv_eq_one]; exact h3.ne') h).trans (map_zero _).symm))

end CliffordAnalysis

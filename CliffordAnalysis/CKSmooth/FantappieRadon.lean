/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.RadonOptimalCKExtension
public import ClassicalAnalysis.Calculus.ReinhardtDomains
public import CliffordAnalysis.CKSmooth.AxialUniquenessClifford
public import CliffordAnalysis.CKSmooth.MonogenicSystemExamples

/-!
# The generalized Radon transform of analytic functionals

[BDS84, §8, pp. 67–68]: for an analytic functional `T` on a compact set of `ℂⁿ` with values in the
complexified Clifford algebra `Aᶜ = ℂ ⊗ A`, the generalized Radon transform

`𝒫(T)(u) = ⟨T_ζ, P(u, ζ)⟩`, `P(u, ζ) = (1 − ⟨u, ζ⟩ − u₀ ζ)/((1 − ⟨u, ζ⟩)² + u₀² ∑ⱼ ζⱼ²)`
(`fantappieRadon`), `ζ = ∑ⱼ eⱼ ζⱼ`, `u = (u₀, u) ∈ ℝ^{n+1}`.

`Aᶜ` is taken in coordinates, `Finset (Fin n) → ℂ` (`ComplexCliffordCoordinates`), left
multiplication by `eⱼ` the complexified `cliffordCoordinateMulι` (`ccGenMul`), and an
`Aᶜ`-valued function is left monogenic when its real and imaginary parts are
(`ComplexCKMonogenicOn`). The functional acts on scalar germs: a left `Aᶜ`-linear functional
`T̃` on `Aᶜ`-valued germs is determined by `T φ = T̃(φ · 1)`, `T̃(∑_A φ_A e_A) = ∑_A e_A T φ_A`, so
`⟨T_ζ, P(u, ζ)⟩ = T(P_∅(u, ·)) + ∑ⱼ eⱼ T(Pⱼ(u, ·))` for the scalar and vector parts of `P`.

* `hasSum_fantappieTerm` — `𝒫(T)(u) = ∑ₖ ⟨T, (⟨u, ζ⟩ − u₀ ζ)ᵏ⟩` where the kernel radius
  `∑ⱼ |uⱼ| |ζⱼ| + |u₀| |ζ|` stays below `1` near the support;
* `fantappieTerm_eq_sum` — each term is a homogeneous polynomial `∑_{|β| = k} u^β b_β` in `u`,
  `b_β = fantappieTaylorCoeff T β`;
* `complexCKMonogenicOn_fantappieRadon`, `hasSum_fantappieTaylorCoeff` — **the forward half of
  [BDS84, Theorem 5]**: where the kernel has the bounds of `KernelBoundsAt`
  (`ClassicalAnalysis/Calculus/ReinhardtDomains.lean`), `𝒫(T)` is left monogenic and its multiple
  Taylor series `∑_β u^β b_β` converges absolutely to it. Each term is monogenic because
  `(⟨u, t⟩ − u₀ t)ᵏ` is, for real `t` (`smoothCKDirac_planeWavePoly_pow`), its coefficients in `t`
  then being monogenic (`MvPolynomial.funext_set`), and the term is these coefficients against the
  moments `T(ζ^α)`.
* `fantappieTerm_zero_fst` — on `x₀ = 0` the terms are `∑_{|α| = k} (|α|!/α!) x^α T(ζ^α)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex Finset MvPolynomial Filter Topology Metric Set
open scoped Nat ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ### The complexified Clifford algebra in coordinates -/

/-- **`Aᶜ = ℂ ⊗ A` in coordinates**: the complex coordinates on the basis `e_A`. -/
abbrev ComplexCliffordCoordinates (n : ℕ) := Finset (Fin n) → ℂ

/-- The real part, coordinatewise. -/
def ccRe (c : ComplexCliffordCoordinates n) : EuclideanCliffordCoordinates n := fun A => (c A).re

/-- The imaginary part, coordinatewise. -/
def ccIm (c : ComplexCliffordCoordinates n) : EuclideanCliffordCoordinates n := fun A => (c A).im

/-- **Left multiplication by `eⱼ` on `Aᶜ`**, the complexification of `cliffordCoordinateMulι j`. -/
def ccGenMul (j : Fin n) : ComplexCliffordCoordinates n →L[ℂ] ComplexCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap
    (Matrix.mulVecLin (Matrix.of fun B A => ((cliffordCoordinateMulι j (Pi.single A 1)) B : ℂ)))

theorem ccGenMul_apply (j : Fin n) (c : ComplexCliffordCoordinates n) (B : Finset (Fin n)) :
    ccGenMul j c B = ∑ A, ((cliffordCoordinateMulι j (Pi.single A 1)) B : ℂ) * c A := by
  simp [ccGenMul, Matrix.mulVec, dotProduct]

theorem coord_eq_sum_single (x : EuclideanCliffordCoordinates n) :
    x = ∑ A, x A • (Pi.single A 1 : EuclideanCliffordCoordinates n) := by
  ext B
  simp [Finset.sum_apply, Pi.single_apply]

theorem ccRe_ccGenMul (j : Fin n) (c : ComplexCliffordCoordinates n) :
    ccRe (ccGenMul j c) = cliffordCoordinateMulι j (ccRe c) := by
  ext B
  conv_rhs => rw [coord_eq_sum_single (ccRe c)]
  simp only [ccRe, ccGenMul_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul]
  exact Finset.sum_congr rfl fun A _ => mul_comm _ _

theorem ccIm_ccGenMul (j : Fin n) (c : ComplexCliffordCoordinates n) :
    ccIm (ccGenMul j c) = cliffordCoordinateMulι j (ccIm c) := by
  ext B
  conv_rhs => rw [coord_eq_sum_single (ccIm c)]
  simp only [ccIm, ccGenMul_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Complex.im_sum, Complex.im_ofReal_mul]
  exact Finset.sum_congr rfl fun A _ => mul_comm _ _

/-- `ccRe` as a continuous real-linear map. -/
def ccReCLM : ComplexCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
  ContinuousLinearMap.pi fun A => reCLM.comp (ContinuousLinearMap.proj A)

/-- `ccIm` as a continuous real-linear map. -/
def ccImCLM : ComplexCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
  ContinuousLinearMap.pi fun A => imCLM.comp (ContinuousLinearMap.proj A)

theorem ccReCLM_apply (c : ComplexCliffordCoordinates n) : ccReCLM c = ccRe c := rfl

theorem ccImCLM_apply (c : ComplexCliffordCoordinates n) : ccImCLM c = ccIm c := rfl

/-- **An `Aᶜ`-valued function is left monogenic** on `Ω` when its real and imaginary parts are. -/
def ComplexCKMonogenicOn (f : ℝ × EuclideanPoint n → ComplexCliffordCoordinates n)
    (Ω : Set (ℝ × EuclideanPoint n)) : Prop :=
  SmoothCKMonogenicOnNhd (fun p => (𝔈).symm (ccRe (f p))) Ω ∧
    SmoothCKMonogenicOnNhd (fun p => (𝔈).symm (ccIm (f p))) Ω

/-! ### The kernel and the transform -/

/-- The point `(x₀, x)` as `Fin (n + 1) → ℝ`. -/
def ckVec (p : ℝ × EuclideanPoint n) : Fin (n + 1) → ℝ := Fin.cons p.1 p.2

@[simp] theorem ckVec_zero (p : ℝ × EuclideanPoint n) : ckVec p 0 = p.1 := rfl

@[simp] theorem ckVec_succ (p : ℝ × EuclideanPoint n) (j : Fin n) : ckVec p j.succ = p.2 j := rfl

theorem planeWaveMonomial_eq_prod (p : ℝ × EuclideanPoint n) (β : Fin (n + 1) → ℕ) :
    planeWaveMonomial p β = ∏ i, ckVec p i ^ β i := by
  rw [Fin.prod_univ_succ, planeWaveMonomial]
  simp

/-- **The scalar part of the kernel**, `(1 − ⟨u, ζ⟩)/d`. -/
def radonKernelScalarC (p : ℝ × EuclideanPoint n) (ζ : Fin n → ℂ) : ℂ :=
  (1 - kernelInnerVal (ckVec p) ζ) / kernelDen (ckVec p) ζ

/-- **The `eⱼ`-part of the kernel**, `−u₀ ζⱼ/d`. -/
def radonKernelVectorC (p : ℝ × EuclideanPoint n) (j : Fin n) (ζ : Fin n → ℂ) : ℂ :=
  -(p.1 : ℂ) * ζ j / kernelDen (ckVec p) ζ

/-- **The generalized Radon transform** [BDS84, §8, p. 68]: `𝒫(T)(u) = ⟨T_ζ, P(u, ζ)⟩`. -/
def fantappieRadon (T : ((Fin n → ℂ) → ℂ) → ComplexCliffordCoordinates n)
    (p : ℝ × EuclideanPoint n) : ComplexCliffordCoordinates n :=
  T (radonKernelScalarC p) + ∑ j, ccGenMul j (T (radonKernelVectorC p j))

/-- **The `k`-th term** `⟨T, (⟨u, ζ⟩ − u₀ ζ)ᵏ⟩ = T(Sₖ(u, ·)) + ∑ⱼ eⱼ T(ζⱼ Vₖ(u, ·))`. -/
def fantappieTerm (T : ((Fin n → ℂ) → ℂ) → ComplexCliffordCoordinates n) (k : ℕ)
    (p : ℝ × EuclideanPoint n) : ComplexCliffordCoordinates n :=
  T (fun ζ => kernelEval (ckVec p) ζ (kernelScalar n k)) +
    ∑ j, ccGenMul j (T fun ζ => ζ j * kernelEval (ckVec p) ζ (kernelVector n k))

/-- **The multiple Taylor coefficients** `b_β` of `𝒫(T)`: `T` applied to the coefficient of
`u^β` in the kernel's term of degree `|β|`. -/
def fantappieTaylorCoeff (T : ((Fin n → ℂ) → ℂ) → ComplexCliffordCoordinates n)
    (β : Fin (n + 1) → ℕ) : ComplexCliffordCoordinates n :=
  T (fun ζ => aeval ζ ((kernelScalar n (∑ i, β i)).coeff (Finsupp.equivFunOnFinite.symm β))) +
    ∑ j, ccGenMul j (T fun ζ =>
      ζ j * aeval ζ ((kernelVector n (∑ i, β i)).coeff (Finsupp.equivFunOnFinite.symm β)))

/-- **The kernel is holomorphic in `ζ`** off the zeros of its denominator [BDS84, §8, p. 67]. -/
theorem differentiableAt_radonKernel (p : ℝ × EuclideanPoint n) {ζ : Fin n → ℂ}
    (hd : kernelDen (ckVec p) ζ ≠ 0) :
    DifferentiableAt ℂ (radonKernelScalarC p) ζ ∧
      ∀ j, DifferentiableAt ℂ (radonKernelVectorC p j) ζ := by
  have hD : DifferentiableAt ℂ (fun ζ => (kernelDen (ckVec p) ζ)⁻¹) ζ := by
    have : DifferentiableAt ℂ (fun ζ => kernelDen (ckVec p) ζ) ζ := by
      unfold kernelDen kernelInnerVal; fun_prop
    exact this.inv hd
  have hA : DifferentiableAt ℂ (fun ζ => kernelInnerVal (ckVec p) ζ) ζ := by
    unfold kernelInnerVal; fun_prop
  refine ⟨?_, fun j => ?_⟩
  · have h : radonKernelScalarC p =
        fun ζ => (1 - kernelInnerVal (ckVec p) ζ) * (kernelDen (ckVec p) ζ)⁻¹ :=
      funext fun _ => div_eq_mul_inv _ _
    rw [h]
    exact ((differentiableAt_const _).sub hA).mul hD
  · have h : radonKernelVectorC p j =
        fun ζ => -(p.1 : ℂ) * ζ j * (kernelDen (ckVec p) ζ)⁻¹ :=
      funext fun _ => div_eq_mul_inv _ _
    rw [h]
    exact ((differentiableAt_const _).mul (differentiableAt_apply j ζ)).mul hD

/-! ### Polynomials in `ζ` -/

theorem kernelEval_eq_sum (u : Fin (n + 1) → ℝ) (ζ : Fin n → ℂ) (P : KernelRing n) :
    kernelEval u ζ P = ∑ d ∈ P.support, aeval ζ (P.coeff d) * ∏ i, (u i : ℂ) ^ d i := by
  rw [kernelEval, kernelMapAt, eval_map, eval₂_eq']
  rfl

theorem differentiable_kernelEval (u : Fin (n + 1) → ℝ) (P : KernelRing n) :
    Differentiable ℂ fun ζ => kernelEval u ζ P := by
  simp_rw [kernelEval_eq_sum]
  exact Differentiable.fun_sum fun d _ => (differentiable_aeval _).mul_const _

/-- **A homogeneous kernel polynomial of degree `k`**, as a sum over the exponents of degree `k`. -/
theorem kernelEval_eq_sum_piAntidiag {k : ℕ} {P : KernelRing n} (hP : P.IsHomogeneous k)
    (u : Fin (n + 1) → ℝ) (ζ : Fin n → ℂ) :
    kernelEval u ζ P = ∑ β ∈ piAntidiag univ k,
      (∏ i, (u i : ℂ) ^ β i) * aeval ζ (P.coeff (Finsupp.equivFunOnFinite.symm β)) := by
  classical
  rw [kernelEval_eq_sum]
  set e : (Fin (n + 1) → ℕ) ≃ (Fin (n + 1) →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  have hsub : P.support ⊆ (piAntidiag univ k).map e.toEmbedding := by
    intro d hd
    rw [Finset.mem_map]
    refine ⟨e.symm d, ?_, by simp⟩
    rw [mem_piAntidiag]
    refine ⟨?_, fun i _ => mem_univ i⟩
    have := hP (mem_support_iff.1 hd)
    rw [← this, Finsupp.weight_apply]
    simp [Finsupp.sum_fintype, e]
  rw [Finset.sum_subset hsub fun d _ hd => by rw [notMem_support_iff.1 hd]; simp,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp [e, mul_comm]

/-! ### The series of the terms -/

variable {S : Set (Fin n → ℂ)} {T : ((Fin n → ℂ) → ℂ) → ComplexCliffordCoordinates n}

theorem differentiable_kernelInnerVal (u : Fin (n + 1) → ℝ) :
    Differentiable ℂ fun ζ => kernelInnerVal u ζ := by
  unfold kernelInnerVal; fun_prop

theorem differentiable_kernelDen (u : Fin (n + 1) → ℝ) :
    Differentiable ℂ fun ζ => kernelDen u ζ := by
  unfold kernelDen kernelInnerVal; fun_prop

/-- **The transform is the series of its terms** where the kernel radius stays below `q < 1` on
an `ε`-neighbourhood of `S`. -/
theorem hasSum_fantappieTerm (hT : IsAnalyticFunctional S T) {p : ℝ × EuclideanPoint n}
    {ε q : ℝ} (hε : 0 < ε) (hq : q < 1)
    (hρ : ∀ ζ ∈ thickening ε S, kernelRadius (ckVec p) ζ ≤ q) :
    HasSum (fun k => fantappieTerm T k p) (fantappieRadon T p) := by
  set u := ckVec p with hu
  have hser : ∀ ζ ∈ thickening ε S, kernelDen u ζ ≠ 0 ∧
      HasSum (fun k => kernelEval u ζ (kernelScalar n k)) (radonKernelScalarC p ζ) ∧
      ∀ j, HasSum (fun k => ζ j * kernelEval u ζ (kernelVector n k))
        (radonKernelVectorC p j ζ) := by
    intro ζ hζ
    obtain ⟨hd, hS, hV⟩ := hasSum_kernelEval ((hρ ζ hζ).trans_lt hq)
    refine ⟨hd, hS, fun j => ?_⟩
    convert hV.mul_left (ζ j) using 1
    simp only [radonKernelVectorC, hu, ckVec_zero]
    ring
  have hq' : 0 ≤ max q 0 := le_max_right _ _
  have hq1 : max q 0 < 1 := max_lt hq one_pos
  have hbS : ∀ k, ∀ ζ ∈ thickening ε S, ‖kernelEval u ζ (kernelScalar n k)‖ ≤ max q 0 ^ k :=
    fun k ζ hζ => (norm_kernelEval_le u ζ k).1.trans (pow_le_pow_left₀ (kernelRadius_nonneg u ζ)
      ((hρ ζ hζ).trans (le_max_left _ _)) k)
  have hbV : ∀ j k, ∀ ζ ∈ thickening ε S,
      ‖ζ j * kernelEval u ζ (kernelVector n k)‖ ≤ max q 0 ^ k := fun j k ζ hζ => by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (norm_le_cNormTwo ζ j) (norm_nonneg _)).trans
      ((norm_kernelEval_le u ζ k).2.1.trans (pow_le_pow_left₀ (kernelRadius_nonneg u ζ)
        ((hρ ζ hζ).trans (le_max_left _ _)) k))
  have hdD : DifferentiableOn ℂ (fun ζ => kernelDen u ζ) (thickening ε S) :=
    (differentiable_kernelDen u).differentiableOn
  have hnz : ∀ ζ ∈ thickening ε S, kernelDen u ζ ≠ 0 := fun ζ hζ => (hser ζ hζ).1
  have hP0 : DifferentiableOn ℂ (radonKernelScalarC p) (thickening ε S) := by
    have hnum : DifferentiableOn ℂ (fun ζ => 1 - kernelInnerVal u ζ) (thickening ε S) :=
      ((differentiable_const 1).sub (differentiable_kernelInnerVal u)).differentiableOn
    exact (hnum.mul (hdD.inv hnz)).congr fun ζ _ => div_eq_mul_inv _ _
  have hPj : ∀ j, DifferentiableOn ℂ (radonKernelVectorC p j) (thickening ε S) := fun j => by
    have hnum : DifferentiableOn ℂ (fun ζ : Fin n → ℂ => -(p.1 : ℂ) * ζ j) (thickening ε S) :=
      ((differentiable_const _).mul (differentiable_apply j)).differentiableOn
    exact (hnum.mul (hdD.inv hnz)).congr fun ζ _ => div_eq_mul_inv _ _
  have h1 := hT.hasSum hε (fun k => (differentiable_kernelEval u _).differentiableOn) hP0
    (summable_geometric_of_lt_one hq' hq1) hbS fun ζ hζ => (hser ζ hζ).2.1
  have h2 : ∀ j, HasSum (fun k => T fun ζ => ζ j * kernelEval u ζ (kernelVector n k))
      (T (radonKernelVectorC p j)) := fun j =>
    hT.hasSum hε (fun k => ((differentiable_apply j).mul
      (differentiable_kernelEval u _)).differentiableOn) (hPj j)
      (summable_geometric_of_lt_one hq' hq1) (hbV j) fun ζ hζ => (hser ζ hζ).2.2 j
  exact h1.add (hasSum_sum fun j _ => (ccGenMul j).hasSum (h2 j))

theorem complex_ofReal_smul_cc (r : ℝ) (c : ComplexCliffordCoordinates n) :
    (r : ℂ) • c = r • c := by
  ext A; simp

/-- **Each term is a homogeneous polynomial in `u`**: `∑_{|β| = k} u^β b_β`. -/
theorem fantappieTerm_eq_sum (hT : IsAnalyticFunctional S T) (k : ℕ) (p : ℝ × EuclideanPoint n) :
    fantappieTerm T k p =
      ∑ β ∈ piAntidiag univ k, planeWaveMonomial p β • fantappieTaylorCoeff T β := by
  have hS := isHomogeneous_kernel n k
  have h1 : (fun ζ => kernelEval (ckVec p) ζ (kernelScalar n k)) = fun ζ =>
      ∑ β ∈ piAntidiag univ k, ((∏ i, ckVec p i ^ β i : ℝ) : ℂ) *
        aeval ζ ((kernelScalar n k).coeff (Finsupp.equivFunOnFinite.symm β)) := funext fun ζ => by
    rw [kernelEval_eq_sum_piAntidiag hS.1]; push_cast; rfl
  have h2 : ∀ j, (fun ζ => ζ j * kernelEval (ckVec p) ζ (kernelVector n k)) = fun ζ =>
      ∑ β ∈ piAntidiag univ k, ((∏ i, ckVec p i ^ β i : ℝ) : ℂ) *
        (ζ j * aeval ζ ((kernelVector n k).coeff (Finsupp.equivFunOnFinite.symm β))) :=
    fun j => funext fun ζ => by
      rw [kernelEval_eq_sum_piAntidiag hS.2, Finset.mul_sum]
      push_cast
      exact Finset.sum_congr rfl fun β _ => by ring
  have hlin : ∀ g : (Fin (n + 1) → ℕ) → (Fin n → ℂ) → ℂ, (∀ β, Differentiable ℂ (g β)) →
      T (fun ζ => ∑ β ∈ piAntidiag univ k, ((∏ i, ckVec p i ^ β i : ℝ) : ℂ) * g β ζ) =
        ∑ β ∈ piAntidiag univ k, (∏ i, ckVec p i ^ β i) • T (g β) := fun g hg => by
    have h := hT.map_sum one_pos (piAntidiag univ k)
      (g := fun β ζ => ((∏ i, ckVec p i ^ β i : ℝ) : ℂ) * g β ζ)
      fun β _ => ((differentiable_const _).mul (hg β)).differentiableOn
    rw [h]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hT.map_const_mul one_pos (hg β).differentiableOn, complex_ofReal_smul_cc]
  have hA : T (fun ζ => kernelEval (ckVec p) ζ (kernelScalar n k)) =
      ∑ β ∈ piAntidiag univ k, (∏ i, ckVec p i ^ β i) •
        T (fun ζ => aeval ζ ((kernelScalar n k).coeff (Finsupp.equivFunOnFinite.symm β))) := by
    rw [h1]; exact hlin _ fun β => differentiable_aeval _
  have hB : ∀ j, T (fun ζ => ζ j * kernelEval (ckVec p) ζ (kernelVector n k)) =
      ∑ β ∈ piAntidiag univ k, (∏ i, ckVec p i ^ β i) •
        T (fun ζ => ζ j * aeval ζ ((kernelVector n k).coeff (Finsupp.equivFunOnFinite.symm β))) :=
    fun j => by rw [h2 j]; exact hlin _ fun β => (differentiable_apply _).mul (differentiable_aeval _)
  have hB' : (∑ j, ccGenMul j (T fun ζ => ζ j * kernelEval (ckVec p) ζ (kernelVector n k))) =
      ∑ j, ccGenMul j (∑ β ∈ piAntidiag univ k, (∏ i, ckVec p i ^ β i) •
        T (fun ζ => ζ j * aeval ζ ((kernelVector n k).coeff (Finsupp.equivFunOnFinite.symm β)))) :=
    Finset.sum_congr rfl fun j _ => by rw [hB j]
  rw [fantappieTerm, hA, hB']
  have hR : ∑ β ∈ piAntidiag univ k, planeWaveMonomial p β • fantappieTaylorCoeff T β =
      ∑ β ∈ piAntidiag univ k, (∏ i, ckVec p i ^ β i) •
        ((T fun ζ => aeval ζ ((kernelScalar n k).coeff (Finsupp.equivFunOnFinite.symm β))) +
          ∑ j, ccGenMul j (T fun ζ =>
            ζ j * aeval ζ ((kernelVector n k).coeff (Finsupp.equivFunOnFinite.symm β)))) := by
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [fantappieTaylorCoeff, (mem_piAntidiag.1 hβ).1, planeWaveMonomial_eq_prod]
  rw [hR]
  simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, map_sum,
    ContinuousLinearMap.map_smul_of_tower]
  rw [Finset.sum_comm (s := piAntidiag univ k)]

/-- **The Taylor coefficients are bounded by the kernel's majorants**:
`|b_β| ≤ C M_{|β|, β}` with one constant `C`. -/
theorem exists_norm_fantappieTaylorCoeff_le (hT : IsAnalyticFunctional S T) {ε : ℝ}
    (hε : 0 < ε) {M : ℕ → MvPolynomial (Fin (n + 1)) ℝ}
    (hM : ∀ k, ∀ ζ ∈ thickening ε S, PolyMajorizes (kernelMapAt ζ (kernelScalar n k)) (M k) ∧
      ∀ j, PolyMajorizes (C (ζ j) * kernelMapAt ζ (kernelVector n k)) (M k)) :
    ∃ C₀, 0 ≤ C₀ ∧ ∀ β, ‖fantappieTaylorCoeff T β‖ ≤
      C₀ * (M (∑ i, β i)).coeff (Finsupp.equivFunOnFinite.symm β) := by
  obtain ⟨K, -, hKS, C, hC, hTb⟩ := hT.bound ε hε
  refine ⟨C * (1 + ∑ j, ‖ccGenMul (n := n) j‖), by positivity, fun β => ?_⟩
  set k := ∑ i, β i
  set d := Finsupp.equivFunOnFinite.symm β
  set m := (M k).coeff d
  have hA : ‖T fun ζ => aeval ζ ((kernelScalar n k).coeff d)‖ ≤ C * m :=
    hTb _ (differentiable_aeval _).differentiableOn m fun ζ hζ => by
      have := (hM k ζ (hKS hζ)).1 d
      rwa [coeff_kernelMapAt] at this
  have hB : ∀ j, ‖T fun ζ => ζ j * aeval ζ ((kernelVector n k).coeff d)‖ ≤ C * m := fun j =>
    hTb _ ((differentiable_apply j).mul (differentiable_aeval _)).differentiableOn m
      fun ζ hζ => by
        have := (hM k ζ (hKS hζ)).2 j d
        rwa [coeff_C_mul, coeff_kernelMapAt] at this
  calc ‖fantappieTaylorCoeff T β‖
      ≤ ‖T fun ζ => aeval ζ ((kernelScalar n k).coeff d)‖ +
          ∑ j, ‖ccGenMul j‖ * ‖T fun ζ => ζ j * aeval ζ ((kernelVector n k).coeff d)‖ := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => (ccGenMul j).le_opNorm _)))
    _ ≤ C * m + ∑ j, ‖ccGenMul (n := n) j‖ * (C * m) :=
        add_le_add hA (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hB j)
          (norm_nonneg _))
    _ = C * (1 + ∑ j, ‖ccGenMul (n := n) j‖) * m := by rw [← Finset.sum_mul]; ring

/-- **The multiple Taylor series converges absolutely**, near a point where the kernel has the
bounds of `KernelBoundsAt`: for `|vᵢ| ≤ Uᵢ`, `∑_{|β| = k} |v^β b_β| ≤ C M_k(U)`. -/
theorem sum_norm_fantappieTaylorCoeff_le (hT : IsAnalyticFunctional S T) (hSne : S.Nonempty)
    {ε : ℝ} (hε : 0 < ε) {M : ℕ → MvPolynomial (Fin (n + 1)) ℝ}
    (hM : ∀ k, ∀ ζ ∈ thickening ε S, PolyMajorizes (kernelMapAt ζ (kernelScalar n k)) (M k) ∧
      ∀ j, PolyMajorizes (C (ζ j) * kernelMapAt ζ (kernelVector n k)) (M k)) :
    ∃ C₀, 0 ≤ C₀ ∧ ∀ (U : Fin (n + 1) → ℝ) (v : ℝ × EuclideanPoint n),
      (∀ i, |ckVec v i| ≤ U i) → ∀ k, ∑ β ∈ piAntidiag univ k,
        ‖planeWaveMonomial v β • fantappieTaylorCoeff T β‖ ≤ C₀ * eval U (M k) := by
  obtain ⟨C₀, hC₀, hb⟩ := exists_norm_fantappieTaylorCoeff_le hT hε hM
  obtain ⟨ζ₀, hζ₀⟩ := hSne
  have hnn : ∀ k d, 0 ≤ (M k).coeff d := fun k d =>
    ((hM k ζ₀ (self_subset_thickening hε S hζ₀)).1).coeff_nonneg d
  refine ⟨C₀, hC₀, fun U v hv k => ?_⟩
  have hU : ∀ i, 0 ≤ U i := fun i => (abs_nonneg _).trans (hv i)
  set e : (Fin (n + 1) → ℕ) ≃ (Fin (n + 1) →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  calc ∑ β ∈ piAntidiag univ k, ‖planeWaveMonomial v β • fantappieTaylorCoeff T β‖
      ≤ ∑ β ∈ piAntidiag univ k, C₀ * ((M k).coeff (e β) * ∏ i, U i ^ (e β) i) := by
        refine Finset.sum_le_sum fun β hβ => ?_
        have hk : ∑ i, β i = k := (mem_piAntidiag.1 hβ).1
        rw [norm_smul, planeWaveMonomial_eq_prod, Real.norm_eq_abs, Finset.abs_prod]
        have h1 : ∏ i, |ckVec v i ^ β i| ≤ ∏ i, U i ^ (e β) i :=
          Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hv i) _
        have h2 := hb β
        rw [hk] at h2
        calc (∏ i, |ckVec v i ^ β i|) * ‖fantappieTaylorCoeff T β‖
            ≤ (∏ i, U i ^ (e β) i) * (C₀ * (M k).coeff (e β)) :=
              mul_le_mul h1 h2 (norm_nonneg _)
                (Finset.prod_nonneg fun i _ => pow_nonneg (hU i) _)
          _ = C₀ * ((M k).coeff (e β) * ∏ i, U i ^ (e β) i) := by ring
    _ = C₀ * ∑ d ∈ (piAntidiag univ k).map e.toEmbedding, (M k).coeff d * ∏ i, U i ^ d i := by
        rw [Finset.mul_sum, Finset.sum_map]; rfl
    _ ≤ C₀ * eval U (M k) :=
        mul_le_mul_of_nonneg_left (sum_coeff_mul_prod_le_eval (hnn k) hU _) hC₀

/-- **[BDS84, Theorem 5], the absolute convergence**: where the kernel has the bounds of
`KernelBoundsAt`, the multiple Taylor series `∑_β u^β b_β` of `𝒫(T)` converges absolutely, to
`𝒫(T)(u)`. -/
theorem hasSum_fantappieTaylorCoeff (hT : IsAnalyticFunctional S T) (hSne : S.Nonempty)
    {p : ℝ × EuclideanPoint n} (hp : KernelBoundsAt S (ckVec p)) :
    Summable (fun β => ‖planeWaveMonomial p β • fantappieTaylorCoeff T β‖) ∧
      HasSum (fun β => planeWaveMonomial p β • fantappieTaylorCoeff T β)
        (fantappieRadon T p) := by
  obtain ⟨ε, hε, ⟨q, hq, hρ⟩, U, hU, M, hM, hMs⟩ := hp
  obtain ⟨C₀, hC₀, hbd⟩ := sum_norm_fantappieTaylorCoeff_le hT hSne hε hM
  have hfib := hbd U p fun i => (hU i).le
  set F : (Fin (n + 1) → ℕ) → ComplexCliffordCoordinates n :=
    fun β => planeWaveMonomial p β • fantappieTaylorCoeff T β
  set e := piAntidiagSigmaEquiv (n + 1)
  have hsF : Summable fun β => ‖F β‖ := by
    rw [← e.summable_iff]
    refine (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).2 ⟨fun k => Summable.of_finite, ?_⟩
    refine ((hMs.mul_left C₀).of_nonneg_of_le (fun k => tsum_nonneg fun _ => norm_nonneg _)
      fun k => ?_)
    exact (Finset.tsum_subtype (piAntidiag univ k) fun β => ‖F β‖).trans_le (hfib k)
  refine ⟨hsF, ?_⟩
  have hS := hsF.of_norm.hasSum
  have hsig := (e.hasSum_iff.2 hS).sigma fun k => hasSum_fintype _
  have hg : HasSum (fun k => fantappieTerm T k p) (∑' β, F β) := by
    refine hsig.congr_fun fun k => ?_
    rw [fantappieTerm_eq_sum hT, ← Finset.sum_coe_sort]
    rfl
  rw [hg.unique (hasSum_fantappieTerm hT hε hq hρ)] at hS
  exact hS

/-! ### Monogenicity of the terms -/

/-- `u` substituted in the coefficients: a real polynomial in `ζ`. -/
def kernelAtU (v : Fin (n + 1) → ℝ) : KernelRing n →+* MvPolynomial (Fin n) ℝ :=
  MvPolynomial.eval₂Hom (RingHom.id _) fun i => MvPolynomial.C (v i)

theorem kernelEval_eq_aeval (v : Fin (n + 1) → ℝ) (ζ : Fin n → ℂ) (P : KernelRing n) :
    kernelEval v ζ P = aeval ζ (kernelAtU v P) := by
  have h : ((eval fun i => (v i : ℂ)).comp (kernelMapAt ζ) : KernelRing n →+* ℂ) =
      (aeval ζ).toRingHom.comp (kernelAtU v) :=
    MvPolynomial.ringHom_ext (fun r => by
        simp only [RingHom.comp_apply, kernelMapAt, kernelAtU, map_C, eval_C, coe_eval₂Hom,
          eval₂_C, RingHom.id_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe])
      fun i => by simp [kernelMapAt, kernelAtU]
  exact congrArg (fun F : KernelRing n →+* ℂ => F P) h

theorem coeff_kernelAtU (v : Fin (n + 1) → ℝ) (P : KernelRing n) (α : Fin n →₀ ℕ) :
    (kernelAtU v P).coeff α = ∑ d ∈ P.support, (∏ i, v i ^ d i) * (P.coeff d).coeff α := by
  rw [kernelAtU, coe_eval₂Hom, eval₂_eq', coeff_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [RingHom.id_apply, show (∏ i, (C (v i) : MvPolynomial (Fin n) ℝ) ^ d i) =
      C (∏ i, v i ^ d i) by simp [map_prod, map_pow], mul_comm (P.coeff d), coeff_C_mul]

/-- The exponents `α` in `ζ` that occur in `P` for some `u`. -/
def kernelZetaSupport (P : KernelRing n) : Finset (Fin n →₀ ℕ) :=
  P.support.biUnion fun d => (P.coeff d).support

theorem support_kernelAtU_subset (v : Fin (n + 1) → ℝ) (P : KernelRing n) :
    (kernelAtU v P).support ⊆ kernelZetaSupport P := by
  intro α hα
  rw [mem_support_iff, coeff_kernelAtU] at hα
  obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
  exact Finset.mem_biUnion.2 ⟨d, hd, mem_support_iff.2 fun h => hne (by rw [h, mul_zero])⟩

/-- The `ζ`-exponents of the `k`-th kernel term. -/
def kernelAlphaSet (k : ℕ) : Finset (Fin n →₀ ℕ) :=
  kernelZetaSupport (kernelScalar n k) ∪
    univ.biUnion fun j : Fin n => kernelZetaSupport (C (X j) * kernelVector n k)

/-- **The Clifford polynomials `W_{k,α}`**: the coefficient of `ζ^α` in `(⟨u, ζ⟩ − u₀ ζ)ᵏ`,
a paravector-valued polynomial in `u`. -/
def kernelCliffordCoeff (k : ℕ) (α : Fin n →₀ ℕ) (p : ℝ × EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  (kernelAtU (ckVec p) (kernelScalar n k)).coeff α • (1 : EuclideanCliffordAlgebra n) +
    ∑ j : Fin n, (kernelAtU (ckVec p) (C (X j) * kernelVector n k)).coeff α •
      ιₙ (standardBasisVector j)

theorem contDiff_ckVec_apply (i : Fin (n + 1)) :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanPoint n => ckVec p i := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp only [ckVec_zero]; exact contDiff_fst
  · simp only [ckVec_succ]
    exact (ContinuousLinearMap.proj j : EuclideanPoint n →L[ℝ] ℝ).contDiff.comp contDiff_snd

theorem contDiff_coeff_kernelAtU (P : KernelRing n) (α : Fin n →₀ ℕ) :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanPoint n => (kernelAtU (ckVec p) P).coeff α := by
  simp_rw [coeff_kernelAtU]
  exact ContDiff.sum fun d _ => (contDiff_prod fun i _ =>
    (contDiff_ckVec_apply i).pow _).mul contDiff_const

theorem contDiff_kernelCliffordCoeff (k : ℕ) (α : Fin n →₀ ℕ) :
    ContDiff ℝ ∞ (ckCoordinates (kernelCliffordCoeff k α)) := by
  have h : ckCoordinates (kernelCliffordCoeff k α) = fun p =>
      (kernelAtU (ckVec p) (kernelScalar n k)).coeff α • 𝔈 (1 : EuclideanCliffordAlgebra n) +
        ∑ j : Fin n, (kernelAtU (ckVec p) (C (X j) * kernelVector n k)).coeff α •
          𝔈 (ιₙ (standardBasisVector j)) := by
    funext p
    simp [ckCoordinates, kernelCliffordCoeff, map_sum]
  rw [h]
  exact ((contDiff_coeff_kernelAtU _ α).smul contDiff_const).add
    (ContDiff.sum fun j _ => (contDiff_coeff_kernelAtU _ α).smul contDiff_const)

/-- The real value of a kernel polynomial at `(u, t)`, `t ∈ ℝⁿ`. -/
def kernelRealEval (v : Fin (n + 1) → ℝ) (t : Fin n → ℝ) : KernelRing n →+* ℝ :=
  (MvPolynomial.eval t).comp (kernelAtU v)

/-- **The real kernel**: `(⟨u, t⟩ − u₀ t)ᵏ = Sₖ(u, t) + Vₖ(u, t) t` for real `t`. -/
theorem planeWavePoly_pow_eq (p : ℝ × EuclideanPoint n) (t : Fin n → ℝ) (k : ℕ) :
    planeWavePoly ((euclideanSpaceEquiv n).symm t) p ^ k =
      kernelRealEval (ckVec p) t (kernelScalar n k) • (1 : EuclideanCliffordAlgebra n) +
        kernelRealEval (ckVec p) t (kernelVector n k) • ιₙ t := by
  have hP : planeWavePoly ((euclideanSpaceEquiv n).symm t) p =
      (∑ j, p.2 j * t j) • (1 : EuclideanCliffordAlgebra n) - p.1 • ιₙ t := by
    simp only [planeWavePoly, ContinuousLinearEquiv.apply_symm_apply]
  have hι : ιₙ t * ιₙ t = -(∑ j, t j ^ 2) • (1 : EuclideanCliffordAlgebra n) := by
    rw [CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_apply, euclideanNormSq,
      Algebra.algebraMap_eq_smul_one]
  have hI : kernelRealEval (ckVec p) t (kernelInner n) = ∑ j, p.2 j * t j := by
    simp [kernelRealEval, kernelAtU, kernelInner]
  have hQ : kernelRealEval (ckVec p) t (kernelSq n) = ∑ j, t j ^ 2 := by
    simp [kernelRealEval, kernelAtU, kernelSq]
  have hX : kernelRealEval (ckVec p) t (X 0) = p.1 := by
    simp [kernelRealEval, kernelAtU]
  induction k with
  | zero => simp [kernelScalar_zero, kernelVector_zero]
  | succ k ih =>
    rw [pow_succ, ih, hP, kernelScalar_succ, kernelVector_succ]
    simp only [map_add, map_sub, map_mul, hI, hQ, hX]
    set a := ∑ j, p.2 j * t j
    set s := kernelRealEval (ckVec p) t (kernelScalar n k)
    set w := kernelRealEval (ckVec p) t (kernelVector n k)
    simp only [add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hι]
    module

theorem sum_coeff_kernelAtU_mul_prod (v : Fin (n + 1) → ℝ) (P : KernelRing n)
    {A : Finset (Fin n →₀ ℕ)} (hA : kernelZetaSupport P ⊆ A) (t : Fin n → ℝ) :
    ∑ α ∈ A, (∏ j, t j ^ α j) * (kernelAtU v P).coeff α = kernelRealEval v t P := by
  rw [kernelRealEval, RingHom.comp_apply, eval_eq']
  refine (Finset.sum_subset ((support_kernelAtU_subset v P).trans hA) fun α _ hα => ?_).symm.trans
    (Finset.sum_congr rfl fun α _ => mul_comm _ _)
  simp [notMem_support_iff.1 hα]

/-- **The coefficients of the real kernel in `t`**:
`∑_α t^α W_{k,α}(u) = (⟨u, t⟩ − u₀ t)ᵏ`. -/
theorem sum_kernelCliffordCoeff (k : ℕ) (p : ℝ × EuclideanPoint n) (t : Fin n → ℝ) :
    ∑ α ∈ kernelAlphaSet k, (∏ j, t j ^ α j) • kernelCliffordCoeff k α p =
      planeWavePoly ((euclideanSpaceEquiv n).symm t) p ^ k := by
  have hS : kernelZetaSupport (kernelScalar n k) ⊆ kernelAlphaSet (n := n) k :=
    Finset.subset_union_left
  have hV : ∀ j : Fin n, kernelZetaSupport (C (X j) * kernelVector n k) ⊆ kernelAlphaSet k :=
    fun j => (Finset.subset_biUnion_of_mem
      (fun j : Fin n => kernelZetaSupport (C (X j) * kernelVector n k)) (mem_univ j)).trans
      Finset.subset_union_right
  simp only [kernelCliffordCoeff, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm (s := kernelAlphaSet k)]
  simp only [← Finset.sum_smul, sum_coeff_kernelAtU_mul_prod _ _ hS,
    sum_coeff_kernelAtU_mul_prod _ _ (hV _), planeWavePoly_pow_eq]
  congr 1
  rw [ι_eq_sum_smul_generator t, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, map_mul]
  congr 1
  simp [kernelRealEval, kernelAtU, mul_comm]

/-- **`W_{k,α}` is monogenic**: `(⟨u, t⟩ − u₀ t)ᵏ` is, for every real `t ≠ 0`
(`smoothCKDirac_planeWavePoly_pow`), so its coefficients in `t` are. -/
theorem smoothCKMonogenicAt_kernelCliffordCoeff (hn : n ≠ 0) (k : ℕ) (α : Fin n →₀ ℕ)
    (p : ℝ × EuclideanPoint n) : SmoothCKMonogenicAt (kernelCliffordCoeff k α) p := by
  classical
  have hcd : ∀ β : Fin n →₀ ℕ, ContDiff ℝ ∞ (ckCoordinates (kernelCliffordCoeff k β)) :=
    contDiff_kernelCliffordCoeff (n := n) k
  refine ⟨(hcd α).contDiffAt, ?_⟩
  set d : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n :=
    fun β => smoothCKDirac (kernelCliffordCoeff k β) p
  -- `∑_β t^β d_β = 0` for every `t` with nonzero coordinates
  have hzero : ∀ t : Fin n → ℝ, (∀ j, t j ≠ 0) →
      ∑ β ∈ kernelAlphaSet k, (∏ j, t j ^ β j) • d β = 0 := fun t ht => by
    have ht' : (euclideanSpaceEquiv n).symm t ≠ 0 := fun h => by
      have h1 := congrArg (euclideanSpaceEquiv n) h
      rw [ContinuousLinearEquiv.apply_symm_apply, map_zero] at h1
      exact ht ⟨0, Nat.pos_of_ne_zero hn⟩ (congrFun h1 _)
    have h := smoothCKDirac_sum_mul_const (kernelAlphaSet k)
      (G := fun β => kernelCliffordCoeff k β) (fun β => (∏ j, t j ^ β j) • (1 : _)) (p := p)
      fun β _ => ((hcd β).differentiable (by simp)).differentiableAt
    have hf : (fun q => ∑ β ∈ kernelAlphaSet k, kernelCliffordCoeff k β q *
        ((∏ j, t j ^ β j) • (1 : EuclideanCliffordAlgebra n))) =
        fun q => planeWavePoly ((euclideanSpaceEquiv n).symm t) q ^ k := by
      funext q
      rw [← sum_kernelCliffordCoeff]
      exact Finset.sum_congr rfl fun β _ => by rw [mul_smul_comm, mul_one]
    rw [hf, smoothCKDirac_planeWavePoly_pow ht'] at h
    calc ∑ β ∈ kernelAlphaSet k, (∏ j, t j ^ β j) • d β
        = ∑ β ∈ kernelAlphaSet k, smoothCKDirac (kernelCliffordCoeff k β) p *
            ((∏ j, t j ^ β j) • (1 : EuclideanCliffordAlgebra n)) :=
          Finset.sum_congr rfl fun β _ => by rw [mul_smul_comm, mul_one]
      _ = 0 := h.symm
  -- the coefficients of a polynomial vanishing on a box with infinite sides
  have hd : ∀ B : Finset (Fin n), (𝔈 (d α)) B = 0 := fun B => by
    set Q : MvPolynomial (Fin n) ℝ := ∑ β ∈ kernelAlphaSet k, monomial β ((𝔈 (d β)) B)
    have hQ : Q = 0 := by
      refine MvPolynomial.funext_set (fun _ => {x : ℝ | x ≠ 0})
        (fun _ => (Set.finite_singleton (0 : ℝ)).infinite_compl) fun t ht => ?_
      have ht' : ∀ j, t j ≠ 0 := fun j => ht j (mem_univ j)
      have := congrArg (fun a => (𝔈 a) B) (hzero t ht')
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        map_zero, Pi.zero_apply] at this
      simp only [Q, map_sum, eval_monomial, map_zero]
      rw [← this]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), mul_comm]
    by_cases hα : α ∈ kernelAlphaSet k
    · have := congrArg (fun P : MvPolynomial (Fin n) ℝ => P.coeff α) hQ
      simp only [Q, coeff_sum, coeff_monomial, Finset.sum_ite_eq', hα, ite_true, AddMonoidAlgebra.coeff_zero] at this
      exact this
    · -- outside the support, `W_{k,α} = 0`
      have hW : kernelCliffordCoeff k α = fun _ => 0 := funext fun q => by
        have h1 : (kernelAtU (ckVec q) (kernelScalar n k)).coeff α = 0 :=
          notMem_support_iff.1 fun h => hα (Finset.subset_union_left
            (support_kernelAtU_subset _ _ h))
        have h2 : ∀ j : Fin n, (kernelAtU (ckVec q) (C (X j) * kernelVector n k)).coeff α = 0 :=
          fun j => notMem_support_iff.1 fun h => hα (Finset.subset_union_right
            (Finset.mem_biUnion.2 ⟨j, mem_univ j, support_kernelAtU_subset _ _ h⟩))
        simp only [kernelCliffordCoeff, h1, h2, zero_smul, Finset.sum_const_zero, add_zero]
      have hz : smoothDirac (fun _ : EuclideanPoint n => (0 : EuclideanCliffordAlgebra n)) p.2 = 0 :=
        congrFun (smoothDirac_zero (n := n)) p.2
      simp [d, hW, smoothCKDirac, smoothCKTimeDerivative, smoothCKSpatialDirac, hz]
  exact (𝔈).injective (funext fun B => by rw [hd B, map_zero]; rfl)

/-! ### The transform is monogenic -/

theorem symm_cliffordCoordinateMulι (j : Fin n) (x : EuclideanCliffordCoordinates n) :
    (𝔈).symm (cliffordCoordinateMulι j x) = ιₙ (standardBasisVector j) * (𝔈).symm x := by
  change (𝔈).symm (𝔈 (ιₙ (standardBasisVector j) * (𝔈).symm x)) = _
  exact LinearEquiv.symm_apply_apply _ _

/-- **A part of a term**: for a real-linear `L` intertwining `eⱼ`,
`L ⟨T, (⟨u, ζ⟩ − u₀ ζ)ᵏ⟩ = ∑_α W_{k,α}(u) L(T(ζ^α))`. -/
theorem fantappieTerm_part (hT : IsAnalyticFunctional S T)
    (L : ComplexCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n)
    (hL : ∀ j c, L (ccGenMul j c) = cliffordCoordinateMulι j (L c)) (k : ℕ)
    (p : ℝ × EuclideanPoint n) :
    (𝔈).symm (L (fantappieTerm T k p)) = ∑ α ∈ kernelAlphaSet k,
      kernelCliffordCoeff k α p * (𝔈).symm (L (T (cMonomial α))) := by
  set u := ckVec p with hu
  have hS : kernelZetaSupport (kernelScalar n k) ⊆ kernelAlphaSet (n := n) k :=
    Finset.subset_union_left
  have hV : ∀ j : Fin n, kernelZetaSupport (C (X j) * kernelVector n k) ⊆ kernelAlphaSet k :=
    fun j => (Finset.subset_biUnion_of_mem
      (fun j : Fin n => kernelZetaSupport (C (X j) * kernelVector n k)) (mem_univ j)).trans
      Finset.subset_union_right
  have h1 : (T fun ζ => kernelEval u ζ (kernelScalar n k)) = ∑ α ∈ kernelAlphaSet k,
      (((kernelAtU u (kernelScalar n k)).coeff α : ℝ) : ℂ) • T (cMonomial α) := by
    simp_rw [kernelEval_eq_aeval]
    exact hT.aeval_eq_sum _ ((support_kernelAtU_subset u _).trans hS)
  have h2 : ∀ j, (T fun ζ => ζ j * kernelEval u ζ (kernelVector n k)) = ∑ α ∈ kernelAlphaSet k,
      (((kernelAtU u (C (X j) * kernelVector n k)).coeff α : ℝ) : ℂ) • T (cMonomial α) :=
    fun j => by
      have hf : (fun ζ : Fin n → ℂ => ζ j * kernelEval u ζ (kernelVector n k)) =
          fun ζ => aeval ζ (kernelAtU u (C (X j) * kernelVector n k)) := funext fun ζ => by
        rw [kernelEval_eq_aeval, map_mul, map_mul]
        simp only [kernelAtU, coe_eval₂Hom, eval₂_C, RingHom.id_apply, aeval_X]
      rw [hf]
      exact hT.aeval_eq_sum _ ((support_kernelAtU_subset u _).trans (hV j))
  rw [fantappieTerm, ← hu, h1]
  simp_rw [h2]
  simp only [complex_ofReal_smul_cc, map_add, map_sum, map_smul, hL, symm_cliffordCoordinateMulι,
    kernelCliffordCoeff, add_mul, Finset.sum_mul, smul_mul_assoc, one_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := (univ : Finset (Fin n)))]

theorem smoothCKMonogenicOnNhd_fantappieTerm_part (hn : n ≠ 0) (hT : IsAnalyticFunctional S T)
    (L : ComplexCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n)
    (hL : ∀ j c, L (ccGenMul j c) = cliffordCoordinateMulι j (L c)) (k : ℕ) :
    SmoothCKMonogenicOnNhd (fun p => (𝔈).symm (L (fantappieTerm T k p))) univ := by
  simp_rw [fantappieTerm_part hT L hL k]
  exact smoothCKMonogenicOnNhd_finset_sum _ isOpen_univ fun α _ p _ =>
    (smoothCKMonogenicAt_kernelCliffordCoeff hn k α p).mul_const _

theorem smoothCKMonogenicOnNhd_fantappieRadon_part (hn : n ≠ 0) (hT : IsAnalyticFunctional S T)
    (hSne : S.Nonempty) {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hb : ∀ p ∈ Ω, KernelBoundsAt S (ckVec p))
    (L : ComplexCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n)
    (hL : ∀ j c, L (ccGenMul j c) = cliffordCoordinateMulι j (L c)) :
    SmoothCKMonogenicOnNhd (fun p => (𝔈).symm (L (fantappieRadon T p))) Ω := by
  refine (smoothCKMonogenicOnNhd_of_tendstoLocallyUniformlyOn_sum (Nat.one_le_iff_ne_zero.2 hn)
    hΩ (F := fun k p => (𝔈).symm (L (fantappieTerm T k p)))
    (fun k => (smoothCKMonogenicOnNhd_fantappieTerm_part hn hT L hL k).mono (subset_univ _))
    ?_).1
  have hc : ∀ N, ckCoordinates (fun p => ∑ k ∈ range N, (𝔈).symm (L (fantappieTerm T k p))) =
      fun p => L (∑ k ∈ range N, fantappieTerm T k p) := fun N => by
    funext p; simp [ckCoordinates, map_sum]
  have hc' : ckCoordinates (fun p => (𝔈).symm (L (fantappieRadon T p))) =
      fun p => L (fantappieRadon T p) := by
    funext p; simp [ckCoordinates]
  simp only [hc, hc']
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx => ?_
  obtain ⟨ε, hε, -, U, hU, M, hM, hMs⟩ := hb x hx
  obtain ⟨C₀, -, hbd⟩ := sum_norm_fantappieTaylorCoeff_le hT hSne hε hM
  set V := {v : ℝ × EuclideanPoint n | ∀ i, |ckVec v i| < U i}
  have hVo : IsOpen V := by
    have : V = ⋂ i, {v : ℝ × EuclideanPoint n | |ckVec v i| < U i} := by ext v; simp [V]
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((contDiff_ckVec_apply i).continuous.abs) continuous_const
  refine ⟨Ω ∩ V, inter_mem_nhdsWithin Ω (hVo.mem_nhds fun i => hU i), ?_⟩
  have hunif := tendstoUniformlyOn_tsum_nat (hMs.mul_left C₀)
    (f := fun k v => fantappieTerm T k v) (s := Ω ∩ V) fun k v hv => by
      rw [fantappieTerm_eq_sum hT]
      exact (norm_sum_le _ _).trans (hbd U v (fun i => (hv.2 i).le) k)
  refine (L.uniformContinuous.comp_tendstoUniformlyOn hunif).congr_right fun v hv => ?_
  obtain ⟨ε', hε', ⟨q', hq', hρ'⟩, -⟩ := hb v hv.1
  simp only [Function.comp_apply, (hasSum_fantappieTerm hT hε' hq' hρ').tsum_eq]

/-- **[BDS84, Theorem 5], the monogenicity**: where the kernel has the bounds of
`KernelBoundsAt`, `𝒫(T)` is left monogenic. -/
theorem complexCKMonogenicOn_fantappieRadon (hn : n ≠ 0) (hT : IsAnalyticFunctional S T)
    (hSne : S.Nonempty) {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hb : ∀ p ∈ Ω, KernelBoundsAt S (ckVec p)) : ComplexCKMonogenicOn (fantappieRadon T) Ω :=
  ⟨smoothCKMonogenicOnNhd_fantappieRadon_part hn hT hSne hΩ hb ccReCLM ccRe_ccGenMul,
    smoothCKMonogenicOnNhd_fantappieRadon_part hn hT hSne hΩ hb ccImCLM ccIm_ccGenMul⟩

/-! ### On `x₀ = 0` -/

theorem kernelEval_zero_fst (x : EuclideanPoint n) (ζ : Fin n → ℂ) (k : ℕ) :
    kernelEval (ckVec ((0 : ℝ), x)) ζ (kernelScalar n k) = (∑ j, (x j : ℂ) * ζ j) ^ k ∧
      kernelEval (ckVec ((0 : ℝ), x)) ζ (kernelVector n k) = 0 := by
  induction k with
  | zero => exact ⟨kernelEval_kernelScalar_zero _ _, kernelEval_kernelVector_zero _ _⟩
  | succ k ih =>
    rw [kernelEval_kernelScalar_succ, kernelEval_kernelVector_succ, ih.1, ih.2]
    simp [kernelInnerVal, pow_succ, mul_comm]

/-- **On `x₀ = 0` the terms are** `∑_{|κ| = k} (|κ|!/κ!) x^κ T(ζ^κ)`. -/
theorem fantappieTerm_zero_fst (hT : IsAnalyticFunctional S T) (k : ℕ) (x : EuclideanPoint n) :
    fantappieTerm T k (0, x) = ∑ κ ∈ piAntidiag univ k,
      ((Nat.multinomial univ κ : ℝ) * ∏ j, x j ^ κ j) •
        T (cMonomial (Finsupp.equivFunOnFinite.symm κ)) := by
  have h1 : (fun ζ => kernelEval (ckVec ((0 : ℝ), x)) ζ (kernelScalar n k)) = fun ζ =>
      ∑ κ ∈ piAntidiag univ k, (((Nat.multinomial univ κ : ℝ) * ∏ j, x j ^ κ j : ℝ) : ℂ) *
        cMonomial (Finsupp.equivFunOnFinite.symm κ) ζ := funext fun ζ => by
    rw [(kernelEval_zero_fst x ζ k).1, Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun κ _ => ?_
    simp only [cMonomial, Finsupp.coe_equivFunOnFinite_symm, mul_pow,
      Finset.prod_mul_distrib]
    push_cast
    ring
  have h2 : ∀ j, (fun ζ => ζ j * kernelEval (ckVec ((0 : ℝ), x)) ζ (kernelVector n k)) =
      fun ζ => 0 * (fun _ => (1 : ℂ)) ζ := fun j => funext fun ζ => by
    rw [(kernelEval_zero_fst x ζ k).2]; simp
  simp only [fantappieTerm, h1, h2]
  rw [hT.map_sum one_pos _ (g := fun κ ζ => (((Nat.multinomial univ κ : ℝ) *
    ∏ j, x j ^ κ j : ℝ) : ℂ) * cMonomial (Finsupp.equivFunOnFinite.symm κ) ζ) fun κ _ =>
      ((differentiable_const _).mul (differentiable_cMonomial _)).differentiableOn]
  simp only [hT.map_const_mul one_pos (differentiableOn_const _), zero_smul, map_zero,
    Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr rfl fun κ _ => by
    rw [hT.map_const_mul one_pos (differentiable_cMonomial _).differentiableOn,
      complex_ofReal_smul_cc]

/-! ### The kernel is monogenic in `u` -/

/-- The components of the kernel: `P_∅ = (1 − ⟨u, ζ⟩)/d` and `Pⱼ = −u₀ ζⱼ/d`, so that
`P(u, ζ) = P_∅ + ∑ⱼ eⱼ Pⱼ`. -/
def radonKernelComp (ζ : Fin n → ℂ) : Option (Fin n) → ℝ × EuclideanPoint n → ℂ
  | none => fun p => radonKernelScalarC p ζ
  | some j => fun p => radonKernelVectorC p j ζ

theorem kernelInnerVal_ckVec (p : ℝ × EuclideanPoint n) (ζ : Fin n → ℂ) :
    kernelInnerVal (ckVec p) ζ = ∑ j, (p.2 j : ℂ) * ζ j := by
  simp [kernelInnerVal]

/-- The derivative of `(1 − A)/((1 − A)² + B² q)` along a line. -/
theorem hasDerivAt_kernelScalar_line {A B : ℝ → ℂ} {A' B' : ℂ} {t₀ : ℝ} (hA : HasDerivAt A A' t₀)
    (hB : HasDerivAt B B' t₀) (q : ℂ) (hd : (1 - A t₀) ^ 2 + B t₀ ^ 2 * q ≠ 0) :
    HasDerivAt (fun t => (1 - A t) / ((1 - A t) ^ 2 + B t ^ 2 * q))
      ((-A' * ((1 - A t₀) ^ 2 + B t₀ ^ 2 * q) - (1 - A t₀) *
        (2 * (1 - A t₀) * -A' + 2 * B t₀ * B' * q)) / ((1 - A t₀) ^ 2 + B t₀ ^ 2 * q) ^ 2) t₀ := by
  have hN : HasDerivAt (fun t => 1 - A t) (-A') t₀ := by simpa using hA.const_sub 1
  have hD : HasDerivAt (fun t => (1 - A t) ^ 2 + B t ^ 2 * q)
      (2 * (1 - A t₀) * -A' + 2 * B t₀ * B' * q) t₀ := by
    have h1 := hN.pow 2
    have h2 := (hB.pow 2).mul_const q
    convert h1.add h2 using 1
    simp only [Nat.cast_ofNat]
    ring
  exact hN.div hD hd

/-- The derivative of `−B zⱼ/((1 − A)² + B² q)` along a line. -/
theorem hasDerivAt_kernelVector_line {A B : ℝ → ℂ} {A' B' : ℂ} {t₀ : ℝ} (hA : HasDerivAt A A' t₀)
    (hB : HasDerivAt B B' t₀) (q z : ℂ) (hd : (1 - A t₀) ^ 2 + B t₀ ^ 2 * q ≠ 0) :
    HasDerivAt (fun t => -B t * z / ((1 - A t) ^ 2 + B t ^ 2 * q))
      ((-B' * z * ((1 - A t₀) ^ 2 + B t₀ ^ 2 * q) - -B t₀ * z *
        (2 * (1 - A t₀) * -A' + 2 * B t₀ * B' * q)) / ((1 - A t₀) ^ 2 + B t₀ ^ 2 * q) ^ 2) t₀ := by
  have hN : HasDerivAt (fun t => 1 - A t) (-A') t₀ := by simpa using hA.const_sub 1
  have hD : HasDerivAt (fun t => (1 - A t) ^ 2 + B t ^ 2 * q)
      (2 * (1 - A t₀) * -A' + 2 * B t₀ * B' * q) t₀ := by
    have h1 := hN.pow 2
    have h2 := (hB.pow 2).mul_const q
    convert h1.add h2 using 1
    simp only [Nat.cast_ofNat]
    ring
  exact (hB.neg.mul_const z).div hD hd

/-- **The kernel is monogenic in `u`** [BDS84, §8, p. 67] off the zeros of its denominator: for
a real-linear `L : ℂ → ℝ` (the real and the imaginary part), `L(P_∅) + ∑ⱼ eⱼ L(Pⱼ)` is
monogenic, the Riesz system of `smoothCKDirac_smoothCKParavector_eq_zero_iff` holding by
`∂₀P_∅ = ∑ᵢ ∂ᵢPᵢ`, `∂ⱼP_∅ = −∂₀Pⱼ`, `∂ᵢPⱼ = −2u₀ζᵢζⱼ(1 − ⟨u, ζ⟩)/d²`. -/
theorem smoothCKMonogenicAt_radonKernel (ζ : Fin n → ℂ) {p₀ : ℝ × EuclideanPoint n}
    (hd : kernelDen (ckVec p₀) ζ ≠ 0) (L : ℂ →L[ℝ] ℝ) :
    SmoothCKMonogenicAt (smoothCKParavector fun v p => L (radonKernelComp ζ v p)) p₀ := by
  classical
  set q : ℂ := ∑ j, ζ j ^ 2
  -- the components as rational functions of `p`
  have hform : ∀ p : ℝ × EuclideanPoint n, kernelDen (ckVec p) ζ =
      (1 - ∑ j, (p.2 j : ℂ) * ζ j) ^ 2 + (p.1 : ℂ) ^ 2 * q := fun p => by
    simp [kernelDen, kernelInnerVal_ckVec, q]
  have hcoord : ∀ j : Fin n, ContDiff ℝ ∞ fun p : ℝ × EuclideanPoint n => (p.2 j : ℂ) := fun j =>
    Complex.ofRealCLM.contDiff.comp ((ContinuousLinearMap.proj j :
      EuclideanPoint n →L[ℝ] ℝ).contDiff.comp contDiff_snd)
  have hfst : ContDiff ℝ ∞ fun p : ℝ × EuclideanPoint n => (p.1 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hA : ContDiff ℝ ∞ fun p : ℝ × EuclideanPoint n => ∑ j, (p.2 j : ℂ) * ζ j :=
    ContDiff.sum fun j _ => (hcoord j).mul contDiff_const
  have hDc : ContDiff ℝ ∞ fun p : ℝ × EuclideanPoint n => kernelDen (ckVec p) ζ := by
    simp_rw [hform]
    exact ((contDiff_const.sub hA).pow 2).add ((hfst.pow 2).mul contDiff_const)
  have hinv : ContDiffAt ℝ ∞ (fun p => (kernelDen (ckVec p) ζ)⁻¹) p₀ := hDc.contDiffAt.inv hd
  have hcomp : ∀ v, ContDiffAt ℝ ∞ (radonKernelComp ζ v) p₀ := by
    rintro (_ | j)
    · have h : radonKernelComp ζ none = fun p => (1 - ∑ j, (p.2 j : ℂ) * ζ j) *
          (kernelDen (ckVec p) ζ)⁻¹ := funext fun p => by
        simp [radonKernelComp, radonKernelScalarC, kernelInnerVal_ckVec, div_eq_mul_inv]
      rw [h]
      exact (contDiff_const.sub hA).contDiffAt.mul hinv
    · have h : radonKernelComp ζ (some j) = fun p => -(p.1 : ℂ) * ζ j *
          (kernelDen (ckVec p) ζ)⁻¹ := funext fun p => by
        simp [radonKernelComp, radonKernelVectorC, div_eq_mul_inv]
      rw [h]
      exact (hfst.neg.mul contDiff_const).contDiffAt.mul hinv
  have hf : ∀ v, ContDiffAt ℝ ∞ (fun p => L (radonKernelComp ζ v p)) p₀ := fun v =>
    L.contDiff.contDiffAt.comp p₀ (hcomp v)
  have hfd : ∀ v, DifferentiableAt ℝ (fun p => L (radonKernelComp ζ v p)) p₀ := fun v =>
    (hf v).differentiableAt (by simp)
  refine ⟨?_, ?_⟩
  · -- smoothness
    have h : ckCoordinates (smoothCKParavector fun v p => L (radonKernelComp ζ v p)) =
        fun p => ∑ v, L (radonKernelComp ζ v p) • 𝔈 (ckParavectorUnit v) := by
      funext p; simp [ckCoordinates, smoothCKParavector, map_sum]
    rw [h]
    exact ContDiffAt.sum fun v _ => (hf v).smul contDiffAt_const
  -- the Riesz system
  set a₀ : ℂ := ∑ j, (p₀.2 j : ℂ) * ζ j
  set c : ℂ := (p₀.1 : ℂ)
  set D : ℂ := (1 - a₀) ^ 2 + c ^ 2 * q
  have hD : D ≠ 0 := by rw [hform p₀] at hd; exact hd
  -- the time direction: `A` constant, `B(t) = t`
  have hlt : HasDerivAt (fun t : ℝ => (t, p₀.2)) (ckDirection none) p₀.1 :=
    (hasDerivAt_id p₀.1).prodMk (hasDerivAt_const p₀.1 p₀.2)
  have hBt : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 p₀.1 := (hasDerivAt_id p₀.1).ofReal_comp
  have hAt : HasDerivAt (fun _ : ℝ => a₀) 0 p₀.1 := hasDerivAt_const _ _
  -- the direction `i`: `A(t) = a₀ + (t − xᵢ) ζᵢ`, `B` constant
  have hls : ∀ i : Fin n, HasDerivAt (fun t : ℝ => (p₀.1, Function.update p₀.2 i t))
      (ckDirection (some i)) (p₀.2 i) := fun i =>
    (hasDerivAt_const (p₀.2 i) p₀.1).prodMk (hasDerivAt_update p₀.2 i (p₀.2 i))
  have hAs : ∀ i : Fin n, HasDerivAt (fun t : ℝ => ∑ j, ((Function.update p₀.2 i t j : ℝ) : ℂ) *
      ζ j) (ζ i) (p₀.2 i) := fun i => by
    have h := fun j => ((hasDerivAt_pi.1 (hasDerivAt_update p₀.2 i (p₀.2 i)) j).ofReal_comp).mul_const
      (ζ j)
    convert HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => h j using 1
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  have hBs : ∀ i : Fin n, HasDerivAt (fun _ : ℝ => c) 0 (p₀.2 i) := fun i => hasDerivAt_const _ _
  have hDt : (1 - (fun _ : ℝ => a₀) p₀.1) ^ 2 + (fun t : ℝ => (t : ℂ)) p₀.1 ^ 2 * q ≠ 0 := hD
  have hDs : ∀ i : Fin n, (1 - (fun t : ℝ => ∑ j, ((Function.update p₀.2 i t j : ℝ) : ℂ) * ζ j)
      (p₀.2 i)) ^ 2 + (fun _ : ℝ => c) (p₀.2 i) ^ 2 * q ≠ 0 := fun i => by
    simpa [Function.update_eq_self] using hD
  -- the components along the lines
  have hT0 : (fun t : ℝ => radonKernelComp ζ none (t, p₀.2)) = fun t =>
      (1 - (fun _ : ℝ => a₀) t) / ((1 - (fun _ : ℝ => a₀) t) ^ 2 +
        (fun t : ℝ => (t : ℂ)) t ^ 2 * q) := funext fun t => by
    simp [radonKernelComp, radonKernelScalarC, kernelDen, kernelInnerVal_ckVec, a₀, q]
  have hTj : ∀ j : Fin n, (fun t : ℝ => radonKernelComp ζ (some j) (t, p₀.2)) = fun t =>
      -(fun t : ℝ => (t : ℂ)) t * ζ j / ((1 - (fun _ : ℝ => a₀) t) ^ 2 +
        (fun t : ℝ => (t : ℂ)) t ^ 2 * q) := fun j => funext fun t => by
    simp [radonKernelComp, radonKernelVectorC, kernelDen, kernelInnerVal_ckVec, a₀, q]
  have hS0 : ∀ i : Fin n, (fun t : ℝ => radonKernelComp ζ none (p₀.1, Function.update p₀.2 i t)) =
      fun t => (1 - (fun t : ℝ => ∑ j, ((Function.update p₀.2 i t j : ℝ) : ℂ) * ζ j) t) /
        ((1 - (fun t : ℝ => ∑ j, ((Function.update p₀.2 i t j : ℝ) : ℂ) * ζ j) t) ^ 2 +
          (fun _ : ℝ => c) t ^ 2 * q) := fun i => funext fun t => by
    simp [radonKernelComp, radonKernelScalarC, kernelDen, kernelInnerVal_ckVec, c, q]
  have hSj : ∀ i j : Fin n,
      (fun t : ℝ => radonKernelComp ζ (some j) (p₀.1, Function.update p₀.2 i t)) =
      fun t => -(fun _ : ℝ => c) t * ζ j /
        ((1 - (fun t : ℝ => ∑ j, ((Function.update p₀.2 i t j : ℝ) : ℂ) * ζ j) t) ^ 2 +
          (fun _ : ℝ => c) t ^ 2 * q) := fun i j => funext fun t => by
    simp [radonKernelComp, radonKernelVectorC, kernelDen, kernelInnerVal_ckVec, c, q]
  have hval : ∀ i : Fin n, (fun t : ℝ => ∑ j, ((Function.update p₀.2 i t j : ℝ) : ℂ) * ζ j)
      (p₀.2 i) = a₀ := fun i => by simp [Function.update_eq_self, a₀]
  -- the fderivs are the line derivatives
  have hfdT : ∀ v (X : ℂ), HasDerivAt (fun t : ℝ => radonKernelComp ζ v (t, p₀.2)) X p₀.1 →
      fderiv ℝ (fun p => L (radonKernelComp ζ v p)) p₀ (ckDirection none) = L X := fun v X hX =>
    ((hfd v).hasFDerivAt.comp_hasDerivAt p₀.1 hlt).unique
      (L.hasFDerivAt.comp_hasDerivAt p₀.1 hX)
  have hfdS : ∀ v (i : Fin n) (X : ℂ),
      HasDerivAt (fun t : ℝ => radonKernelComp ζ v (p₀.1, Function.update p₀.2 i t)) X (p₀.2 i) →
      fderiv ℝ (fun p => L (radonKernelComp ζ v p)) p₀ (ckDirection (some i)) = L X :=
    fun v i X hX => by
      have h1 : HasFDerivAt (fun p => L (radonKernelComp ζ v p))
          (fderiv ℝ (fun p => L (radonKernelComp ζ v p)) p₀)
          (p₀.1, Function.update p₀.2 i (p₀.2 i)) := by
        rw [Function.update_eq_self]; exact (hfd v).hasFDerivAt
      exact (h1.comp_hasDerivAt (p₀.2 i) (hls i)).unique (L.hasFDerivAt.comp_hasDerivAt _ hX)
  have e0 := hfdT none _ (by rw [hT0]; exact hasDerivAt_kernelScalar_line hAt hBt q hDt)
  have ej := fun j : Fin n => hfdT (some j) _
    (by rw [hTj j]; exact hasDerivAt_kernelVector_line hAt hBt q (ζ j) hDt)
  have s0 := fun i : Fin n => hfdS none i _
    (by rw [hS0 i]; exact hasDerivAt_kernelScalar_line (hAs i) (hBs i) q (hDs i))
  have sj := fun i j : Fin n => hfdS (some j) i _
    (by rw [hSj i j]; exact hasDerivAt_kernelVector_line (hAs i) (hBs i) q (ζ j) (hDs i))
  simp only [hval] at s0 sj
  rw [smoothCKDirac_smoothCKParavector_eq_zero_iff hfd]
  refine ⟨?_, fun j => ?_, fun i j => ?_⟩
  · rw [e0, Finset.sum_congr rfl fun i _ => sj i i, ← map_sum, ← map_sub]
    convert L.map_zero using 2
    rw [Finset.sum_congr rfl (g := fun i => (-(2 * c * (1 - a₀)) * ζ i ^ 2) / D ^ 2)
      fun i _ => by ring, ← Finset.sum_div, ← Finset.mul_sum,
      show (∑ i, ζ i ^ 2) = q from rfl]
    field_simp
    ring
  · rw [s0 j, ej j, ← map_add]
    convert L.map_zero using 2
    rw [← add_div, div_eq_zero_iff]
    left
    rw [show c = (p₀.1 : ℂ) from rfl]
    ring
  · rw [sj i j, sj j i]
    congr 2
    ring

end CliffordAnalysis

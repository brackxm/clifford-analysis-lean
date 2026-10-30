/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.AnalyticFunctional.SphericalKernelFueter

/-!
# The fundamental solutions of `Dᵏ`

[Bra76a, §3, pp. 6–8]: for `D = ∂₀ + ∑ eᵢ∂ᵢ`, the functions

`g_k(x) = (x₀^{k−1}/(k−1)!) · x̄ / (σ(Sⁿ) |x|^{n+1})`

are locally integrable, satisfy `D g_k = g_k D = g_{k−1}` off the origin, and are fundamental
solutions of `Dᵏ`: `Dᵏ g_k = g_k Dᵏ = δ`.  The source works on `ℍ`, `n = 3`, `σ(S³) = ω₄ = 2π²`;
here `n` is arbitrary, the coefficients are in `Cl_{0,n}`, and `D` is the CK operator
`∂₀ + ∑ eᵢ∂ᵢ` of the library, with `e₀ = 1` and `∂₀` scalar.  The library's index is shifted by one:
`ckPolyFundamentalSolution n k` is `g_{k+1}`.

## Main results

* `CKDistribution n`, `ckDistributionalDirac`, `ckDistributionalRightDirac`, `ckDelta`,
  `ckOfFun` — `Cl_{0,n}`-valued distributions on `ℝ^{n+1}`, `x₀` the first coordinate, with
  `DT = ∂₀T + ∑ eᵢ∂ᵢT` and `TD = ∂₀T + ∑ (∂ᵢT)eᵢ`.
* `mapCLM_ckVectorAlgHom_ckDistributionalDirac` — `θ(DT) = D(ΦT)`, `Φ = −e₀θ` the map of
  `AnalyticFunctional/SphericalKernelFueter.lean`, `θ : eᵢ ↦ e₀eᵢ`; and
  `mapCLM_ckVectorInvolute_ckDistributionalRightDirac`, `θ(T̂D) = (ΨT)D`, `Ψ(a) = −θ(â)e₀`.
* `locallyIntegrable_ckCauchyKernelPoint`, `locallyIntegrable_ckPolyFundamentalSolution` —
  `g_k ∈ L¹_loc` [Bra76a, §3 (iii)].
* `ckDistributionalDirac_ckFundamentalSolution`, `ckDistributionalRightDirac_ckFundamentalSolution`
  — **`D g₁ = g₁ D = δ`**.
* `ckDistributionalDirac_ckPolyFundamentalSolution_succ` and its right-hand twin —
  **`D g_{k+1} = g_{k+1} D = g_k`** as distributions on all of `ℝ^{n+1}` [Bra76a, §3 (ii)].
* `ckDistributionalDirac_iterate_ckPolyFundamentalSolution`,
  `ckDistributionalRightDirac_iterate_ckPolyFundamentalSolution` — **`Dᵏ g_k = g_k Dᵏ = δ`**.

## The proof

The source cuts out a ball and applies Green's identity (its Theorem 2.2).  Here nothing is
cut out.  For `k = 1` the statement is transported from `ℝ^{n+1}`: the coefficient maps `θ` and
`Φ` intertwine the CK operator with the Dirac operator `∑_{j=0}^n e_j∂_j` of `ℝ^{n+1}`, `Φ`
carries `g₁` to the fundamental solution `E` of `Distribution/FundamentalSolution.lean`, and
`θ(1) = 1` with `θ` one-to-one; on the right `Ψ` and `θ̂ = θ ∘ (main involution)` play the same
part.  For `k > 1` the step is the Leibniz rule for the scalar `x₀ᵏ/k!`, which commutes with
the Clifford coefficients because `∂₀` comes with `e₀ = 1`:

`D((x₀^{k+1}/(k+1)!) T) = (x₀^{k+1}/(k+1)!) DT + (x₀ᵏ/k!) T`,

proved on test functions (`ckDistributionalDiracWith_ckOfFun_ckAxisMonomial_succ_apply`), and
`(x₀^{k+1}/(k+1)!) δ = 0`.  So `D g_{k+2} = g_{k+1}` and `D^{k+1} g_{k+1} = D g₁ = δ`.

The paper's own statements: `Literature/Bra76a.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Distributions ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "ι'" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-! ## Distributions of the CK model -/

/-- `Cl_{0,n}`-valued distributions on `ℝ^{n+1}`, the coordinate `x₀` first: the distributions on
which `∂₀ + ∑ eᵢ∂ᵢ` acts. -/
abbrev CKDistribution (n : ℕ) :=
  𝓓'(euclideanOpens (n + 1), EuclideanCliffordCoordinates n)

/-- A real-linear map `Cl_{0,n} → Cl_{0,n+1}` on the coordinate spaces. -/
def ckCoordinateMap (L : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra (n + 1)) :
    EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates (n + 1) :=
  LinearMap.toContinuousLinearMap
    (((𝔈 (n + 1)).toLinearMap.comp L).comp (𝔈 n).symm.toLinearMap)

@[simp]
theorem ckCoordinateMap_apply
    (L : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra (n + 1))
    (a : EuclideanCliffordAlgebra n) :
    ckCoordinateMap L (𝔈 n a) = 𝔈 (n + 1) (L a) := by
  simp [ckCoordinateMap]

/-- `∂₀ + ∑ Mᵢ ∂ᵢ` on `ℝ^{n+1}`, `Mᵢ` continuous linear maps of the coefficients: the left and the
right CK Dirac operators at once, `Mᵢ` left or right multiplication by `eᵢ`. -/
def ckDistributionalDiracWith (M : Fin n → EuclideanCliffordCoordinates n →L[ℝ]
    EuclideanCliffordCoordinates n) : CKDistribution n →L[ℝ] CKDistribution n :=
  Distribution.lineDerivCLM (standardBasisVector 0) +
    ∑ i : Fin n, (Distribution.mapCLM (M i)).comp
      (Distribution.lineDerivCLM (standardBasisVector i.succ))

theorem ckDistributionalDiracWith_apply
    (M : Fin n → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n)
    (T : CKDistribution n) (φ : 𝓓(euclideanOpens (n + 1), ℝ)) :
    ckDistributionalDiracWith M T φ =
      -T (TestFunction.lineDerivCLM ℝ (standardBasisVector 0) φ) +
        ∑ i : Fin n, M i (-T (TestFunction.lineDerivCLM ℝ (standardBasisVector i.succ) φ)) := by
  simp [ckDistributionalDiracWith, Distribution.lineDerivCLM_apply]

/-- **The distributional CK Dirac operator** `D = ∂₀ + ∑ eᵢ∂ᵢ` on `ℝ^{n+1}` [Bra76a, §1]. -/
def ckDistributionalDirac (n : ℕ) : CKDistribution n →L[ℝ] CKDistribution n :=
  ckDistributionalDiracWith (cliffordGeneratorCoordinateMap n)

/-- **The distributional right CK Dirac operator** `T D = ∂₀T + ∑ (∂ᵢT) eᵢ`. -/
def ckDistributionalRightDirac (n : ℕ) : CKDistribution n →L[ℝ] CKDistribution n :=
  ckDistributionalDiracWith (cliffordGeneratorRightCoordinateMap n)

/-- The Clifford-valued Dirac delta of the CK model, `φ ↦ φ(0) · 1`. -/
def ckDelta (n : ℕ) : CKDistribution n :=
  Distribution.mapCLM (ContinuousLinearMap.toSpanSingleton ℝ (𝔈 n 1)) (Distribution.delta 0)

@[simp]
theorem ckDelta_apply (φ : 𝓓(euclideanOpens (n + 1), ℝ)) :
    ckDelta n φ = φ 0 • 𝔈 n 1 := by
  simp [ckDelta]

/-- The distribution of a `Cl_{0,n}`-valued function on `ℝ^{n+1}`, through its coordinates. -/
def ckOfFun (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) : CKDistribution n :=
  Distribution.ofFun (euclideanOpens (n + 1)) (fun x => 𝔈 n (f x)) volume ⊤

theorem ckOfFun_apply {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrable (fun x => 𝔈 n (f x))) (φ : 𝓓(euclideanOpens (n + 1), ℝ)) :
    ckOfFun f φ = ∫ x, φ x • 𝔈 n (f x) :=
  Distribution.ofFun_apply (hf.locallyIntegrableOn _)

/-! ## Transport to the vector model -/

theorem standardBasisVector_zero_eq_cons :
    standardBasisVector (0 : Fin (n + 1)) = Fin.cons 1 0 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [standardBasisVector]

theorem standardBasisVector_succ_eq_cons (i : Fin n) :
    standardBasisVector i.succ = (Fin.cons 0 (standardBasisVector i) : EuclideanPoint (n + 1)) := by
  ext j
  refine Fin.cases ?_ (fun k => ?_) j <;> simp [standardBasisVector, Pi.single_apply]

theorem ckAxisGen_eq : ckAxisGen n = ι' (standardBasisVector 0) := by
  rw [ckAxisGen, standardBasisVector_zero_eq_cons]

/-- `θ(a) = e₀ Φ(a)`. -/
theorem ckAxisGen_mul_ckToVector (a : EuclideanCliffordAlgebra n) :
    ckAxisGen n * ckToVector n a = ckVectorAlgHom n a := by
  rw [ckToVector_apply, mul_neg, ← mul_assoc, ckAxisGen_mul_self, neg_one_mul, neg_neg]

/-- `θ(eᵢ a) = e_{i+1} Φ(a)`. -/
theorem ckVectorAlgHom_gen_mul (i : Fin n) (a : EuclideanCliffordAlgebra n) :
    ckVectorAlgHom n (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * a) =
      ι' (standardBasisVector i.succ) * ckToVector n a := by
  rw [map_mul, ckVectorAlgHom_ι, ckToVector_apply, ← standardBasisVector_succ_eq_cons,
    ckAxisGen_eq, mul_neg, ← mul_assoc, ι_standardBasisVector_mul_comm (Fin.succ_ne_zero i),
    neg_mul, neg_neg, mul_assoc]

/-- **`θ(D T) = D(Φ T)`**: the CK Dirac operator, read through `Φ = −e₀θ`, is the Dirac operator of
`ℝ^{n+1}`. -/
theorem mapCLM_ckVectorAlgHom_ckDistributionalDirac (T : CKDistribution n) :
    Distribution.mapCLM (ckCoordinateMap (ckVectorAlgHom n).toLinearMap)
        (ckDistributionalDirac n T) =
      distributionalDirac (n + 1) (Distribution.mapCLM (ckCoordinateMap (ckToVector n)) T) := by
  have h0 : ∀ v, ckCoordinateMap (ckVectorAlgHom n).toLinearMap v =
      cliffordGeneratorCoordinateMap (n + 1) 0 (ckCoordinateMap (ckToVector n) v) := by
    intro v
    obtain ⟨a, rfl⟩ := (𝔈 n).surjective v
    simp [cliffordGeneratorCoordinateMap, ← ckAxisGen_eq, ckAxisGen_mul_ckToVector]
  have hi : ∀ (i : Fin n) v, ckCoordinateMap (ckVectorAlgHom n).toLinearMap
      (cliffordGeneratorCoordinateMap n i v) =
      cliffordGeneratorCoordinateMap (n + 1) i.succ (ckCoordinateMap (ckToVector n) v) := by
    intro i v
    obtain ⟨a, rfl⟩ := (𝔈 n).surjective v
    simp [cliffordGeneratorCoordinateMap, ckVectorAlgHom_gen_mul]
  ext φ : 1
  rw [Distribution.mapCLM_apply, ckDistributionalDirac, ckDistributionalDiracWith_apply,
    distributionalDirac_apply,
    sum_apply, Fin.sum_univ_succ]
  simp only [Distribution.mapCLM_apply, Distribution.lineDerivCLM_apply, map_add, map_sum,
    map_neg, hi]
  rw [h0]

/-- `Ψ(a) = θ(â) ē₀ = −θ(â) e₀`, `â` the main involution: the vector model of the CK model for the
right-handed operator. -/
def ckRightToVector (n : ℕ) :
    EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra (n + 1) :=
  (LinearMap.mulRight ℝ (-ckAxisGen n)).comp
    ((ckVectorAlgHom n).toLinearMap.comp (CliffordAlgebra.involute.toLinearMap))

/-- `θ̂(a) = θ(â)`. -/
def ckVectorInvolute (n : ℕ) :
    EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra (n + 1) :=
  (ckVectorAlgHom n).toLinearMap.comp CliffordAlgebra.involute.toLinearMap

theorem ckRightToVector_apply (a : EuclideanCliffordAlgebra n) :
    ckRightToVector n a = -(ckVectorAlgHom n (CliffordAlgebra.involute a) * ckAxisGen n) := by
  simp [ckRightToVector]

theorem ckVectorInvolute_apply (a : EuclideanCliffordAlgebra n) :
    ckVectorInvolute n a = ckVectorAlgHom n (CliffordAlgebra.involute a) :=
  rfl

/-- `Ψ(a) e₀ = θ̂(a)`. -/
theorem ckRightToVector_mul_ckAxisGen (a : EuclideanCliffordAlgebra n) :
    ckRightToVector n a * ckAxisGen n = ckVectorInvolute n a := by
  rw [ckRightToVector_apply, neg_mul, mul_assoc, ckAxisGen_mul_self, mul_neg, mul_one, neg_neg,
    ckVectorInvolute_apply]

/-- `Ψ(a) e_{i+1} = θ̂(a eᵢ)`. -/
theorem ckRightToVector_mul_gen (i : Fin n) (a : EuclideanCliffordAlgebra n) :
    ckRightToVector n a * ι' (standardBasisVector i.succ) =
      ckVectorInvolute n (a * CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) := by
  rw [ckRightToVector_apply, ckVectorInvolute_apply, map_mul, CliffordAlgebra.involute_ι, map_mul,
    map_neg, ckVectorAlgHom_ι, ← standardBasisVector_succ_eq_cons, ckAxisGen_eq, neg_mul,
    mul_assoc, mul_neg]

/-- **`θ̂(T D) = (Ψ T) D`**: the right CK Dirac operator, read through `Ψ`, is the right Dirac
operator of `ℝ^{n+1}`. -/
theorem mapCLM_ckVectorInvolute_ckDistributionalRightDirac (T : CKDistribution n) :
    Distribution.mapCLM (ckCoordinateMap (ckVectorInvolute n)) (ckDistributionalRightDirac n T) =
      distributionalRightDirac (n + 1)
        (Distribution.mapCLM (ckCoordinateMap (ckRightToVector n)) T) := by
  have h0 : ∀ v, ckCoordinateMap (ckVectorInvolute n) v =
      cliffordGeneratorRightCoordinateMap (n + 1) 0 (ckCoordinateMap (ckRightToVector n) v) := by
    intro v
    obtain ⟨a, rfl⟩ := (𝔈 n).surjective v
    simp [cliffordGeneratorRightCoordinateMap, ← ckAxisGen_eq, ckRightToVector_mul_ckAxisGen]
  have hi : ∀ (i : Fin n) v, ckCoordinateMap (ckVectorInvolute n)
      (cliffordGeneratorRightCoordinateMap n i v) =
      cliffordGeneratorRightCoordinateMap (n + 1) i.succ (ckCoordinateMap (ckRightToVector n) v) := by
    intro i v
    obtain ⟨a, rfl⟩ := (𝔈 n).surjective v
    simp [cliffordGeneratorRightCoordinateMap, ckRightToVector_mul_gen]
  ext φ : 1
  rw [Distribution.mapCLM_apply, ckDistributionalRightDirac, ckDistributionalDiracWith_apply,
    distributionalRightDirac_apply, sum_apply, Fin.sum_univ_succ]
  simp only [Distribution.mapCLM_apply, Distribution.lineDerivCLM_apply, map_add, map_sum,
    map_neg, hi]
  rw [h0]

/-- `mapCLM` of a one-to-one coefficient map is one-to-one. -/
theorem mapCLM_ckCoordinateMap_injective
    {L : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra (n + 1)}
    (hL : Function.Injective L) :
    Function.Injective (Distribution.mapCLM (Ω := euclideanOpens (n + 1)) (n := ⊤)
      (ckCoordinateMap L)) := by
  intro S T h
  ext φ : 1
  have h' := congrArg (fun U => U φ) h
  simp only [Distribution.mapCLM_apply] at h'
  obtain ⟨a, ha⟩ := (𝔈 n).surjective (S φ)
  obtain ⟨b, hb⟩ := (𝔈 n).surjective (T φ)
  rw [← ha, ← hb, ckCoordinateMap_apply, ckCoordinateMap_apply] at h'
  rw [← ha, ← hb, hL ((𝔈 (n + 1)).injective h')]

theorem mapCLM_ckCoordinateMap_ckDelta
    {L : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra (n + 1)} (hL : L 1 = 1) :
    Distribution.mapCLM (ckCoordinateMap L) (ckDelta n) = cliffordDelta (n + 1) := by
  ext φ : 1
  rw [Distribution.mapCLM_apply, ckDelta_apply, cliffordDelta_apply, map_smul,
    ckCoordinateMap_apply, hL]

/-- On a function, `mapCLM` of a coefficient map is the map applied pointwise. -/
theorem mapCLM_ckOfFun (L : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra (n + 1))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrable (fun x => 𝔈 n (f x))) :
    Distribution.mapCLM (ckCoordinateMap L) (ckOfFun f) = cliffordOfFun (fun x => L (f x)) := by
  have hLf : LocallyIntegrable (cliffordCoordinates (fun x => L (f x))) := by
    have : cliffordCoordinates (fun x => L (f x)) = (ckCoordinateMap L) ∘ (fun x => 𝔈 n (f x)) := by
      funext x
      simp
    rw [this, ← locallyIntegrableOn_univ]
    exact (ckCoordinateMap L).locallyIntegrableOn_comp (hf.locallyIntegrableOn _)
  ext φ : 1
  rw [Distribution.mapCLM_apply, ckOfFun_apply hf, cliffordOfFun,
    Distribution.ofFun_apply (hLf.locallyIntegrableOn _),
    ← ContinuousLinearMap.integral_comp_comm _ (φ.integrable_smul (hf.locallyIntegrableOn _))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp

theorem ckOfFun_const_smul {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrable (fun x => 𝔈 n (f x))) (c : ℝ) :
    ckOfFun (fun x => c • f x) = c • ckOfFun f := by
  have hcf : LocallyIntegrable (fun x => 𝔈 n (c • f x)) := by
    have h := hf.smul c
    simp only [map_smul]
    exact h
  ext φ : 1
  rw [smul_apply, ckOfFun_apply hcf, ckOfFun_apply hf, ← integral_smul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [map_smul]
  rw [smul_comm]

/-! ## The fundamental solution of `D` -/

/-- The Cauchy kernel `x̄/|x|^{n+1}` of the CK model at the point `x = (x₀, x₁, …, xₙ)` of
`ℝ^{n+1}`, without its normalizing factor. -/
def ckCauchyKernelPoint (n : ℕ) (x : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  ckCauchyKernel n ((ckVectorPoint n).symm x)

theorem ckToVector_ckCauchyKernelPoint (x : EuclideanPoint (n + 1)) :
    ckToVector n (ckCauchyKernelPoint n x) = -cauchyKernel (n + 1) x := by
  rw [ckCauchyKernelPoint, ckToVector_ckCauchyKernel_eq_neg,
    ContinuousLinearEquiv.apply_symm_apply]

/-- **The CK Cauchy kernel is locally integrable** [Bra76a, §3 (iii)]: `Φ` carries it to the
locally integrable kernel of `ℝ^{n+1}`, and has a linear left inverse. -/
theorem locallyIntegrable_ckCauchyKernelPoint :
    LocallyIntegrable (fun x => 𝔈 n (ckCauchyKernelPoint n x)) := by
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective (ckToVector n)
    (LinearMap.ker_eq_bot.mpr ckToVector_injective)
  let Pc : EuclideanCliffordCoordinates (n + 1) →L[ℝ] EuclideanCliffordCoordinates n :=
    LinearMap.toContinuousLinearMap
      (((𝔈 n).toLinearMap.comp P).comp (𝔈 (n + 1)).symm.toLinearMap)
  have heq : (fun x => 𝔈 n (ckCauchyKernelPoint n x)) =
      Pc ∘ (-cliffordCoordinates (cauchyKernel (n + 1))) := by
    funext x
    have hx := congrArg (fun a => 𝔈 n (P a)) (ckToVector_ckCauchyKernelPoint x)
    simp only [← LinearMap.comp_apply P, hP, LinearMap.id_apply] at hx
    simp [Pc, hx]
  rw [heq, ← locallyIntegrableOn_univ]
  exact Pc.locallyIntegrableOn_comp
    (locallyIntegrable_cliffordCoordinates_cauchyKernel.neg.locallyIntegrableOn _)

/-- **The fundamental solution of the CK Dirac operator** `g₁(x) = x̄ / (σ(Sⁿ) |x|^{n+1})`
[Bra76a, §3] (there `n = 3`, `σ(S³) = ω₄ = 2π²`). -/
def ckFundamentalSolution (n : ℕ) (x : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  ((sphereMeasure (n + 1)).real univ)⁻¹ • ckCauchyKernelPoint n x

theorem locallyIntegrable_ckFundamentalSolution :
    LocallyIntegrable (fun x => 𝔈 n (ckFundamentalSolution n x)) := by
  have h := locallyIntegrable_ckCauchyKernelPoint (n := n).smul
    ((sphereMeasure (n + 1)).real univ)⁻¹
  simp only [ckFundamentalSolution, map_smul]
  exact h

theorem ckToVector_ckFundamentalSolution (x : EuclideanPoint (n + 1)) :
    ckToVector n (ckFundamentalSolution n x) =
      -((sphereMeasure (n + 1)).real univ)⁻¹ • cauchyKernel (n + 1) x := by
  rw [ckFundamentalSolution, map_smul, ckToVector_ckCauchyKernelPoint, smul_neg, neg_smul]

/-- `e₀` anticommutes with the vectors orthogonal to it. -/
theorem ckAxisGen_mul_ι_cons (v : EuclideanPoint n) :
    ckAxisGen n * ι' (Fin.cons 0 v) = -(ι' (Fin.cons 0 v) * ckAxisGen n) := by
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := euclideanQuadraticForm (n + 1))
    (Fin.cons 1 0) (Fin.cons 0 v)
  rw [polar_euclideanQuadraticForm_eq_sum] at h
  simp [Fin.sum_univ_succ] at h
  rw [ckAxisGen]
  exact eq_neg_of_add_eq_zero_left h

/-- **`Ψ(x̄) = −(x₀e₀ + x)`**. -/
theorem ckRightToVector_ckParavectorConj (p : ℝ × EuclideanPoint n) :
    ckRightToVector n (ckParavectorConj p) = -ι' (ckVectorPoint n p) := by
  rw [ckRightToVector_apply, ckParavectorConj, map_sub, AlgHom.commutes, CliffordAlgebra.involute_ι,
    sub_neg_eq_add, map_add, AlgHom.commutes, ckVectorAlgHom_ι, ι_ckVectorPoint, add_mul,
    ckAxisGen_mul_ι_cons, neg_mul, mul_assoc, ckAxisGen_mul_self, mul_neg, mul_one, neg_neg,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- `Ψ(x̄/|x|^{n+1}) = −x/|x|^{n+1}`. -/
theorem ckRightToVector_ckCauchyKernelPoint (x : EuclideanPoint (n + 1)) :
    ckRightToVector n (ckCauchyKernelPoint n x) = -cauchyKernel (n + 1) x := by
  rw [ckCauchyKernelPoint, ckCauchyKernel_eq_smul_conj, map_smul, ckRightToVector_ckParavectorConj,
    cauchyKernel_eq_smul_ι, ckSqNorm_eq_euclideanNormSq, smul_neg,
    ContinuousLinearEquiv.apply_symm_apply]
  push_cast
  rfl

theorem ckRightToVector_ckFundamentalSolution (x : EuclideanPoint (n + 1)) :
    ckRightToVector n (ckFundamentalSolution n x) =
      -((sphereMeasure (n + 1)).real univ)⁻¹ • cauchyKernel (n + 1) x := by
  rw [ckFundamentalSolution, map_smul, ckRightToVector_ckCauchyKernelPoint, smul_neg, neg_smul]

/-- **`D g₁ = δ`** [Bra76a, §3, the case `k = 1`]: through `θ(D T) = D(Φ T)`,
`Φ(g₁) = E` and `D E = δ` on `ℝ^{n+1}`. -/
theorem ckDistributionalDirac_ckFundamentalSolution :
    ckDistributionalDirac n (ckOfFun (ckFundamentalSolution n)) = ckDelta n := by
  apply mapCLM_ckCoordinateMap_injective (L := (ckVectorAlgHom n).toLinearMap)
    ckVectorAlgHom_injective
  rw [mapCLM_ckVectorAlgHom_ckDistributionalDirac,
    mapCLM_ckOfFun _ locallyIntegrable_ckFundamentalSolution,
    mapCLM_ckCoordinateMap_ckDelta (by simp)]
  simp only [ckToVector_ckFundamentalSolution]
  rw [cliffordOfFun_const_smul_cauchyKernel, map_smul,
    distributionalDirac_cliffordOfFun_cauchyKernel, smul_smul,
    neg_mul_neg, inv_mul_cancel₀ (sphereMeasure_real_univ_pos n.succ_pos).ne', one_smul]

/-- **`g₁ D = δ`** [Bra76a, §3, the case `k = 1`]. -/
theorem ckDistributionalRightDirac_ckFundamentalSolution :
    ckDistributionalRightDirac n (ckOfFun (ckFundamentalSolution n)) = ckDelta n := by
  have hinj : Function.Injective (ckVectorInvolute n) := fun a b h =>
    CliffordAlgebra.involute_involutive.injective (ckVectorAlgHom_injective h)
  apply mapCLM_ckCoordinateMap_injective hinj
  rw [mapCLM_ckVectorInvolute_ckDistributionalRightDirac,
    mapCLM_ckOfFun _ locallyIntegrable_ckFundamentalSolution,
    mapCLM_ckCoordinateMap_ckDelta (by simp [ckVectorInvolute_apply])]
  simp only [ckRightToVector_ckFundamentalSolution]
  rw [cliffordOfFun_const_smul_cauchyKernel, map_smul,
    distributionalRightDirac_cliffordOfFun_cauchyKernel, smul_smul,
    neg_mul_neg, inv_mul_cancel₀ (sphereMeasure_real_univ_pos n.succ_pos).ne', one_smul]

/-! ## The fundamental solutions of `Dᵏ` -/

/-- `x₀ᵏ/k!` on `ℝ^{n+1}`. -/
def ckAxisMonomial (k : ℕ) (x : EuclideanPoint (n + 1)) : ℝ :=
  x 0 ^ k / (Nat.factorial k : ℝ)

theorem contDiff_ckAxisMonomial (k : ℕ) : ContDiff ℝ ∞ (ckAxisMonomial (n := n) k) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).contDiff.pow k).div_const _

@[simp]
theorem ckAxisMonomial_zero (x : EuclideanPoint (n + 1)) : ckAxisMonomial 0 x = 1 := by
  simp [ckAxisMonomial]

@[simp]
theorem ckAxisMonomial_succ_apply_zero (k : ℕ) :
    ckAxisMonomial (n := n) (k + 1) 0 = 0 := by
  simp [ckAxisMonomial]

/-- `∂(x₀^{k+1}/(k+1)!) = (x₀ᵏ/k!) dx₀`. -/
theorem hasFDerivAt_ckAxisMonomial_succ (k : ℕ) (x : EuclideanPoint (n + 1)) :
    HasFDerivAt (ckAxisMonomial (k + 1))
      (ckAxisMonomial k x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0)
      x := by
  have h := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin (n + 1)) x).pow (k + 1)).mul_const
    ((Nat.factorial (k + 1) : ℝ)⁻¹)
  convert h using 1
  · funext y
    simp [ckAxisMonomial, div_eq_mul_inv]
  ext v
  simp only [ckAxisMonomial, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.add_sub_cancel]
  rw [nsmul_eq_mul]
  field_simp
  push_cast
  ring

/-- Multiplication of a test function by `x₀ᵏ/k!`. -/
def ckAxisMonomialMul (k : ℕ) :
    𝓓(euclideanOpens (n + 1), ℝ) →L[ℝ] 𝓓(euclideanOpens (n + 1), ℝ) :=
  TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) (contDiff_ckAxisMonomial k)

@[simp]
theorem ckAxisMonomialMul_apply (k : ℕ) (φ : 𝓓(euclideanOpens (n + 1), ℝ))
    (x : EuclideanPoint (n + 1)) :
    ckAxisMonomialMul k φ x = φ x * ckAxisMonomial k x :=
  rfl

/-- The Leibniz rule for `x₀ᵏ/k!` on test functions, in the direction `v`. -/
theorem lineDerivCLM_ckAxisMonomialMul_succ (k : ℕ) (v : EuclideanPoint (n + 1))
    (φ : 𝓓(euclideanOpens (n + 1), ℝ)) :
    TestFunction.lineDerivCLM ℝ v (ckAxisMonomialMul (k + 1) φ) =
      ckAxisMonomialMul (k + 1) (TestFunction.lineDerivCLM ℝ v φ) + v 0 • ckAxisMonomialMul k φ := by
  ext x
  have hφ : HasFDerivAt φ (fderiv ℝ φ x) x :=
    ((φ.contDiff.differentiable (by simp)) x).hasFDerivAt
  have hprod := (hφ.mul (hasFDerivAt_ckAxisMonomial_succ k x)).hasLineDerivAt v
  simp
  rw [show ⇑(ckAxisMonomialMul (k + 1) φ) = ⇑φ * ckAxisMonomial (k + 1) from rfl, hprod.lineDeriv,
    (hφ.hasLineDerivAt v).lineDeriv]
  simp
  ring

theorem ckOfFun_ckAxisMonomial_smul_apply {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrable (fun x => 𝔈 n (f x))) (k : ℕ) (φ : 𝓓(euclideanOpens (n + 1), ℝ)) :
    ckOfFun (fun x => ckAxisMonomial k x • f x) φ = ckOfFun f (ckAxisMonomialMul k φ) := by
  have hkf : LocallyIntegrable (fun x => 𝔈 n (ckAxisMonomial k x • f x)) := by
    have h := hf.continuous_smul (contDiff_ckAxisMonomial (n := n) k).continuous
    simp only [map_smul]
    exact h
  rw [ckOfFun_apply hkf, ckOfFun_apply hf]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [map_smul, ckAxisMonomialMul_apply, smul_smul]

/-- **The Leibniz step**: `D(x₀^{k+1}/(k+1)! T) = x₀^{k+1}/(k+1)! DT + x₀ᵏ/k! T` for `T` a locally
integrable function, both for the left and for the right operator. -/
theorem ckDistributionalDiracWith_ckOfFun_ckAxisMonomial_succ_apply
    (M : Fin n → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrable (fun x => 𝔈 n (f x))) (k : ℕ) (φ : 𝓓(euclideanOpens (n + 1), ℝ)) :
    ckDistributionalDiracWith M (ckOfFun (fun x => ckAxisMonomial (k + 1) x • f x)) φ =
      ckDistributionalDiracWith M (ckOfFun f) (ckAxisMonomialMul (k + 1) φ) +
        ckOfFun (fun x => ckAxisMonomial k x • f x) φ := by
  rw [ckDistributionalDiracWith_apply, ckDistributionalDiracWith_apply,
    lineDerivCLM_ckAxisMonomialMul_succ]
  have h0 : ∀ i : Fin n, (Pi.single i.succ (1 : ℝ) : EuclideanPoint (n + 1)) 0 = 0 :=
    fun i => Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm _
  simp only [ckOfFun_ckAxisMonomial_smul_apply hf, lineDerivCLM_ckAxisMonomialMul_succ, map_add,
    standardBasisVector, Pi.single_eq_same, h0, one_smul, zero_smul, add_zero]
  abel

/-- **The fundamental solution of `D^{k+1}`** `g_{k+1}(x) = (x₀ᵏ/k!) x̄ / (σ(Sⁿ) |x|^{n+1})`
[Bra76a, §3]. -/
def ckPolyFundamentalSolution (n k : ℕ) (x : EuclideanPoint (n + 1)) :
    EuclideanCliffordAlgebra n :=
  ckAxisMonomial k x • ckFundamentalSolution n x

/-- `g_{k+1} ∈ L¹_loc` [Bra76a, §3 (iii)]. -/
theorem locallyIntegrable_ckPolyFundamentalSolution (k : ℕ) :
    LocallyIntegrable (fun x => 𝔈 n (ckPolyFundamentalSolution n k x)) := by
  have h := locallyIntegrable_ckFundamentalSolution (n := n).continuous_smul
    (contDiff_ckAxisMonomial (n := n) k).continuous
  simp only [ckPolyFundamentalSolution, map_smul]
  exact h

theorem ckPolyFundamentalSolution_zero :
    ckPolyFundamentalSolution n 0 = ckFundamentalSolution n := by
  funext x
  simp [ckPolyFundamentalSolution]

/-- `D_M g_{k+2} = g_{k+1}` as distributions, once `D_M g₁ = δ`. -/
theorem ckDistributionalDiracWith_ckPolyFundamentalSolution_succ
    (M : Fin n → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n)
    (hM : ckDistributionalDiracWith M (ckOfFun (ckFundamentalSolution n)) = ckDelta n) (k : ℕ) :
    ckDistributionalDiracWith M (ckOfFun (ckPolyFundamentalSolution n (k + 1))) =
      ckOfFun (ckPolyFundamentalSolution n k) := by
  ext φ : 1
  change ckDistributionalDiracWith M
      (ckOfFun (fun x => ckAxisMonomial (k + 1) x • ckFundamentalSolution n x)) φ =
    ckOfFun (fun x => ckAxisMonomial k x • ckFundamentalSolution n x) φ
  rw [ckDistributionalDiracWith_ckOfFun_ckAxisMonomial_succ_apply M
      locallyIntegrable_ckFundamentalSolution, hM, ckDelta_apply, ckAxisMonomialMul_apply,
    ckAxisMonomial_succ_apply_zero, mul_zero, zero_smul, zero_add]

/-- `D_M^{k+1} g_{k+1} = δ`, once `D_M g₁ = δ`. -/
theorem ckDistributionalDiracWith_iterate_ckPolyFundamentalSolution
    (M : Fin n → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n)
    (hM : ckDistributionalDiracWith M (ckOfFun (ckFundamentalSolution n)) = ckDelta n) (k : ℕ) :
    (ckDistributionalDiracWith M)^[k + 1] (ckOfFun (ckPolyFundamentalSolution n k)) =
      ckDelta n := by
  induction k with
  | zero => simpa [ckPolyFundamentalSolution_zero] using hM
  | succ k ih =>
    rw [Function.iterate_succ_apply,
      ckDistributionalDiracWith_ckPolyFundamentalSolution_succ M hM, ih]

/-- **`D g_{k+2} = g_{k+1}`** [Bra76a, §3 (ii)], as distributions on all of `ℝ^{n+1}`. -/
theorem ckDistributionalDirac_ckPolyFundamentalSolution_succ (k : ℕ) :
    ckDistributionalDirac n (ckOfFun (ckPolyFundamentalSolution n (k + 1))) =
      ckOfFun (ckPolyFundamentalSolution n k) :=
  ckDistributionalDiracWith_ckPolyFundamentalSolution_succ _
    ckDistributionalDirac_ckFundamentalSolution k

/-- **`g_{k+2} D = g_{k+1}`** [Bra76a, §3 (ii)]. -/
theorem ckDistributionalRightDirac_ckPolyFundamentalSolution_succ (k : ℕ) :
    ckDistributionalRightDirac n (ckOfFun (ckPolyFundamentalSolution n (k + 1))) =
      ckOfFun (ckPolyFundamentalSolution n k) :=
  ckDistributionalDiracWith_ckPolyFundamentalSolution_succ _
    ckDistributionalRightDirac_ckFundamentalSolution k

/-- **`D^{k+1} g_{k+1} = δ`** [Bra76a, §3]: `g_{k+1}` is a fundamental solution of `D^{k+1}`. -/
theorem ckDistributionalDirac_iterate_ckPolyFundamentalSolution (k : ℕ) :
    (ckDistributionalDirac n)^[k + 1] (ckOfFun (ckPolyFundamentalSolution n k)) = ckDelta n :=
  ckDistributionalDiracWith_iterate_ckPolyFundamentalSolution _
    ckDistributionalDirac_ckFundamentalSolution k

/-- **`g_{k+1} D^{k+1} = δ`** [Bra76a, §3]. -/
theorem ckDistributionalRightDirac_iterate_ckPolyFundamentalSolution (k : ℕ) :
    (ckDistributionalRightDirac n)^[k + 1] (ckOfFun (ckPolyFundamentalSolution n k)) =
      ckDelta n :=
  ckDistributionalDiracWith_iterate_ckPolyFundamentalSolution _
    ckDistributionalRightDirac_ckFundamentalSolution k

end CliffordAnalysis

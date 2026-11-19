/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.FueterCombinationSums
public import CliffordAnalysis.AnalyticFunctional.SphericalKernelGegenbauer

/-!
# The expansions (13.2) and (13.4) of the spherical kernel

[BDS82, 13.2, p. 103] writes the expansions of the kernel
`s(y, u) = E(y − 1/u) |u|^{1−m} D̄_u/(1 − m)` of the spherical transform through the Fueter
polynomials `V_{l₁…l_k}` and the derivatives `W_{l₁…l_k}` of the Cauchy kernel: for `|u| |y| > 1`

`s(y, u) = ∑ₖ ∑_{(l₁,…,l_k)} W_{l₁…l_k}(y) V_{l₁…l_k}(1/u) |u|^{1−m} D̄_u/(1 − m)`  (13.2)

and for `|u| |y| < 1`

`−s(y, u) = ∑ₖ ∑_{(l₁,…,l_k)} V_{l₁…l_k}(y) W_{l₁…l_k}(1/u) |u|^{1−m} D̄_u/(1 − m)`  (13.4).

The library has the kernel and its expansions in the Laurent kernels `qₖ` in the vector model
`ℝ^{n+1}` with `Cl_{0,n+1}` (`hasSum_sphericalKernel`, `hasSum_sphericalKernel_outer`,
`Harmonic/SphericalTransformIntegral.lean`), and the Fueter expansions (11.10)–(11.11) of the Cauchy
kernel in the model `ℝ × ℝⁿ` with `Cl_{0,n}` and `∂₀ + D`, where the `V` and `W` live
(`FunctionTheory/CauchyKernelFueterExpansion.lean`, `FunctionTheory/FueterCombinationSums.lean`).
This file relates the two models and proves (13.2) and (13.4) with the products `W V` and `V W`.

## Main results

* `ckToVector` — the linear map `Φ(a) = ē₀ θ(a)` from `Cl_{0,n}` to `Cl_{0,n+1}`, `θ` the
  algebra isomorphism `eⱼ ↦ e₀ eⱼ` of `Cl_{0,n}` onto `Cl⁺_{0,n+1}` (`ckVectorAlgHom`, from
  `euclideanEvenEquiv`), `ē₀ = −e₀`; it is injective (`ckToVector_injective`), and the point
  `(x₀, x)` of `ℝ × ℝⁿ` is the point `(x₀, x₁, …, xₙ)` of `ℝ^{n+1}` (`(ckPointEquiv n).symm`).
* `ckToVector_ckCauchyKernel` — `Φ(x̄/|x|^{n+1}) = σ E(x)`, `E(x) = −σ⁻¹ x/|x|^{n+1}` the Cauchy
  kernel of `ℝ^{n+1}`, `σ = ω_{m+1}`.
* `ckToVector_sum_fueter_mul`, `ckToVector_sum_mul_fueter` — **the terms of (11.10) and (11.11)
  in the vector model**: for `y ≠ 0`,
  `Φ(∑_{|α| = k} V_α(x) W_α(y)) = Φ(∑_{|α| = k} W_α(y) V_α(x)) = σ Tₖ(y, x)`, `Tₖ` the `k`-th
  term of the expansion (11.8) of `E(y − x)` (`outerKernel`); with `K_{k,m+1,y}`
  (`ckToVector_sum_fueter_mul_eq_cauchyKernelK`) this is the identification
  `ω_{m+1}⁻¹ C(k+m−1, k+1) |y|^{−(m+k)} K_{k,m+1,y}(x) = ∑_l V_l(x) W_l(y)` of [BDS82, 11.4.3,
  p. 79] across the two models.
* `laurentKernel_eq_neg_ckToVector` — `qₖ(x, y) = −Φ(∑_{|α| = k} W_α(y) V_α(x))`.
* `hasSum_sphericalKernel_fueter` — **the expansion (13.2)**: for `u ≠ 0`, `|u| |y| > 1`, `x` the
  point `u/|u|²` and `y` read in `ℝ × ℝᵐ`, `m = n ≥ 2`,
  `s(y, u) = ∑ₖ −((m + 2k − 1)/(m − 1)) ω_{m+1}⁻¹ |u|^{−(m+1)} Φ(∑_{|α| = k} W_α(y) V_α(x)) u`.
* `hasSum_neg_sphericalKernel_fueter` — **the expansion (13.4)**: for `u ≠ 0`, `|u| |y| < 1`,
  `−s(y, u) = ∑ₖ ((m + 2k + 1)/(m − 1)) ω_{m+1}⁻¹ |u|^{−(m+1)} Φ(∑_{|α| = k} V_α(y) W_α(x)) u`.

## The argument

`θ(x̄) = x₀ − e₀ x = −e₀ (x₀e₀ + x)` and `e₀² = −1` give `Φ(x̄) = −(x₀e₀ + x)`, so
`Φ(x̄/|x|^{n+1}) = −x/|x|^{n+1} = σ E(x)`. The `k`-th Taylor term at `0` of `u ↦ E(y − u)` in the
CK model is the `k`-th iterated derivative of its coordinates; composing on the left with the
coordinate form of `Φ` and on the right with `(x₀, x) ↦ (x₀, x₁, …, xₙ)` turns it into the
`k`-th iterated derivative of `E` at `y` in the direction `−x`, which is `k! Tₖ(y, x)`
(`ckToVector_ckTaylorTerm_ckCauchyKernel_sub`); the sums over combinations are `1/k!` times that
Taylor term (`sum_ckFueterSymmetrized_mul_ckSpatialPartialWord`). (13.2) and (13.4) are then
`hasSum_sphericalKernel` and `hasSum_sphericalKernel_outer` with `qₖ(x, y)` and `qₖ(y, x)`
rewritten through `laurentKernel_eq_neg_ckToVector`, as (13.1) and (13.3) are rewritten through
`K_{k,m+1,y}` in `AnalyticFunctional/SphericalKernelGegenbauer.lean`.

## Deviations

The source works with paravectors `x₀ + x` in `Cl_{0,m}`, where the `V`, the `W` and the kernel
`s(y, u)` all live. Here `s(y, u)` is the library's kernel in the vector model `ℝ^{n+1}`, `m = n`,
with `1/u` read as `u/|u|²` and `D̄_u` as `−D_r`, as in `Harmonic/SphericalTransformIntegral.lean`,
and the products `W V`, `V W` are taken in the CK model and carried to `Cl_{0,n+1}` by `Φ`; the
point `u/|u|²` of the vector model is the CK point `(u₀, u₁, …, uₘ)/|u|²`, the paravector `u/|u|²`,
not the source's `1/u = ū/|u|²`. The operator `|u|^{1−m} D̄_u/(1 − m)` is carried out on each term,
which gives the factors `−(m + 2k − 1)/(m − 1)` and `(m + 2k + 1)/(m − 1)` and the right factor
`|u|^{−(m+1)} u` (the signs of the library's (13.1) and (13.3)). The Cauchy kernel `x̄/|x|^{n+1}` of
the CK model lacks the source's factor `1/ω_{m+1}`, which appears here as `ω_{m+1}⁻¹`. The sums run
over combinations `α`, `|α| = k`, with the source's `V_α = CK(x^α/α!)` (`ckBookFueterPolynomial`)
and `W_α(y) = (−1)^{|α|} ∂^α E(y)` (`ckCauchyKernelMultiDeriv`), as in
`FunctionTheory/FueterCombinationSums.lean`. The series are stated pointwise, in coordinates; their
normal convergence is not stated here (in one variable at a time,
`exists_summable_norm_sphericalKernelTerm_le`, `exists_summable_norm_sphericalKernelOuterTerm_le`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "ι'" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-! ## From the CK model to the vector model -/

/-- The point `(x₀, x)` of `ℝ × ℝⁿ` as the point `(x₀, x₁, …, xₙ)` of `ℝ^{n+1}`. -/
@[deprecated "use `(ckPointEquiv n).symm`" (since := "2026-11-18")]
def ckVectorPoint (n : ℕ) : (ℝ × EuclideanPoint n) ≃L[ℝ] EuclideanPoint (n + 1) :=
  (ckPointEquiv n).symm

@[deprecated (since := "2026-11-18")] alias ckVectorPoint_apply := ckPointEquiv_symm_apply

/-- The generator `e₀` of `Cl_{0,n+1}`. -/
def ckAxisGen (n : ℕ) : EuclideanCliffordAlgebra (n + 1) :=
  CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (Fin.cons 1 0)

theorem ckAxisGen_mul_self : ckAxisGen n * ckAxisGen n = -1 :=
  ι_mul_ι_self_of_unit (by simp [Fin.sum_univ_succ])

/-- **`Cl_{0,n} → Cl_{0,n+1}`, `eⱼ ↦ e₀ e_j`**: the isomorphism of `Cl_{0,n}` onto the even
subalgebra `Cl⁺_{0,n+1}` (`euclideanEvenEquiv`), as an algebra map into `Cl_{0,n+1}`. -/
def ckVectorAlgHom (n : ℕ) :
    EuclideanCliffordAlgebra n →ₐ[ℝ] EuclideanCliffordAlgebra (n + 1) :=
  (CliffordAlgebra.even (euclideanQuadraticForm (n + 1))).val.comp
    (euclideanEvenEquiv n).toAlgHom

theorem ckVectorAlgHom_ι (v : EuclideanPoint n) :
    ckVectorAlgHom n (CliffordAlgebra.ι (euclideanQuadraticForm n) v) =
      ckAxisGen n * ι' (Fin.cons 0 v) :=
  euclideanEvenEquiv_ι n v

theorem ckVectorAlgHom_injective : Function.Injective (ckVectorAlgHom n) :=
  Subtype.val_injective.comp (euclideanEvenEquiv n).injective

/-- **The CK model read in the vector model**: `Φ(a) = ē₀ θ(a) = −e₀ θ(a)`, `θ` the algebra map
`eⱼ ↦ e₀ eⱼ` of `Cl_{0,n}` onto `Cl⁺_{0,n+1}` (`ckVectorAlgHom`). It carries the conjugate
paravector `x̄ = x₀ − x` to `−(x₀e₀ + x)` (`ckToVector_ckParavectorConj`) and the Cauchy kernel
`x̄/|x|^{n+1}` of `∂₀ + D` to `σ E(x)`, `E` the Cauchy kernel of `ℝ^{n+1}`
(`ckToVector_ckCauchyKernel`). -/
def ckToVector (n : ℕ) :
    EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra (n + 1) :=
  (LinearMap.mulLeft ℝ (-ckAxisGen n)).comp (ckVectorAlgHom n).toLinearMap

theorem ckToVector_apply (a : EuclideanCliffordAlgebra n) :
    ckToVector n a = -(ckAxisGen n * ckVectorAlgHom n a) := by
  simp [ckToVector]

theorem ckToVector_injective : Function.Injective (ckToVector n) := by
  intro a b h
  rw [ckToVector_apply, ckToVector_apply, neg_inj] at h
  have h' := congrArg (ckAxisGen n * ·) h
  simp only [← mul_assoc, ckAxisGen_mul_self, neg_one_mul, neg_inj] at h'
  exact ckVectorAlgHom_injective h'

/-- `ι(x₀, x) = x₀ e₀ + ι(0, x)`. -/
theorem ι_ckPointEquiv_symm (p : ℝ × EuclideanPoint n) :
    ι' ((ckPointEquiv n).symm p) = p.1 • ckAxisGen n + ι' (Fin.cons 0 p.2) := by
  rw [ckAxisGen, ← map_smul, ← map_add, ckPointEquiv_symm_apply]
  congr 1
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

@[deprecated (since := "2026-11-18")] alias ι_ckVectorPoint := ι_ckPointEquiv_symm

/-- **`Φ(x̄) = −(x₀ e₀ + x)`**. -/
theorem ckToVector_ckParavectorConj (p : ℝ × EuclideanPoint n) :
    ckToVector n (ckParavectorConj p) = -ι' ((ckPointEquiv n).symm p) := by
  rw [ckToVector_apply, ckParavectorConj, map_sub, AlgHom.commutes, ckVectorAlgHom_ι,
    ι_ckPointEquiv_symm, Algebra.algebraMap_eq_smul_one, mul_sub, mul_smul_comm, mul_one,
    ← mul_assoc, ckAxisGen_mul_self, neg_one_mul]
  abel

/-- `|x|² = x₀² + |x|²` in both models. -/
theorem ckNormSq_eq_euclideanNormSq (p : ℝ × EuclideanPoint n) :
    ckNormSq p = euclideanNormSq ((ckPointEquiv n).symm p) := by
  simp [ckNormSq, euclideanNormSq, ckPointEquiv_symm_apply, Fin.sum_univ_succ]

@[deprecated (since := "2026-11-18")]
alias ckSqNorm_eq_euclideanNormSq := ckNormSq_eq_euclideanNormSq

/-- `Φ(x̄/|x|^{n+1}) = −x/|x|^{n+1}`, the Cauchy kernel of `ℝ^{n+1}` without `−σ⁻¹`. -/
theorem ckToVector_ckCauchyKernel_eq_neg (p : ℝ × EuclideanPoint n) :
    ckToVector n (ckCauchyKernel n p) = -cauchyKernel (n + 1) ((ckPointEquiv n).symm p) := by
  rw [ckCauchyKernel_eq_smul_conj, map_smul, ckToVector_ckParavectorConj, cauchyKernel_eq_smul_ι,
    ckNormSq_eq_euclideanNormSq, smul_neg]
  push_cast
  rfl

private theorem sphereMeasure_real_univ_succ_ne_zero : (sphereMeasure (n + 1)).real univ ≠ 0 :=
  (sphereMeasure_real_univ_pos n.succ_pos).ne'

/-- **`Φ(x̄/|x|^{n+1}) = σ E(x)`**: the Cauchy kernel of `∂₀ + D`, without the factor `1/σ`, goes
to `σ` times the Cauchy kernel `E(x) = −σ⁻¹ x/|x|^{n+1}` of `ℝ^{n+1}`, `σ = σ(Sⁿ)`. -/
theorem ckToVector_ckCauchyKernel (p : ℝ × EuclideanPoint n) :
    ckToVector n (ckCauchyKernel n p) =
      (sphereMeasure (n + 1)).real univ • fundamentalSolution (n + 1) ((ckPointEquiv n).symm p) := by
  rw [ckToVector_ckCauchyKernel_eq_neg, fundamentalSolution, smul_smul, mul_neg,
    mul_inv_cancel₀ sphereMeasure_real_univ_succ_ne_zero, neg_one_smul]

/-- `(ckSpaceEquiv n).symm` of the CK point of `z ∈ ℝ^{n+1}` is `z` in mathlib's model. -/
theorem ckSpaceEquiv_symm_ckPointEquiv (z : EuclideanPoint (n + 1)) :
    (ckSpaceEquiv n).symm (ckPointEquiv n z) = (euclideanSpaceEquiv (n + 1)).symm z := by
  rw [ckSpaceEquiv, ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_apply_apply]

@[deprecated (since := "2026-11-18")]
alias ckSpaceEquiv_symm_ckVectorPoint_symm := ckSpaceEquiv_symm_ckPointEquiv

theorem euclideanSpaceEquiv_symm_ckPointEquiv_symm (p : ℝ × EuclideanPoint n) :
    (euclideanSpaceEquiv (n + 1)).symm ((ckPointEquiv n).symm p) = (ckSpaceEquiv n).symm p := by
  rw [ckSpaceEquiv, ContinuousLinearEquiv.symm_trans_apply]

@[deprecated (since := "2026-11-18")]
alias euclideanSpaceEquiv_symm_ckVectorPoint := euclideanSpaceEquiv_symm_ckPointEquiv_symm

/-! ## The terms of the expansion of the Cauchy kernel in the two models -/

/-- **The Taylor terms of `E(y − ·)` in the two models**, `n ≥ 1`, `y ≠ 0`: `Φ` carries the
`k`-th Taylor term at `0` of `u ↦ x̄/|x|^{n+1}` at `y − u` to `σ k!` times the `k`-th term
`outerKernel` of the expansion (11.8) of `E(y − x)` in `ℝ^{n+1}`. The two are iterated derivatives
of the same function, read through the linear maps `Φ` and `(x₀, x) ↦ (x₀, x₁, …, xₙ)`. -/
theorem ckToVector_ckTaylorTerm_ckCauchyKernel_sub (hn : 1 ≤ n) {q : ℝ × EuclideanPoint n}
    (hq : q ≠ 0) (k : ℕ) (p : ℝ × EuclideanPoint n) :
    ckToVector n (ckTaylorTerm (fun u => ckCauchyKernel n (q - u)) 0 k p) =
      ((sphereMeasure (n + 1)).real univ * k.factorial) •
        outerKernel n k ((ckPointEquiv n).symm q) ((ckPointEquiv n).symm p) := by
  have hσ := sphereMeasure_real_univ_succ_ne_zero (n := n)
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  set Φc : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates (n + 1) :=
    LinearMap.toContinuousLinearMap
      ((𝔈 (n + 1)).toLinearMap ∘ₗ ckToVector n ∘ₗ (𝔈 n).symm.toLinearMap) with hΦc
  set ψ : (ℝ × EuclideanPoint n) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := (ckSpaceEquiv n).symm
  set ν : (ℝ × EuclideanPoint n) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ψ.trans (ContinuousLinearEquiv.neg ℝ)
  set G := cliffordCoordinatesL2 (cauchyKernel (n + 1))
  set H : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordCoordinates (n + 1) :=
    fun w => G (ψ q + w)
  set F := ckCoordinates fun u => ckCauchyKernel n (q - u)
  have hfun : Φc ∘ F = -(H ∘ ν) := by
    funext u
    simp only [Function.comp_apply, Pi.neg_apply, hΦc, F, H, G, ν, ckCoordinates,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, ckToVector_ckCauchyKernel_eq_neg, map_neg,
      cliffordCoordinatesL2, cliffordCoordinates_apply, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.neg_apply]
    rw [← sub_eq_add_neg, ← map_sub]
    rfl
  have h1 : iteratedFDeriv ℝ k (Φc ∘ F) 0 =
      Φc.compContinuousMultilinearMap (iteratedFDeriv ℝ k F 0) :=
    Φc.iteratedFDeriv_comp_left (analyticAt_ckCoordinates_ckCauchyKernel_sub hn hq).contDiffAt
      le_rfl
  have h3 : iteratedFDeriv ℝ k (H ∘ ν) 0 =
      (iteratedFDeriv ℝ k H (ν 0)).compContinuousLinearMap fun _ => (ν : _ →L[ℝ] _) := by
    simp only [← iteratedFDerivWithin_univ]
    have h := ν.iteratedFDerivWithin_comp_right H uniqueDiffOn_univ (Set.mem_univ (ν 0)) k
    rwa [Set.preimage_univ] at h
  have h4 : iteratedFDeriv ℝ k H (ν 0) = iteratedFDeriv ℝ k G (ψ q) := by
    simp only [H, iteratedFDeriv_comp_add_left, map_zero, add_zero]
  have hmain := congrArg (fun T => T fun _ => p) h1
  rw [hfun, iteratedFDeriv_neg_apply, h3, h4] at hmain
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    neg_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe] at hmain
  apply (𝔈 (n + 1)).injective
  have hL : 𝔈 (n + 1) (ckToVector n (ckTaylorTerm (fun u => ckCauchyKernel n (q - u)) 0 k p)) =
      Φc (iteratedFDeriv ℝ k F 0 fun _ => p) := by
    simp [hΦc, ckTaylorTerm, F]
  rw [hL, ← hmain, map_smul, euclideanCliffordCoordinateEquiv_outerKernel,
    euclideanSpaceEquiv_symm_ckPointEquiv_symm, euclideanSpaceEquiv_symm_ckPointEquiv_symm, laurentKernel,
    cliffordCoordinatesL2_cliffordTaylorTerm, smul_smul, smul_smul]
  simp only [ν, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.neg_apply]
  rw [show (sphereMeasure (n + 1)).real univ * (k.factorial : ℝ) *
      -((sphereMeasure (n + 1)).real univ)⁻¹ * ((k.factorial : ℝ))⁻¹ = -1 by
    field_simp, neg_one_smul]

/-- `∑_{|α| = k} V_α(x) W_α(y)` is `1/k!` times the `k`-th Taylor term of `E(y − ·)`. -/
theorem sum_ckBookFueterPolynomial_mul_eq_ckTaylorTerm (hn : 1 ≤ n) {q : ℝ × EuclideanPoint n}
    (hq : q ≠ 0) (k : ℕ) (p : ℝ × EuclideanPoint n) :
    ∑ α ∈ ckWordExponents n k,
        ckRealize n (ckBookFueterPolynomial α) p * ckCauchyKernelMultiDeriv q α =
      ((k.factorial : ℝ))⁻¹ • ckTaylorTerm (fun u => ckCauchyKernel n (q - u)) 0 k p := by
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  rw [ckTaylorTerm_ckCauchyKernel_sub hn hq]
  simp only [ckCauchyKernelDeriv]
  rw [sum_ckFueterSymmetrized_mul_ckSpatialPartialWord
    (analyticAt_ckCoordinates_ckCauchyKernel_sub hn hq), smul_smul, inv_mul_cancel₀ hk, one_smul]
  rfl

/-- `∑_{|α| = k} W_α(y) V_α(x)` is `1/k!` times the `k`-th Taylor term of `E(y − ·)`. -/
theorem sum_ckCauchyKernelMultiDeriv_mul_eq_ckTaylorTerm (hn : 1 ≤ n)
    {q : ℝ × EuclideanPoint n} (hq : q ≠ 0) (k : ℕ) (p : ℝ × EuclideanPoint n) :
    ∑ α ∈ ckWordExponents n k,
        ckCauchyKernelMultiDeriv q α * ckRealize n (ckBookFueterPolynomial α) p =
      ((k.factorial : ℝ))⁻¹ • ckTaylorTerm (fun u => ckCauchyKernel n (q - u)) 0 k p := by
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  rw [ckTaylorTerm_ckCauchyKernel_sub hn hq, sum_fueter_mul_ckCauchyKernelDeriv_comm hn hq]
  simp only [ckCauchyKernelDeriv]
  rw [sum_ckSpatialPartialWord_mul_ckFueterSymmetrized
    (analyticAt_ckCoordinates_ckCauchyKernel_sub hn hq), smul_smul, inv_mul_cancel₀ hk, one_smul]
  rfl

/-- **The terms of (11.10) in the vector model** [BDS82, 11.4.2, (11.8), (11.10), p. 78; 11.4.3,
p. 79], `n ≥ 1`, `y ≠ 0`: `Φ(∑_{|α| = k} V_α(x) W_α(y)) = σ T_k(y, x)`, `T_k = outerKernel` the
`k`-th term of the expansion (11.8) of `E(y − x)` in `ℝ^{n+1}`, `σ = ω_{m+1}`. -/
theorem ckToVector_sum_fueter_mul (hn : 1 ≤ n) {q : ℝ × EuclideanPoint n} (hq : q ≠ 0) (k : ℕ)
    (p : ℝ × EuclideanPoint n) :
    ckToVector n (∑ α ∈ ckWordExponents n k,
        ckRealize n (ckBookFueterPolynomial α) p * ckCauchyKernelMultiDeriv q α) =
      (sphereMeasure (n + 1)).real univ •
        outerKernel n k ((ckPointEquiv n).symm q) ((ckPointEquiv n).symm p) := by
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  rw [sum_ckBookFueterPolynomial_mul_eq_ckTaylorTerm hn hq, map_smul,
    ckToVector_ckTaylorTerm_ckCauchyKernel_sub hn hq, smul_smul]
  congr 1
  field_simp

/-- **The terms of (11.11) in the vector model** [BDS82, 11.4.2, (11.8), (11.11), p. 78; 11.4.3,
p. 79], `n ≥ 1`, `y ≠ 0`: `Φ(∑_{|α| = k} W_α(y) V_α(x)) = σ T_k(y, x)`. -/
theorem ckToVector_sum_mul_fueter (hn : 1 ≤ n) {q : ℝ × EuclideanPoint n} (hq : q ≠ 0) (k : ℕ)
    (p : ℝ × EuclideanPoint n) :
    ckToVector n (∑ α ∈ ckWordExponents n k,
        ckCauchyKernelMultiDeriv q α * ckRealize n (ckBookFueterPolynomial α) p) =
      (sphereMeasure (n + 1)).real univ •
        outerKernel n k ((ckPointEquiv n).symm q) ((ckPointEquiv n).symm p) := by
  rw [sum_ckCauchyKernelMultiDeriv_mul_eq_ckTaylorTerm hn hq,
    ← sum_ckBookFueterPolynomial_mul_eq_ckTaylorTerm hn hq, ckToVector_sum_fueter_mul hn hq]

theorem ckPointEquiv_symm_ne_zero {q : ℝ × EuclideanPoint n} (hq : q ≠ 0) : (ckPointEquiv n).symm q ≠ 0 :=
  fun h => hq ((ckPointEquiv n).symm.injective (h.trans (map_zero _).symm))

@[deprecated (since := "2026-11-18")] alias ckVectorPoint_ne_zero := ckPointEquiv_symm_ne_zero

/-- **`∑_{|α| = k} V_α(x) W_α(y)` through `K_{k,m+1,y}`** [BDS82, 11.4.3, p. 79], `m = n ≥ 2`,
`y ≠ 0`: `Φ(∑_{|α| = k} V_α(x) W_α(y)) = C(k+m−1, k+1) |y|^{−(m+k)} K_{k,m+1,y}(x)`, the source's
`ω_{m+1}⁻¹ C(k+m−1, k+1) |y|^{−(m+k)} K_{k,m+1,y}(x) = ∑_l V_l(x) W_l(y)` with the factor
`ω_{m+1}⁻¹` of the source's Cauchy kernel, absent from `x̄/|x|^{n+1}`. -/
theorem ckToVector_sum_fueter_mul_eq_cauchyKernelK (hn : 2 ≤ n) {q : ℝ × EuclideanPoint n}
    (hq : q ≠ 0) (k : ℕ) (p : ℝ × EuclideanPoint n) :
    ckToVector n (∑ α ∈ ckWordExponents n k,
        ckRealize n (ckBookFueterPolynomial α) p * ckCauchyKernelMultiDeriv q α) =
      (((k + n - 1).choose (k + 1) : ℝ) * (euclideanNorm ((ckPointEquiv n).symm q) ^ (n + k))⁻¹) •
        cauchyKernelK n k ((ckPointEquiv n).symm q) ((ckPointEquiv n).symm p) := by
  have hσ := sphereMeasure_real_univ_succ_ne_zero (n := n)
  rw [ckToVector_sum_fueter_mul (by omega) hq,
    outerKernel_eq_cauchyKernelK hn (ckPointEquiv_symm_ne_zero hq), smul_smul]
  congr 1
  field_simp

/-- **`qₖ` through the Fueter polynomials**, `n ≥ 1`, `y ≠ 0`: the Laurent kernel
`qₖ(x, y)` of `ℝ^{n+1}` is `−Φ(∑_{|α| = k} W_α(y) V_α(x))`, in coordinates. -/
theorem laurentKernel_eq_neg_ckToVector (hn : 1 ≤ n) {q : ℝ × EuclideanPoint n} (hq : q ≠ 0)
    (k : ℕ) (p : ℝ × EuclideanPoint n) :
    laurentKernel (n + 1) k ((ckSpaceEquiv n).symm p) ((ckSpaceEquiv n).symm q) =
      -𝔈 (n + 1) (ckToVector n (∑ α ∈ ckWordExponents n k,
        ckCauchyKernelMultiDeriv q α * ckRealize n (ckBookFueterPolynomial α) p)) := by
  rw [ckToVector_sum_mul_fueter hn hq, map_smul, euclideanCliffordCoordinateEquiv_outerKernel,
    euclideanSpaceEquiv_symm_ckPointEquiv_symm, euclideanSpaceEquiv_symm_ckPointEquiv_symm, smul_smul,
    mul_neg, mul_inv_cancel₀ sphereMeasure_real_univ_succ_ne_zero, neg_one_smul, neg_neg]

/-! ## The expansions (13.2) and (13.4) -/

/-- **The expansion (13.2) of the spherical kernel** [BDS82, 13.2, (13.2), p. 103], `m = n ≥ 2`:
for `u ≠ 0` and `|u| |y| > 1`, with `x` the CK point of `u/|u|²` and `y` read in `ℝ × ℝᵐ`,
`s(y, u) = ∑ₖ −((m + 2k − 1)/(m − 1)) ω_{m+1}⁻¹ |u|^{−(m+1)} Φ(∑_{|α| = k} W_α(y) V_α(x)) u`,
in coordinates: the `k`-th term of (13.2),
`∑_{(l₁,…,l_k)} W_{l₁…l_k}(y) V_{l₁…l_k}(1/u) |u|^{1−m} D̄_u/(1 − m)`, with the operator carried
out, the source's `W` carrying the factor `ω_{m+1}⁻¹` of its Cauchy kernel. -/
theorem hasSum_sphericalKernel_fueter (hn : 2 ≤ n) {y u : EuclideanPoint (n + 1)}
    (hu : u ≠ 0) (hyu : 1 < euclideanNorm u * euclideanNorm y) :
    HasSum (fun k : ℕ => 𝔈 (n + 1) ((-(((n : ℝ) - 1 + 2 * k) / ((n : ℝ) - 1) *
        ((sphereMeasure (n + 1)).real univ)⁻¹ * (euclideanNorm u ^ (n + 1))⁻¹)) •
        (ckToVector n (∑ α ∈ ckWordExponents n k,
          ckCauchyKernelMultiDeriv (ckPointEquiv n y) α *
            ckRealize n (ckBookFueterPolynomial α) (ckPointEquiv n (inversionMap u))) *
          ι' u)))
      (𝔈 (n + 1) (sphericalKernel (n + 1) y u)) := by
  have hy : ckPointEquiv n y ≠ 0 := fun h => by
    obtain rfl : y = 0 := (map_eq_zero_iff _ (ckPointEquiv n).injective).1 h
    have h0 : euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 := by
      rw [← norm_euclideanSpaceEquiv_symm, map_zero, norm_zero]
    norm_num [h0] at hyu
  have h := hasSum_sphericalKernel (n := n + 1) (by omega) hu
    ((euclideanNorm_inversionMap_lt_iff hu).2 hyu)
  convert h using 1
  funext k
  rw [← ckSpaceEquiv_symm_ckPointEquiv (inversionMap u),
    ← ckSpaceEquiv_symm_ckPointEquiv y, laurentKernel_eq_neg_ckToVector (by omega) hy,
    ContinuousLinearMap.map_neg, neg_apply, cliffordMulCoord_apply,
    euclideanNormSq_rpow_neg_half, smul_neg, ← map_smul, ← map_neg, ← neg_smul]
  congr 2
  push_cast
  ring

/-- **The expansion (13.4) of the spherical kernel** [BDS82, 13.2, (13.4), p. 103], `m = n ≥ 2`:
for `u ≠ 0` and `|u| |y| < 1`, with `x` the CK point of `u/|u|²` and `y` read in `ℝ × ℝᵐ`,
`−s(y, u) = ∑ₖ ((m + 2k + 1)/(m − 1)) ω_{m+1}⁻¹ |u|^{−(m+1)} Φ(∑_{|α| = k} V_α(y) W_α(x)) u`,
in coordinates: the `k`-th term of (13.4),
`∑_{(l₁,…,l_k)} V_{l₁…l_k}(y) W_{l₁…l_k}(1/u) |u|^{1−m} D̄_u/(1 − m)`, with the operator carried
out. -/
theorem hasSum_neg_sphericalKernel_fueter (hn : 2 ≤ n) {y u : EuclideanPoint (n + 1)}
    (hu : u ≠ 0) (hyu : euclideanNorm u * euclideanNorm y < 1) :
    HasSum (fun k : ℕ => 𝔈 (n + 1) (((((n : ℝ) + 1 + 2 * k) / ((n : ℝ) - 1) *
        ((sphereMeasure (n + 1)).real univ)⁻¹ * (euclideanNorm u ^ (n + 1))⁻¹)) •
        (ckToVector n (∑ α ∈ ckWordExponents n k,
          ckRealize n (ckBookFueterPolynomial α) (ckPointEquiv n y) *
            ckCauchyKernelMultiDeriv (ckPointEquiv n (inversionMap u)) α) *
          ι' u)))
      (𝔈 (n + 1) (-sphericalKernel (n + 1) y u)) := by
  have hx : ckPointEquiv n (inversionMap u) ≠ 0 := fun h =>
    inversionMap_ne_zero hu ((map_eq_zero_iff _ (ckPointEquiv n).injective).1 h)
  have h := (hasSum_sphericalKernel_outer (n := n + 1) (by omega) hu
    ((lt_euclideanNorm_inversionMap_iff hu).2 hyu)).neg
  rw [← map_neg] at h
  convert h using 1
  funext k
  rw [← ckSpaceEquiv_symm_ckPointEquiv (inversionMap u),
    ← ckSpaceEquiv_symm_ckPointEquiv y, laurentKernel_eq_neg_ckToVector (by omega) hx,
    sum_ckCauchyKernelMultiDeriv_mul_eq_ckTaylorTerm (by omega) hx,
    ← sum_ckBookFueterPolynomial_mul_eq_ckTaylorTerm (by omega) hx,
    ContinuousLinearMap.map_neg, neg_apply, cliffordMulCoord_apply,
    euclideanNormSq_rpow_neg_half, smul_neg, neg_neg, ← map_smul]
  congr 2
  push_cast
  ring

end CliffordAnalysis

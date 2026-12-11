/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.UnitarySpin
public import CliffordAnalysis.Hermitian.SmoothConstants

/-!
# The action `L(s)` of `Ũ(n)` commutes with `∂_z` and `∂_z†`

[BDeSS08b, §3.2, Theorem 1]: for `s ∈ Spin(2n)` the `l`-representation acts on functions by

  `L(s)[g](X) = s g(s̄ X s)`,

here on the smooth `ℂ_{2n}`-valued functions of `smoothDiracWeylC (n + n)`, the point `s̄ X s` being
`A_s ξ` for the conjugation matrix `A_s = spinMatrix s` (`ι (A_s y) = s̄ y s`,
`ι_matPt_spinMatrix`). The theorem: for `s ∈ Ũ(n)`, `[∂_z, L(s)] = 0 = [∂_z†, L(s)]`
(`hDirac_comm_smoothSpinL`, `hDiracDagger_comm_smoothSpinL`).

* `smoothSubstOp a A` — `g ↦ a · g(A ·)`, with the chain rule
  `∂ₖ(a · g(A ·)) = ∑_c A_{ck} a · (∂_c g)(A ·)` (`D_smoothSubstOp_apply`);
* `sum_mul_D_mul_smoothSubstOp` — a first-order operator `∑ₖ λₖ ∂ₖ` with constant coefficients
  `λₖ ∈ ℂ_m` satisfies `(∑ λₖ ∂ₖ)(a · g(A ·)) = b · ((∑ μ_c ∂_c) g)(A ·)` once
  `∑ₖ A_{ck} λₖ a = b μ_c` for every `c`;
* `∂_z = ∑ₖ ρ(eₖ) ∂ₖ` for the linear map `ρ(x) = −½ ∑ⱼ (𝔣ⱼ x + x 𝔣ⱼ) 𝔣ⱼ†` (`hSymbol`), which kills
  `ℂΛₙ¹` and is `−½` on `ℂΛₙ†¹`; and `∂_z† = ∑ₖ ρ†(eₖ) ∂ₖ` for `ρ†(x) = ½ ∑ⱼ (𝔣ⱼ† x + x 𝔣ⱼ†) 𝔣ⱼ`
  (`hSymbolDagger`), `½` on `ℂΛₙ¹` and `0` on `ℂΛₙ†¹`;
* Lemma 11 (`h(s)` keeps `ℂΛₙ¹` and `ℂΛₙ†¹`) makes `ρ` and `ρ†` commute with `h(s) : x ↦ s x s̄` on
  vectors (`hSymbol_conj_G`), which with the rows `s eₖ s̄ = ∑ (A_s)_{kc} e_c` of the conjugation
  matrix is the hypothesis of the previous item for `a = b = s`, `λ = μ = ρ ∘ e`.
-/

@[expose] public section

noncomputable section

open TensorProduct ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem

open scoped ContDiff

namespace CliffordAnalysis

variable {m n : ℕ}

/-! ## A linear change of variables on smooth functions -/

/-- The point `A ξ`, `(A ξ)ᵢ = ∑ₖ Aᵢₖ ξₖ`, of `ℝᵐ` (`linearSubstMap` on `EuclideanSpace`). -/
def matPt (A : Fin m → Fin m → ℝ) : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.comp
    ((linearSubstMap A).comp (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap)

private theorem equiv_matPt (A : Fin m → Fin m → ℝ) (ξ : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace.equiv (Fin m) ℝ (matPt A ξ) = linearSubstMap A (EuclideanSpace.equiv (Fin m) ℝ ξ) :=
  rfl

theorem matPt_apply (A : Fin m → Fin m → ℝ) (ξ : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    matPt A ξ i = ∑ k, A i k * ξ k :=
  linearSubstMap_apply A _ i

private theorem matPt_unitVec (A : Fin m → Fin m → ℝ) (k : Fin m) :
    matPt A (unitVec k) = ∑ c, A c k • unitVec c := by
  ext i
  rw [matPt_apply]
  simp [unitVec, Pi.single_apply]

/-- **`g ↦ a · g(A ·)`** on the smooth `ℂ_m`-valued functions. -/
def smoothSubstOp (a : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) (A : Fin m → Fin m → ℝ) :
    Module.End ℂ (cliffordSmoothFun m) where
  toFun g := ⟨fun ξ => cliffordMulCC a (g (matPt A ξ)), mem_cliffordSmoothFun.2 <|
    ((LinearMap.toContinuousLinearMap (cliffordMulCC a)).restrictScalars ℝ).contDiff.comp
      ((cliffordSmoothFun.contDiff g).comp (matPt A).contDiff)⟩
  map_add' g h := cliffordSmoothFun.ext fun ξ => by simp
  map_smul' c g := cliffordSmoothFun.ext fun ξ => by simp

@[simp]
theorem smoothSubstOp_apply (a : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) (A : Fin m → Fin m → ℝ)
    (g : cliffordSmoothFun m) (ξ : EuclideanSpace ℝ (Fin m)) :
    smoothSubstOp a A g ξ = cliffordMulCC a (g (matPt A ξ)) := rfl

/-- **The chain rule** `∂ₖ(a · g(A ·))(ξ) = ∑_c A_{ck} a · (∂_c g)(A ξ)`. -/
theorem D_smoothSubstOp_apply (a : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) (A : Fin m → Fin m → ℝ)
    (g : cliffordSmoothFun m) (ξ : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    (smoothDiracWeylC m).D k (smoothSubstOp a A g) ξ =
      ∑ c, (A c k : ℂ) • cliffordMulCC a ((smoothDiracWeylC m).D c g (matPt A ξ)) := by
  have hcomp : HasFDerivAt (fun x => cliffordMulCC a (g (matPt A x)))
      (((LinearMap.toContinuousLinearMap (cliffordMulCC a)).restrictScalars ℝ).comp
        ((fderiv ℝ g (matPt A ξ)).comp (matPt A))) ξ :=
    (((LinearMap.toContinuousLinearMap (cliffordMulCC a)).restrictScalars ℝ).hasFDerivAt).comp ξ
      ((cliffordSmoothFun.hasFDerivAt g _).comp ξ (matPt A).hasFDerivAt)
  rw [smoothDiracWeylC_D_apply]
  change fderiv ℝ (fun x => cliffordMulCC a (g (matPt A x))) ξ (unitVec k) = _
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, matPt_unitVec, map_sum, map_smul,
    smoothDiracWeylC_D_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rfl

/-- **A constant-coefficient first-order operator and `g ↦ a · g(A ·)`**: if
`∑ₖ A_{ck} λₖ a = b μ_c` for every `c`, then `(∑ₖ λₖ ∂ₖ)(a · g(A ·)) = b · ((∑_c μ_c ∂_c) g)(A ·)`. -/
private theorem sum_mul_D_mul_smoothSubstOp (lam mu : Fin m → ℂ ⊗[ℝ] EuclideanCliffordAlgebra m)
    (a b : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) (A : Fin m → Fin m → ℝ)
    (h : ∀ c, ∑ k, (A c k : ℂ) • (lam k * a) = b * mu c) :
    (∑ k, smoothCliffordOpCC (lam k) * (smoothDiracWeylC m).D k) * smoothSubstOp a A =
      smoothSubstOp b A * ∑ c, smoothCliffordOpCC (mu c) * (smoothDiracWeylC m).D c := by
  refine LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => ?_
  simp only [mul_apply_eq_comp, LinearMap.sum_apply, cliffordSmoothFun.sum_apply,
    smoothCliffordOpCC_apply, smoothSubstOp_apply, D_smoothSubstOp_apply, map_sum, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_apply_eq_comp (cliffordMulCC b), ← map_mul, ← h c, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_mul, LinearMap.smul_apply, mul_apply_eq_comp]

/-! ## The symbols of `∂_z` and `∂_z†` -/

local notation "𝔈" => complexEucGens (n + n)

/-- `ρ(x) = −½ ∑ⱼ (𝔣ⱼ x + x 𝔣ⱼ) 𝔣ⱼ†`: `0` on `ℂΛₙ¹`, `−½` on `ℂΛₙ†¹`; `∂_z = ∑ₖ ρ(eₖ) ∂ₖ`. -/
private def hSymbol : (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) →ₗ[ℂ] ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n) :=
  (-(1 / 2 : ℂ)) • ∑ j, LinearMap.mulRight ℂ ((𝔈).wittDagger j) ∘ₗ
    (LinearMap.mulLeft ℂ ((𝔈).witt j) + LinearMap.mulRight ℂ ((𝔈).witt j))

/-- `ρ†(x) = ½ ∑ⱼ (𝔣ⱼ† x + x 𝔣ⱼ†) 𝔣ⱼ`: `½` on `ℂΛₙ¹`, `0` on `ℂΛₙ†¹`; `∂_z† = ∑ₖ ρ†(eₖ) ∂ₖ`. -/
private def hSymbolDagger :
    (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) →ₗ[ℂ] ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n) :=
  (1 / 2 : ℂ) • ∑ j, LinearMap.mulRight ℂ ((𝔈).witt j) ∘ₗ
    (LinearMap.mulLeft ℂ ((𝔈).wittDagger j) + LinearMap.mulRight ℂ ((𝔈).wittDagger j))

private theorem hSymbol_apply (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :
    hSymbol x = (-(1 / 2 : ℂ)) • ∑ j, ((𝔈).witt j * x + x * (𝔈).witt j) * (𝔈).wittDagger j := by
  simp [hSymbol, LinearMap.sum_apply]

private theorem hSymbolDagger_apply (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :
    hSymbolDagger x =
      (1 / 2 : ℂ) • ∑ j, ((𝔈).wittDagger j * x + x * (𝔈).wittDagger j) * (𝔈).witt j := by
  simp [hSymbolDagger, LinearMap.sum_apply]

private theorem hSymbol_witt (k : Fin n) : hSymbol ((𝔈).witt k) = 0 := by
  simp [hSymbol_apply, (𝔈).witt_anticomm]

private theorem hSymbol_wittDagger (k : Fin n) :
    hSymbol ((𝔈).wittDagger k) = (-(1 / 2 : ℂ)) • (𝔈).wittDagger k := by
  simp [hSymbol_apply, (𝔈).witt_mul_wittDagger_add, ite_mul]

private theorem hSymbolDagger_witt (k : Fin n) :
    hSymbolDagger ((𝔈).witt k) = (1 / 2 : ℂ) • (𝔈).witt k := by
  have h : ∀ j, (𝔈).wittDagger j * (𝔈).witt k + (𝔈).witt k * (𝔈).wittDagger j =
      if k = j then 1 else 0 := fun j =>
    (add_comm _ _).trans ((𝔈).witt_mul_wittDagger_add k j)
  simp [hSymbolDagger_apply, h, ite_mul]

private theorem hSymbolDagger_wittDagger (k : Fin n) : hSymbolDagger ((𝔈).wittDagger k) = 0 := by
  simp [hSymbolDagger_apply, (𝔈).wittDagger_anticomm]

private theorem hSymbol_hvec (w : Fin n → ℂ) : hSymbol ((𝔈).hvec w) = 0 := by
  simp [CliffordGens.hvec, hSymbol_witt]

private theorem hSymbol_hvecDagger (w : Fin n → ℂ) :
    hSymbol ((𝔈).hvecDagger w) = (-(1 / 2 : ℂ)) • (𝔈).hvecDagger w := by
  rw [CliffordGens.hvecDagger, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, hSymbol_wittDagger, smul_comm]

private theorem hSymbolDagger_hvec (w : Fin n → ℂ) :
    hSymbolDagger ((𝔈).hvec w) = (1 / 2 : ℂ) • (𝔈).hvec w := by
  rw [CliffordGens.hvec, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, hSymbolDagger_witt, smul_comm]

private theorem hSymbolDagger_hvecDagger (w : Fin n → ℂ) : hSymbolDagger ((𝔈).hvecDagger w) = 0 := by
  simp [CliffordGens.hvecDagger, hSymbolDagger_wittDagger]

/-- Every `eₐ` is `hvec w + hvecDagger w'`: `eⱼ = 𝔣ⱼ − 𝔣ⱼ†`, `e_{n+j} = i𝔣ⱼ + i𝔣ⱼ†`. -/
private theorem exists_G_eq_hvec_add_hvecDagger (a : Fin (n + n)) :
    ∃ w w' : Fin n → ℂ, (𝔈).G a = (𝔈).hvec w + (𝔈).hvecDagger w' := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) a
  · refine ⟨Pi.single j 1, Pi.single j (-1), ?_⟩
    rw [(𝔈).G_castAdd_eq, CliffordGens.hvec, CliffordGens.hvecDagger]
    simp [Pi.single_apply, sub_eq_add_neg, apply_ite (starRingEnd ℂ), ite_smul]
  · refine ⟨Pi.single j Complex.I, Pi.single j (-Complex.I), ?_⟩
    rw [(𝔈).G_natAdd_eq, CliffordGens.hvec, CliffordGens.hvecDagger]
    simp [Pi.single_apply, smul_add, apply_ite (starRingEnd ℂ), ite_smul]

private theorem hSymbol_G_castAdd (j : Fin n) :
    hSymbol ((𝔈).G (Fin.castAdd n j)) = (1 / 2 : ℂ) • (𝔈).wittDagger j := by
  rw [(𝔈).G_castAdd_eq, map_sub, hSymbol_witt, hSymbol_wittDagger, zero_sub, neg_smul, neg_neg]

private theorem hSymbol_G_natAdd (j : Fin n) :
    hSymbol ((𝔈).G (Fin.natAdd n j)) = (-(Complex.I / 2)) • (𝔈).wittDagger j := by
  rw [(𝔈).G_natAdd_eq, map_smul, map_add, hSymbol_witt, hSymbol_wittDagger, zero_add, smul_smul]
  congr 1
  ring

private theorem hSymbolDagger_G_castAdd (j : Fin n) :
    hSymbolDagger ((𝔈).G (Fin.castAdd n j)) = (1 / 2 : ℂ) • (𝔈).witt j := by
  rw [(𝔈).G_castAdd_eq, map_sub, hSymbolDagger_witt, hSymbolDagger_wittDagger, sub_zero]

private theorem hSymbolDagger_G_natAdd (j : Fin n) :
    hSymbolDagger ((𝔈).G (Fin.natAdd n j)) = (Complex.I / 2) • (𝔈).witt j := by
  rw [(𝔈).G_natAdd_eq, map_smul, map_add, hSymbolDagger_witt, hSymbolDagger_wittDagger, add_zero,
    smul_smul]
  congr 1
  ring

private theorem mul_half_smul_sub {M : Type*} [AddCommGroup M] [Module ℂ M] (W P Q : Module.End ℂ M) (c : ℂ) :
    W * ((1 / 2 : ℂ) • (P + c • Q)) = ((1 / 2 : ℂ) • W) * P + ((c / 2) • W) * Q := by
  simp only [mul_smul_comm, smul_mul_assoc, mul_add, smul_add, smul_smul]
  congr 2
  ring

private theorem mul_half_smul_sub' {M : Type*} [AddCommGroup M] [Module ℂ M] (W P Q : Module.End ℂ M) :
    W * ((1 / 2 : ℂ) • (P - Complex.I • Q)) =
      ((1 / 2 : ℂ) • W) * P + ((-(Complex.I / 2)) • W) * Q := by
  simp only [mul_smul_comm, smul_mul_assoc, mul_sub, smul_sub, smul_smul]
  module

/-- `∂_z = ∑ₖ ρ(eₖ) ∂ₖ`: `ρ(eⱼ) = ½𝔣ⱼ†`, `ρ(e_{n+j}) = −(i/2)𝔣ⱼ†`. -/
private theorem hDirac_eq_sum_hSymbol :
    (smoothDiracWeylC (n + n)).hDirac =
      ∑ k, smoothCliffordOpCC (hSymbol ((𝔈).G k)) * (smoothDiracWeylC (n + n)).D k := by
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib, DiracWeylSystem.hDirac]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hSymbol_G_castAdd, hSymbol_G_natAdd, map_smul, map_smul, smoothCliffordOpCC_wittDagger,
    DiracWeylSystem.dz]
  exact mul_half_smul_sub' _ _ _

/-- `∂_z† = ∑ₖ ρ†(eₖ) ∂ₖ`: `ρ†(eⱼ) = ½𝔣ⱼ`, `ρ†(e_{n+j}) = (i/2)𝔣ⱼ`. -/
private theorem hDiracDagger_eq_sum_hSymbolDagger :
    (smoothDiracWeylC (n + n)).hDiracDagger =
      ∑ k, smoothCliffordOpCC (hSymbolDagger ((𝔈).G k)) * (smoothDiracWeylC (n + n)).D k := by
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib, DiracWeylSystem.hDiracDagger]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hSymbolDagger_G_castAdd, hSymbolDagger_G_natAdd, map_smul, map_smul, smoothCliffordOpCC_witt,
    DiracWeylSystem.dzc, mul_half_smul_sub]

/-! ## `Ũ(n)` and the symbols -/

/-- **`ρ` and `ρ†` commute with `h(s)` on vectors** for `s ∈ Ũ(n)` (Lemma 11). -/
private theorem hSymbol_conj_G {s : EuclideanCliffordAlgebra (n + n)} (hs : s ∈ unitarySpin n)
    (a : Fin (n + n)) :
    hSymbol (oneTmul s * (𝔈).G a * oneTmul (star s)) =
        oneTmul s * hSymbol ((𝔈).G a) * oneTmul (star s) ∧
      hSymbolDagger (oneTmul s * (𝔈).G a * oneTmul (star s)) =
        oneTmul s * hSymbolDagger ((𝔈).G a) * oneTmul (star s) := by
  obtain ⟨w, w', hw⟩ := exists_G_eq_hvec_add_hvecDagger (n := n) a
  obtain ⟨c, hc⟩ := exists_conj_hvec_eq hs w
  obtain ⟨d, hd⟩ := exists_conj_hvecDagger_eq hs w'
  have hc' : oneTmul s * (𝔈).hvec w * oneTmul (star s) = (𝔈).hvec c := hc
  have hd' : oneTmul s * (𝔈).hvecDagger w' * oneTmul (star s) =
      (𝔈).hvecDagger (fun j => starRingEnd ℂ (d j)) := by
    rw [hd, CliffordGens.hvecDagger]
    simp
  rw [hw, mul_add, add_mul, hc', hd', map_add, map_add, hSymbol_hvec, hSymbol_hvecDagger,
    hSymbol_hvec, hSymbol_hvecDagger, map_add, map_add, hSymbolDagger_hvec,
    hSymbolDagger_hvecDagger, hSymbolDagger_hvec, hSymbolDagger_hvecDagger]
  refine ⟨?_, ?_⟩
  · rw [zero_add, zero_add, mul_smul_comm, smul_mul_assoc, hd']
  · rw [add_zero, add_zero, mul_smul_comm, smul_mul_assoc, hc']

/-! ## `L(s)` -/

/-- **`L(s)[g](X) = s g(s̄ X s)`** for `s ∈ Spin(m)`: `g ↦ s · g(A_s ·)`, `ι (A_s y) = s̄ y s`
(`ι_matPt_spinMatrix`). -/
def smoothSpinL (s : spinGroup (euclideanQuadraticForm m)) : Module.End ℂ (cliffordSmoothFun m) :=
  smoothSubstOp (oneTmul (s : EuclideanCliffordAlgebra m)) (spinMatrix s)

/-- The point of `L(s)` is `s̄ X s`. -/
theorem ι_matPt_spinMatrix (s : spinGroup (euclideanQuadraticForm m))
    (ξ : EuclideanSpace ℝ (Fin m)) :
    CliffordAlgebra.ι (euclideanQuadraticForm m)
        (EuclideanSpace.equiv (Fin m) ℝ (matPt (spinMatrix s) ξ)) =
      star (s : EuclideanCliffordAlgebra m) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) (EuclideanSpace.equiv (Fin m) ℝ ξ) * s := by
  rw [equiv_matPt, ι_linearSubstMap_spinMatrix]

/-- The rows of the conjugation matrix: `s eₐ s̄ = ∑ₖ (A_s)ₐₖ eₖ` in `ℂ_m`. -/
private theorem oneTmul_conj_G (s : spinGroup (euclideanQuadraticForm m)) (a : Fin m) :
    oneTmul (s : EuclideanCliffordAlgebra m) * (complexEucGens m).G a *
        oneTmul (star (s : EuclideanCliffordAlgebra m)) =
      ∑ k, (spinMatrix s a k : ℂ) • (complexEucGens m).G k := by
  have h := congrArg (fun x : EuclideanCliffordAlgebra m => (1 : ℂ) ⊗ₜ[ℝ] x) (spinMatrix_spec s a)
  simp only [tmul_sum, tmul_smul] at h
  rw [show ((star s : spinGroup (euclideanQuadraticForm m)) : EuclideanCliffordAlgebra m) =
    star (s : EuclideanCliffordAlgebra m) from rfl] at h
  rw [oneTmul, oneTmul, complexEucGens, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul]
  simp only [euclideanCliffordGenerator]
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (algebraMap_smul ℂ (spinMatrix s a k) _).symm

/-- **`∂_X` commutes with `L(s)` for every `s ∈ Spin(m)`** [BBDeSESS07c, §3.1]: `s eₐ s̄ = ∑ₖ (A_s)ₐₖ eₖ`
is the hypothesis of `sum_mul_D_mul_smoothSubstOp` for `λ = μ = e` and `a = b = s`. -/
theorem dirac_comm_smoothSpinL (s : spinGroup (euclideanQuadraticForm m)) :
    (smoothDiracWeylC m).dirac * smoothSpinL s = smoothSpinL s * (smoothDiracWeylC m).dirac := by
  have hd : (smoothDiracWeylC m).dirac =
      ∑ k, smoothCliffordOpCC ((complexEucGens m).G k) * (smoothDiracWeylC m).D k := by
    simp only [DiracWeylSystem.dirac, smoothCliffordOpCC_gen]
  rw [hd, smoothSpinL]
  refine sum_mul_D_mul_smoothSubstOp _ _ _ _ _ fun c => ?_
  have hrow := oneTmul_conj_G s c
  have hss : oneTmul (star (s : EuclideanCliffordAlgebra m)) * oneTmul (s : EuclideanCliffordAlgebra m) =
      1 := by
    rw [oneTmul_mul, spinGroup.star_mul_self_of_mem s.2]
    rfl
  simp_rw [← smul_mul_assoc, ← Finset.sum_mul, ← hrow, mul_assoc, hss, mul_one]

/-- The hypothesis of `sum_mul_D_mul_smoothSubstOp` for `∂_z` and `∂_z†` and `s ∈ Ũ(n)`. -/
private theorem sum_spinMatrix_smul_hSymbol_mul {s : EuclideanCliffordAlgebra (n + n)}
    (hs : s ∈ unitarySpin n) (c : Fin (n + n)) :
    ∑ k, (spinMatrix ⟨s, hs.1⟩ c k : ℂ) • (hSymbol ((𝔈).G k) * oneTmul s) =
        oneTmul s * hSymbol ((𝔈).G c) ∧
      ∑ k, (spinMatrix ⟨s, hs.1⟩ c k : ℂ) • (hSymbolDagger ((𝔈).G k) * oneTmul s) =
        oneTmul s * hSymbolDagger ((𝔈).G c) := by
  have hrow := oneTmul_conj_G (m := n + n) ⟨s, hs.1⟩ c
  have hss : oneTmul (star s) * oneTmul s = 1 := by
    rw [oneTmul_mul, spinGroup.star_mul_self_of_mem hs.1]
    rfl
  obtain ⟨h1, h2⟩ := hSymbol_conj_G hs c
  simp only at hrow
  refine ⟨?_, ?_⟩
  · simp_rw [← smul_mul_assoc, ← Finset.sum_mul, ← map_smul, ← map_sum, ← hrow, h1, mul_assoc,
      hss, mul_one]
  · simp_rw [← smul_mul_assoc, ← Finset.sum_mul, ← map_smul, ← map_sum, ← hrow, h2, mul_assoc,
      hss, mul_one]

/-- **[BDeSS08b, Theorem 1]**, `∂_z`: `[∂_z, L(s)] = 0` for `s ∈ Ũ(n)`. -/
theorem hDirac_comm_smoothSpinL {s : EuclideanCliffordAlgebra (n + n)} (hs : s ∈ unitarySpin n) :
    (smoothDiracWeylC (n + n)).hDirac * smoothSpinL ⟨s, hs.1⟩ =
      smoothSpinL ⟨s, hs.1⟩ * (smoothDiracWeylC (n + n)).hDirac := by
  rw [hDirac_eq_sum_hSymbol, smoothSpinL]
  exact sum_mul_D_mul_smoothSubstOp _ _ _ _ _ fun c => (sum_spinMatrix_smul_hSymbol_mul hs c).1

/-- **[BDeSS08b, Theorem 1]**, `∂_z†`: `[∂_z†, L(s)] = 0` for `s ∈ Ũ(n)`. -/
theorem hDiracDagger_comm_smoothSpinL {s : EuclideanCliffordAlgebra (n + n)}
    (hs : s ∈ unitarySpin n) :
    (smoothDiracWeylC (n + n)).hDiracDagger * smoothSpinL ⟨s, hs.1⟩ =
      smoothSpinL ⟨s, hs.1⟩ * (smoothDiracWeylC (n + n)).hDiracDagger := by
  rw [hDiracDagger_eq_sum_hSymbolDagger, smoothSpinL]
  exact sum_mul_D_mul_smoothSubstOp _ _ _ _ _ fun c => (sum_spinMatrix_smul_hSymbol_mul hs c).2

end CliffordAnalysis

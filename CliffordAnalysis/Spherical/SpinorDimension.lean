/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.SpinorFischer
public import CliffordAnalysis.CK.UniqueInverses
public import CliffordAnalysis.Spherical.MonogenicEquivariant
public import CliffordAnalysis.Euclidean.ComplexClifford
public import ClassicalAnalysis.Algebra.MatrixSkolemNoether
public import ClassicalAnalysis.PotentialTheory.HarmonicDirectSum

/-!
# The dimensions of the spinor-valued polynomial spaces

[BDS10, §7] counts the spinor-valued spaces on `ℝ^{2n}`: `dim S = 2ⁿ`,
`dim P_k(ℝ^{2n}; S) = 2ⁿ D^k_{2n}`, and through the Fischer decompositions
`P_k(S) = H_k(S) ⊕ r² P_{k−2}(S)` and `P_k(S) = M_k(S) ⊕ X P_{k−1}(S)` the dimensions of `H_k(S)`
and `M_k(S)`.  Here `S = ℂ_m I` for an idempotent `I` (`spinorSpace`), the spinor-valued
polynomials being the `ℂ_m`-valued `f` with `f I = f` (`Polynomial/SpinorFischer.lean`).

## Main results

* `finrank_spinorSpace` — **`dim S = 2^m` on `ℝ^{2m}`** for a primitive idempotent `I`,
  `I ℂ_{2m} I = ℂ I ≠ 0`: under `ℂ_{2m} ≅ ℂ(2^m)` (`complexCliffordEquiv`) `S` is the left ideal of a
  primitive matrix (`ClassicalAnalysis.finrank_range_mulRight_of_primitive`).
* `finrank_spinorHomogeneousSubmodule` — **`dim P_k(ℝ^m; S) = dim S · C(m + k − 1, k)`**, for every
  idempotent `I`: the spinor-valued polynomials with coefficients in a real space `Q` of scalar
  polynomials are the image of `S ⊗ Q` (`finrank_spinorPart_lTensor`).
* `spinorHomogeneous_eq_harmonic_sup_radiusSq`, `spinorHomogeneous_eq_monogenic_sup_position` —
  **`P_{d+2}(S) = H_{d+2}(S) ⊕ r² P_d(S)`** and **`P_{d+1}(S) = M_{d+1}(S) ⊕ X P_d(S)`**, `m ≥ 1`:
  the spinor parts of the real decompositions, right multiplication by `I` keeping each term.
* the counts: `h_{d+2} = p_{d+2} − p_d`, `m_{d+1} = p_{d+1} − p_d`, `h_{k+1} = m_{k+1} + m_k`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open TensorProduct ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ### The spinor space -/

/-- **The spinor space** `S = ℂ_n I`, the left ideal of `I`. -/
def spinorSpace (I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) :
    Submodule ℂ (ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) :=
  LinearMap.range (LinearMap.mulRight ℂ I)

/-- **`dim S = 2^m`** [BDS10, §7] for the spinor space `S = ℂ_{2m} I` of a primitive idempotent,
`I ℂ_{2m} I = ℂ I`, `I ≠ 0`. -/
theorem finrank_spinorSpace {m : ℕ} {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m)} (hI0 : I ≠ 0)
    (hprim : ∀ c, ∃ z : ℂ, I * c * I = z • I) :
    Module.finrank ℂ (spinorSpace I) = 2 ^ m := by
  set e := complexCliffordEquiv m
  have hP : ∀ M, ∃ z : ℂ, e I * M * e I = z • e I := fun M => by
    obtain ⟨z, hz⟩ := hprim (e.symm M)
    exact ⟨z, by rw [← map_smul, ← hz, map_mul, map_mul, e.apply_symm_apply]⟩
  have h := finrank_range_mulRight_of_primitive (fun h => hI0 (e.injective (by rw [h, map_zero])))
    hP
  rw [Fintype.card_fin] at h
  have hmap : (spinorSpace I).map e.toLinearEquiv.toLinearMap =
      LinearMap.range (LinearMap.mulRight ℂ (e I)) := by
    ext X
    simp only [spinorSpace, Submodule.mem_map, LinearMap.mem_range, LinearMap.mulRight_apply,
      LinearEquiv.coe_coe, AlgEquiv.toLinearEquiv_apply]
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨e b, (map_mul e b I).symm⟩
    · rintro ⟨M, rfl⟩
      exact ⟨e.symm M * I, ⟨e.symm M, rfl⟩, by rw [map_mul, e.apply_symm_apply]⟩
  rw [← h, ← hmap, LinearEquiv.finrank_map_eq]

/-! ### Spinor-valued polynomials with coefficients in a space of scalar polynomials -/

section Tensor

variable (Q : Submodule ℝ (MvPolynomial (Fin n) ℝ))

/-- `ℂ_n ⊗ Q → ℂ ⊗ (Cl_{0,n} ⊗ ℝ[x])`, `(z ⊗ a) ⊗ q ↦ z ⊗ (a ⊗ q)`. -/
def spinorTensorMap :
    (ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) ⊗[ℝ] Q →ₗ[ℝ] ComplexCliffordPolynomial n :=
  ((Q.subtype.lTensor (EuclideanCliffordAlgebra n)).baseChange ℂ).restrictScalars ℝ ∘ₗ
    (TensorProduct.assoc ℝ ℂ (EuclideanCliffordAlgebra n) Q).toLinearMap

theorem spinorTensorMap_tmul (z : ℂ) (a : EuclideanCliffordAlgebra n) (q : Q) :
    spinorTensorMap Q ((z ⊗ₜ[ℝ] a) ⊗ₜ[ℝ] q) = z ⊗ₜ[ℝ] (a ⊗ₜ[ℝ] (q : MvPolynomial (Fin n) ℝ)) :=
  rfl

theorem spinorTensorMap_injective : Function.Injective (spinorTensorMap Q) := by
  have hf : Function.Injective
      (((Q.subtype.lTensor (EuclideanCliffordAlgebra n)).baseChange ℂ).restrictScalars ℝ) :=
    Module.Flat.lTensor_preserves_injective_linearMap _
      (Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective)
  exact hf.comp (TensorProduct.assoc ℝ ℂ _ Q).injective

/-- Right multiplication by `I` on the first factor corresponds to `f ↦ f I`. -/
theorem spinorTensorMap_rTensor (I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n)
    (v : (ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) ⊗[ℝ] Q) :
    spinorTensorMap Q (((LinearMap.mulRight ℂ I).restrictScalars ℝ).rTensor Q v) =
      complexRightMul n I (spinorTensorMap Q v) := by
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => simp only [map_add, hv, hw]
  | tmul c q =>
    rw [LinearMap.rTensor_tmul, LinearMap.restrictScalars_apply, LinearMap.mulRight_apply]
    induction c using TensorProduct.inductionOn with
    | add c d hc hd => simp only [add_mul, add_tmul, map_add, hc, hd]
    | tmul w b =>
      induction I using TensorProduct.inductionOn with
      | add I J hI hJ => simp only [mul_add, add_tmul, map_add, LinearMap.add_apply, hI, hJ]
      | tmul z a =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, spinorTensorMap_tmul, spinorTensorMap_tmul,
          complexRightMul_tmul, LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul,
          mul_comm z w]
        rfl

/-- The real Clifford polynomials with coefficients in `Q`, `Cl_{0,n} ⊗ Q`. -/
def cliffordTensorSubmodule : Submodule ℝ (CliffordPolynomial n) :=
  LinearMap.range (Q.subtype.lTensor (EuclideanCliffordAlgebra n))

theorem range_spinorTensorMap :
    LinearMap.range (spinorTensorMap Q) =
      (complexifySubmodule (cliffordTensorSubmodule Q)).restrictScalars ℝ := by
  rw [cliffordTensorSubmodule, LinearMap.range_eq_map (Q.subtype.lTensor _),
    complexifySubmodule_map, complexifySubmodule_top, Submodule.map_top, spinorTensorMap,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    LinearMap.range_restrictScalars]

/-- **The spinor-valued polynomials with coefficients in `Q`**, `{f ∈ ℂ ⊗ (Cl ⊗ Q) : f I = f}`,
are `S ⊗ Q`: `dim = dim S · dim Q`, for an idempotent `I`. -/
theorem finrank_spinorPart_lTensor {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n}
    (hI : I * I = I) :
    Module.finrank ℂ
        (complexifySubmodule (cliffordTensorSubmodule Q) ⊓ spinorPolynomialSubmodule I :
          Submodule ℂ (ComplexCliffordPolynomial n)) =
      Module.finrank ℂ (spinorSpace I) * Module.finrank ℝ Q := by
  set g := (LinearMap.mulRight ℂ I).restrictScalars ℝ
  set R := g.rTensor Q
  have hR : ∀ v, R (R v) = R v := fun v => by
    induction v using TensorProduct.inductionOn with
    | tmul c q => simp only [R, g, LinearMap.rTensor_tmul, LinearMap.restrictScalars_apply,
        LinearMap.mulRight_apply, mul_assoc, hI]
    | add v w hv hw => simp only [map_add, hv, hw]
  set W := complexifySubmodule (cliffordTensorSubmodule Q) ⊓ spinorPolynomialSubmodule I
  -- `W` is the image of the range of `R`
  have hW : W.restrictScalars ℝ = (LinearMap.range R).map (spinorTensorMap Q) := by
    ext f
    simp only [Submodule.restrictScalars_mem, Submodule.mem_map, LinearMap.mem_range, W,
      Submodule.mem_inf]
    constructor
    · rintro ⟨hf, hfI⟩
      obtain ⟨v, rfl⟩ : f ∈ LinearMap.range (spinorTensorMap Q) := by
        rw [range_spinorTensorMap]; exact hf
      refine ⟨v, ⟨v, spinorTensorMap_injective Q ?_⟩, rfl⟩
      rw [spinorTensorMap_rTensor, (mem_spinorPolynomialSubmodule).mp hfI]
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · have : spinorTensorMap Q (R v) ∈ LinearMap.range (spinorTensorMap Q) := ⟨_, rfl⟩
        rw [range_spinorTensorMap] at this
        exact this
      · rw [mem_spinorPolynomialSubmodule, ← spinorTensorMap_rTensor, hR]
  have h1 : Module.finrank ℝ W = Module.finrank ℝ (LinearMap.range R) := by
    rw [← ((Submodule.restrictScalarsEquiv ℝ ℂ _ W).restrictScalars ℝ).finrank_eq, hW]
    exact (Submodule.equivMapOfInjective _ (spinorTensorMap_injective Q) _).finrank_eq.symm
  have h2 : Module.finrank ℝ (LinearMap.range R) =
      Module.finrank ℝ (LinearMap.range g) * Module.finrank ℝ Q := by
    rw [LinearMap.rTensor_range, ← (LinearEquiv.ofInjective _
      (Module.Flat.rTensor_preserves_injective_linearMap (M := Q) _
        Subtype.val_injective)).finrank_eq, Module.finrank_tensorProduct]
  have h3 : Module.finrank ℝ (LinearMap.range g) = 2 * Module.finrank ℂ (spinorSpace I) := by
    rw [show LinearMap.range g = (spinorSpace I).restrictScalars ℝ from
        LinearMap.range_restrictScalars _,
      ((Submodule.restrictScalarsEquiv ℝ ℂ _ (spinorSpace I)).restrictScalars ℝ).finrank_eq,
      ← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
  have h4 : Module.finrank ℝ W = 2 * Module.finrank ℂ W := by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
  rw [h1, h2, h3, mul_assoc] at h4
  exact (Nat.eq_of_mul_eq_mul_left (by norm_num) h4).symm

end Tensor

/-- The real homogeneous Clifford polynomials of degree `k` are `Cl_{0,n} ⊗ P_k`. -/
theorem homogeneousCliffordSubmodule_restrictScalars (k : ℕ) :
    (homogeneousCliffordSubmodule n k).restrictScalars ℝ =
      cliffordTensorSubmodule (MvPolynomial.homogeneousSubmodule (Fin n) ℝ k) :=
  rfl

/-- **`dim P_k(ℝ^n; S) = dim S · C(n + k − 1, k)`** [BDS10, §7], `S = ℂ_n I`, `I` idempotent. -/
theorem finrank_spinorHomogeneousSubmodule {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n}
    (hI : I * I = I) (k : ℕ) :
    Module.finrank ℂ (spinorHomogeneousSubmodule I k) =
      Module.finrank ℂ (spinorSpace I) * (n + k - 1).choose k := by
  rw [spinorHomogeneousSubmodule, complexHomogeneousSubmodule,
    homogeneousCliffordSubmodule_restrictScalars, finrank_spinorPart_lTensor _ hI,
    finrank_homogeneousSubmodule]

/-! ### `X` and `r²` are injective -/

/-- `X` is injective on `ℂ_n`-valued polynomials, `n ≥ 1`. -/
theorem complexPolynomialPosition_injective (hn : 0 < n) :
    Function.Injective (complexPolynomialPosition n) :=
  Module.Flat.lTensor_preserves_injective_linearMap _ (polynomialPositionLinearMap_injective hn)

/-- Multiplication by `|x|²` on `ℂ_n`-valued polynomials. -/
def complexPolynomialRadiusSq (n : ℕ) :
    ComplexCliffordPolynomial n →ₗ[ℂ] ComplexCliffordPolynomial n :=
  (polynomialRadiusSqLinearMap (n := n)).baseChange ℂ

/-- `|x|²` is injective on `ℂ_n`-valued polynomials, `n ≥ 1`. -/
theorem complexPolynomialRadiusSq_injective (hn : 0 < n) :
    Function.Injective (complexPolynomialRadiusSq n) :=
  Module.Flat.lTensor_preserves_injective_linearMap _ (polynomialRadiusSqLinearMap_injective hn)

/-- `|x|²` commutes with right multiplication. -/
theorem complexRightMul_complexPolynomialRadiusSq (c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n)
    (f : ComplexCliffordPolynomial n) :
    complexRightMul n c (complexPolynomialRadiusSq n f) =
      complexPolynomialRadiusSq n (complexRightMul n c f) := by
  have h : complexPolynomialRadiusSq n =
      -(complexPolynomialPosition n ∘ₗ complexPolynomialPosition n) := by
    rw [complexPolynomialRadiusSq, polynomialRadiusSqLinearMap, LinearMap.baseChange_neg,
      LinearMap.baseChange_comp]
    rfl
  simp only [h, LinearMap.neg_apply, LinearMap.comp_apply, map_neg,
    complexRightMul_complexPolynomialPosition]

/-! ### The spinor parts of decompositions -/

/-- The spinor part of a sum of two subspaces kept by `f ↦ f I` is the sum of their spinor parts. -/
theorem sup_inf_spinorPolynomialSubmodule {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n}
    (hI : I * I = I) {A B : Submodule ℂ (ComplexCliffordPolynomial n)}
    (hA : ∀ f ∈ A, complexRightMul n I f ∈ A) (hB : ∀ f ∈ B, complexRightMul n I f ∈ B) :
    (A ⊔ B) ⊓ spinorPolynomialSubmodule I =
      A ⊓ spinorPolynomialSubmodule I ⊔ B ⊓ spinorPolynomialSubmodule I := by
  refine le_antisymm (fun f ⟨hf, hfS⟩ => ?_)
    (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hf
  rw [← (mem_spinorPolynomialSubmodule).mp hfS, map_add]
  exact Submodule.add_mem_sup ⟨hA a ha, complexRightMul_mem_spinorPolynomialSubmodule hI a⟩
    ⟨hB b hb, complexRightMul_mem_spinorPolynomialSubmodule hI b⟩

/-- The spinor part of an image under a map commuting with `f ↦ f I` is the image of the spinor
part. -/
theorem map_inf_spinorPolynomialSubmodule {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n}
    (hI : I * I = I) {A : Submodule ℂ (ComplexCliffordPolynomial n)}
    (hA : ∀ f ∈ A, complexRightMul n I f ∈ A)
    {T : ComplexCliffordPolynomial n →ₗ[ℂ] ComplexCliffordPolynomial n}
    (hT : ∀ f, complexRightMul n I (T f) = T (complexRightMul n I f)) :
    A.map T ⊓ spinorPolynomialSubmodule I = (A ⊓ spinorPolynomialSubmodule I).map T := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨a, ha, rfl⟩, hS⟩
    rw [← (mem_spinorPolynomialSubmodule).mp hS, hT]
    exact ⟨_, ⟨hA a ha, complexRightMul_mem_spinorPolynomialSubmodule hI a⟩, rfl⟩
  · rintro _ ⟨a, ⟨ha, hS⟩, rfl⟩
    refine ⟨⟨a, ha, rfl⟩, ?_⟩
    change T a ∈ spinorPolynomialSubmodule I
    rw [mem_spinorPolynomialSubmodule, hT, (mem_spinorPolynomialSubmodule).mp hS]

/-! ### The two Fischer decompositions of `P_k(S)` -/

/-- **`P_{d+2}(S) = H_{d+2}(S) ⊕ r² P_d(S)`** [BDS10, §7], `n ≥ 1`, `I` idempotent. -/
theorem spinorHomogeneous_eq_harmonic_sup_radiusSq (hn : 0 < n)
    {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n} (hI : I * I = I) (d : ℕ) :
    spinorHomogeneousSubmodule I (d + 2) =
        spinorHarmonicSubmodule I (d + 2) ⊔
          (spinorHomogeneousSubmodule I d).map (complexPolynomialRadiusSq n) ∧
      Disjoint (spinorHarmonicSubmodule I (d + 2))
        ((spinorHomogeneousSubmodule I d).map (complexPolynomialRadiusSq n)) := by
  obtain ⟨h1, h2⟩ := homogeneousHarmonic_radial_fischer_directSum (d := d) hn
  have hC : complexHomogeneousSubmodule n (d + 2) =
      complexHarmonicSubmodule n (d + 2) ⊔
        (complexHomogeneousSubmodule n d).map (complexPolynomialRadiusSq n) := by
    rw [complexHomogeneousSubmodule, h1, complexifySubmodule_sup, homogeneousRadiusSqSubmodule,
      complexifySubmodule_map]
    rfl
  have hD : Disjoint (complexHarmonicSubmodule n (d + 2))
      ((complexHomogeneousSubmodule n d).map (complexPolynomialRadiusSq n)) := by
    have := h2.complexifySubmodule
    rwa [homogeneousRadiusSqSubmodule, complexifySubmodule_map] at this
  have hRS : ∀ f ∈ (complexHomogeneousSubmodule n d).map (complexPolynomialRadiusSq n),
      complexRightMul n I f ∈ (complexHomogeneousSubmodule n d).map (complexPolynomialRadiusSq n) := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨_, complexRightMul_mem_complexHomogeneousSubmodule I hg,
      (complexRightMul_complexPolynomialRadiusSq I g).symm⟩
  have hmap := map_inf_spinorPolynomialSubmodule hI
    (fun f hf => complexRightMul_mem_complexHomogeneousSubmodule (k := d) I hf)
    (complexRightMul_complexPolynomialRadiusSq I)
  refine ⟨?_, hD.mono inf_le_left (by rw [spinorHomogeneousSubmodule, ← hmap]; exact inf_le_left)⟩
  rw [spinorHomogeneousSubmodule, hC, sup_inf_spinorPolynomialSubmodule hI
    (fun f hf => complexRightMul_mem_complexHarmonicSubmodule I hf) hRS, hmap]
  rfl

/-- **`P_{d+1}(S) = M_{d+1}(S) ⊕ X P_d(S)`** [BDS10, §7], `n ≥ 1`, `I` idempotent. -/
theorem spinorHomogeneous_eq_monogenic_sup_position (hn : 0 < n)
    {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n} (hI : I * I = I) (d : ℕ) :
    spinorHomogeneousSubmodule I (d + 1) =
        spinorMonogenicSubmodule I (d + 1) ⊔
          (spinorHomogeneousSubmodule I d).map (complexPolynomialPosition n) ∧
      Disjoint (spinorMonogenicSubmodule I (d + 1))
        ((spinorHomogeneousSubmodule I d).map (complexPolynomialPosition n)) := by
  obtain ⟨h1, h2⟩ := homogeneousClifford_eq_monogenic_sup_position hn d
  have hC : complexHomogeneousSubmodule n (d + 1) =
      complexMonogenicSubmodule n (d + 1) ⊔
        (complexHomogeneousSubmodule n d).map (complexPolynomialPosition n) := by
    rw [complexHomogeneousSubmodule, h1, complexifySubmodule_sup, complexifySubmodule_map]
    rfl
  have hD : Disjoint (complexMonogenicSubmodule n (d + 1))
      ((complexHomogeneousSubmodule n d).map (complexPolynomialPosition n)) := by
    have := h2.complexifySubmodule
    rwa [complexifySubmodule_map] at this
  have hRS : ∀ f ∈ (complexHomogeneousSubmodule n d).map (complexPolynomialPosition n),
      complexRightMul n I f ∈ (complexHomogeneousSubmodule n d).map (complexPolynomialPosition n) := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨_, complexRightMul_mem_complexHomogeneousSubmodule I hg,
      (complexRightMul_complexPolynomialPosition I g).symm⟩
  have hmap := map_inf_spinorPolynomialSubmodule hI
    (fun f hf => complexRightMul_mem_complexHomogeneousSubmodule (k := d) I hf)
    (complexRightMul_complexPolynomialPosition I)
  refine ⟨?_, hD.mono inf_le_left (by rw [spinorHomogeneousSubmodule, ← hmap]; exact inf_le_left)⟩
  rw [spinorHomogeneousSubmodule, hC, sup_inf_spinorPolynomialSubmodule hI
    (fun f hf => complexRightMul_mem_complexMonogenicSubmodule I hf) hRS, hmap]
  rfl

/-! ### The counts -/

instance (k : ℕ) : FiniteDimensional ℂ (complexHomogeneousSubmodule n k) := by
  have : FiniteDimensional ℝ ((homogeneousCliffordSubmodule n k).restrictScalars ℝ) := by
    rw [homogeneousCliffordSubmodule_restrictScalars, cliffordTensorSubmodule]
    infer_instance
  have : FiniteDimensional ℝ ((complexHomogeneousSubmodule n k).restrictScalars ℝ) :=
    finiteDimensional_complexifySubmodule ((homogeneousCliffordSubmodule n k).restrictScalars ℝ)
  have := Module.Finite.equiv ((Submodule.restrictScalarsEquiv ℝ ℂ _
    (complexHomogeneousSubmodule n k)).restrictScalars ℝ)
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ _

instance (k : ℕ) : FiniteDimensional ℂ (complexMonogenicSubmodule n k) :=
  Submodule.finiteDimensional_of_le fun _ hf => (mem_complexMonogenicSubmodule.mp hf).1

instance (I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) (k : ℕ) :
    FiniteDimensional ℂ (spinorHomogeneousSubmodule I k) :=
  Submodule.finiteDimensional_inf_left _ _

/-- **`h_{d+2} = p_{d+2} − p_d`** [BDS10, §7] for spinor values, `n ≥ 1`. -/
theorem finrank_spinorHarmonic_add_two (hn : 0 < n) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n}
    (hI : I * I = I) (d : ℕ) :
    Module.finrank ℂ (spinorHarmonicSubmodule I (d + 2)) =
      Module.finrank ℂ (spinorHomogeneousSubmodule I (d + 2)) -
        Module.finrank ℂ (spinorHomogeneousSubmodule I d) := by
  obtain ⟨h1, h2⟩ := spinorHomogeneous_eq_harmonic_sup_radiusSq hn hI d
  have : FiniteDimensional ℂ (spinorHarmonicSubmodule I (d + 2)) :=
    Submodule.finiteDimensional_of_le (h1 ▸ le_sup_left)
  rw [h1, finrank_sup_map_of_disjoint (complexPolynomialRadiusSq_injective hn) h2]
  omega

/-- **`m_{d+1} = p_{d+1} − p_d`** [BDS10, §7] for spinor values, `n ≥ 1`. -/
theorem finrank_spinorMonogenic_succ (hn : 0 < n) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n}
    (hI : I * I = I) (d : ℕ) :
    Module.finrank ℂ (spinorMonogenicSubmodule I (d + 1)) =
      Module.finrank ℂ (spinorHomogeneousSubmodule I (d + 1)) -
        Module.finrank ℂ (spinorHomogeneousSubmodule I d) := by
  obtain ⟨h1, h2⟩ := spinorHomogeneous_eq_monogenic_sup_position hn hI d
  have : FiniteDimensional ℂ (spinorMonogenicSubmodule I (d + 1)) :=
    Submodule.finiteDimensional_of_le (h1 ▸ le_sup_left)
  rw [h1, finrank_sup_map_of_disjoint (complexPolynomialPosition_injective hn) h2]
  omega

/-- In degrees `0` and `1` every spinor-valued polynomial is harmonic. -/
theorem spinorHarmonicSubmodule_eq_of_lt_two {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n} {k : ℕ}
    (hk : k < 2) : spinorHarmonicSubmodule I k = spinorHomogeneousSubmodule I k := by
  have h : homogeneousHarmonicSubmodule n k = (homogeneousCliffordSubmodule n k).restrictScalars ℝ :=
    le_antisymm (fun f hf => ((mem_homogeneousHarmonicSubmodule f).mp hf).1) fun f hf =>
      (mem_homogeneousHarmonicSubmodule f).mpr ⟨hf, polynomialLaplacian_eq_zero_of_mem_degree_lt_two hk hf⟩
  rw [spinorHarmonicSubmodule, complexHarmonicSubmodule, h]
  rfl

/-- In degree `0` every spinor-valued polynomial is monogenic. -/
theorem spinorMonogenicSubmodule_zero_eq {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n} :
    spinorMonogenicSubmodule I 0 = spinorHomogeneousSubmodule I 0 := by
  have h : homogeneousMonogenicSubmodule n 0 =
      (homogeneousCliffordSubmodule n 0).restrictScalars ℝ :=
    le_antisymm (fun f hf => ((mem_homogeneousMonogenicSubmodule f).mp hf).1) fun _ hf =>
      mem_homogeneousMonogenicSubmodule_zero hf
  rw [spinorMonogenicSubmodule, complexMonogenicSubmodule, h]
  rfl

/-- **`(7)` in dimensions: `H_k(S) = H_k(ℂ) ⊗ S`**, `dim H_k(ℝ^n; S) = dim H_k(ℝ^n; ℂ) · dim S`,
`n ≥ 1`. -/
theorem finrank_spinorHarmonic_eq_mul (hn : 0 < n) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n}
    (hI : I * I = I) (k : ℕ) :
    Module.finrank ℂ (spinorHarmonicSubmodule I k) =
      Module.finrank ℂ (harmonicSubmodule ℂ n k) * Module.finrank ℂ (spinorSpace I) := by
  rcases lt_or_ge k 2 with hk | hk
  · rw [spinorHarmonicSubmodule_eq_of_lt_two hk, harmonicSubmodule_eq_of_lt_two hk,
      finrank_spinorHomogeneousSubmodule hI, finrank_homogeneousSubmodule, mul_comm]
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  have h := finrank_harmonicSubmodule_add_two (𝕜 := ℂ) hn d
  rw [finrank_homogeneousSubmodule, finrank_homogeneousSubmodule] at h
  rw [finrank_spinorHarmonic_add_two hn hI, finrank_spinorHomogeneousSubmodule hI,
    finrank_spinorHomogeneousSubmodule hI, ← Nat.mul_sub, ← h, Nat.add_sub_cancel, mul_comm]

/-- `dim H_k(ℂ) = dim H_k(ℝ)`. -/
theorem finrank_harmonicSubmodule_complex_eq_real (hn : 0 < n) (k : ℕ) :
    Module.finrank ℂ (harmonicSubmodule ℂ n k) = Module.finrank ℝ (scalarHarmonicSubmodule n k) := by
  change _ = Module.finrank ℝ (harmonicSubmodule ℝ n k)
  rcases lt_or_ge k 2 with hk | hk
  · rw [harmonicSubmodule_eq_of_lt_two hk, harmonicSubmodule_eq_of_lt_two hk,
      finrank_homogeneousSubmodule, finrank_homogeneousSubmodule]
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  have hC := finrank_harmonicSubmodule_add_two (𝕜 := ℂ) hn d
  have hR := finrank_harmonicSubmodule_add_two (𝕜 := ℝ) hn d
  rw [finrank_homogeneousSubmodule, finrank_homogeneousSubmodule] at hC hR
  omega

/-- **`m_k = dim S · C(n + k − 2, k)`** for spinor values, `n ≥ 1`, every `k`; for `k ≥ 1` it is
`dim S · (D^k_n − D^{k−1}_n) = dim S · D^k_{n−1}`. -/
theorem finrank_spinorMonogenic_eq (hn : 0 < n) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n}
    (hI : I * I = I) (k : ℕ) :
    Module.finrank ℂ (spinorMonogenicSubmodule I k) =
      Module.finrank ℂ (spinorSpace I) * (n + k - 2).choose k := by
  cases k with
  | zero => rw [spinorMonogenicSubmodule_zero_eq, finrank_spinorHomogeneousSubmodule hI]; simp
  | succ d =>
    rw [finrank_spinorMonogenic_succ hn hI, finrank_spinorHomogeneousSubmodule hI,
      finrank_spinorHomogeneousSubmodule hI, ← Nat.mul_sub,
      show n + (d + 1) - 1 = (n + d - 1) + 1 by omega, Nat.choose_succ_succ',
      show n + d - 1 = n + (d + 1) - 2 by omega, Nat.add_sub_cancel_left]

/-- **`h_{k+1} = m_{k+1} + m_k`** for spinor values, `n ≥ 1`: from (7). -/
theorem finrank_spinorHarmonic_succ (hn : 0 < n) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n}
    (hI : I * I = I) (k : ℕ) :
    Module.finrank ℂ (spinorHarmonicSubmodule I (k + 1)) =
      Module.finrank ℂ (spinorMonogenicSubmodule I (k + 1)) +
        Module.finrank ℂ (spinorMonogenicSubmodule I k) := by
  obtain ⟨h1, h2⟩ := spinorHarmonic_fischer_directSum hn hI k
  have : FiniteDimensional ℂ (spinorMonogenicSubmodule I (k + 1)) :=
    Submodule.finiteDimensional_inf_left _ _
  have : FiniteDimensional ℂ (spinorMonogenicSubmodule I k) :=
    Submodule.finiteDimensional_inf_left _ _
  rw [h1]
  exact finrank_sup_map_of_disjoint (complexPolynomialPosition_injective hn) h2

/-! ### The counts on `ℝ^{2m}`, `dim S = 2^m` -/

section EvenDimension

variable {m : ℕ} {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m)}

/-- **`dim P_k(ℝ^{2m}; S) = 2^m D^k_{2m}`**, `D^k_{2m} = C(2m + k − 1, k)` [BDS10, §7], for a
primitive idempotent `I`. -/
theorem finrank_spinorHomogeneous_two_mul (hI : I * I = I) (hI0 : I ≠ 0)
    (hprim : ∀ c, ∃ z : ℂ, I * c * I = z • I) (k : ℕ) :
    Module.finrank ℂ (spinorHomogeneousSubmodule I k) = 2 ^ m * (2 * m + k - 1).choose k := by
  rw [finrank_spinorHomogeneousSubmodule hI, finrank_spinorSpace hI0 hprim]

/-- **`h_k = dim P_k − dim P_{k−2} = 2^m (D^k_{2m} − D^{k−2}_{2m})
= 2^m (2m + 2k − 2)/(2m + k − 2) C(2m + k − 2, k)`** [BDS10, §7], `m ≥ 1`, `k ≥ 2`, `I`
primitive. -/
theorem finrank_spinorHarmonic_two_mul (hm : 0 < m) (hI : I * I = I) (hI0 : I ≠ 0)
    (hprim : ∀ c, ∃ z : ℂ, I * c * I = z • I) {k : ℕ} (hk : 2 ≤ k) :
    Module.finrank ℂ (spinorHarmonicSubmodule I k) =
        Module.finrank ℂ (spinorHomogeneousSubmodule I k) -
          Module.finrank ℂ (spinorHomogeneousSubmodule I (k - 2)) ∧
      Module.finrank ℂ (spinorHarmonicSubmodule I k) =
        2 ^ m * ((2 * m + k - 1).choose k - (2 * m + (k - 2) - 1).choose (k - 2)) ∧
      (Module.finrank ℂ (spinorHarmonicSubmodule I k) : ℝ) =
        2 ^ m * (((2 * m + 2 * k - 2 : ℕ) : ℝ) / ((2 * m + k - 2 : ℕ) : ℝ)) *
          ((2 * m + k - 2).choose k : ℝ) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  have hn : 0 < 2 * m := by omega
  have h1 := finrank_spinorHarmonic_add_two hn hI d
  rw [Nat.add_sub_cancel]
  refine ⟨h1, ?_, ?_⟩
  · rw [h1, finrank_spinorHomogeneous_two_mul hI hI0 hprim,
      finrank_spinorHomogeneous_two_mul hI hI0 hprim, Nat.mul_sub]
  · rw [finrank_spinorHarmonic_eq_mul hn hI, finrank_spinorSpace hI0 hprim,
      finrank_harmonicSubmodule_complex_eq_real hn, Nat.cast_mul,
      finrank_scalarHarmonic_eq_div_mul_choose hn (by omega)]
    push_cast
    ring

/-- **`h_0 = 2^m`, `h_1 = 2^{m+1} m`** [BDS10, §7] on `ℝ^{2m}`, `I` primitive. -/
theorem finrank_spinorHarmonic_two_mul_zero_one (hI : I * I = I) (hI0 : I ≠ 0)
    (hprim : ∀ c, ∃ z : ℂ, I * c * I = z • I) :
    Module.finrank ℂ (spinorHarmonicSubmodule I 0) = 2 ^ m ∧
      Module.finrank ℂ (spinorHarmonicSubmodule I 1) = 2 ^ (m + 1) * m := by
  rw [spinorHarmonicSubmodule_eq_of_lt_two (by norm_num),
    spinorHarmonicSubmodule_eq_of_lt_two (by norm_num),
    finrank_spinorHomogeneous_two_mul hI hI0 hprim, finrank_spinorHomogeneous_two_mul hI hI0 hprim]
  refine ⟨by simp, ?_⟩
  rw [show 2 * m + 1 - 1 = 2 * m by omega, Nat.choose_one_right, pow_succ]
  ring

/-- **`m_k = dim P_k − dim P_{k−1} = 2^m (D^k_{2m} − D^{k−1}_{2m}) = 2^m D^k_{2m−1}
= 2^m C(2m + k − 2, k)`** for `k ≥ 1`, and `m_0 = h_0 = 2^m` [BDS10, §7], `m ≥ 1`, `I`
primitive. -/
theorem finrank_spinorMonogenic_two_mul (hm : 0 < m) (hI : I * I = I) (hI0 : I ≠ 0)
    (hprim : ∀ c, ∃ z : ℂ, I * c * I = z • I) :
    (∀ k, 0 < k →
      Module.finrank ℂ (spinorMonogenicSubmodule I k) =
          Module.finrank ℂ (spinorHomogeneousSubmodule I k) -
            Module.finrank ℂ (spinorHomogeneousSubmodule I (k - 1)) ∧
        Module.finrank ℂ (spinorMonogenicSubmodule I k) =
          2 ^ m * ((2 * m + k - 1).choose k - (2 * m + (k - 1) - 1).choose (k - 1)) ∧
        Module.finrank ℂ (spinorMonogenicSubmodule I k) =
          2 ^ m * ((2 * m - 1) + k - 1).choose k ∧
        Module.finrank ℂ (spinorMonogenicSubmodule I k) = 2 ^ m * (2 * m + k - 2).choose k) ∧
      Module.finrank ℂ (spinorMonogenicSubmodule I 0) = 2 ^ m ∧
      Module.finrank ℂ (spinorMonogenicSubmodule I 0) =
        Module.finrank ℂ (spinorHarmonicSubmodule I 0) := by
  have hn : 0 < 2 * m := by omega
  have hM := finrank_spinorMonogenic_eq hn hI
  rw [finrank_spinorSpace hI0 hprim] at hM
  refine ⟨fun k hk => ?_, by simpa using hM 0, by
    rw [spinorMonogenicSubmodule_zero_eq, spinorHarmonicSubmodule_eq_of_lt_two (by norm_num)]⟩
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  have h1 := finrank_spinorMonogenic_succ hn hI d
  rw [Nat.add_sub_cancel]
  refine ⟨h1, ?_, ?_, hM _⟩
  · rw [h1, finrank_spinorHomogeneous_two_mul hI hI0 hprim,
      finrank_spinorHomogeneous_two_mul hI hI0 hprim, Nat.mul_sub]
  · rw [hM, show 2 * m - 1 + (d + 1) - 1 = 2 * m + (d + 1) - 2 by omega]

/-- **`dim M_k + dim M_{k−1} = 2^m (D^k_{2m} − D^{k−2}_{2m}) = dim H_k`** [BDS10, §7], in accordance
with (7), `m ≥ 1`, `k ≥ 2`, `I` primitive. -/
theorem finrank_spinorMonogenic_add_two_mul (hm : 0 < m) (hI : I * I = I) (hI0 : I ≠ 0)
    (hprim : ∀ c, ∃ z : ℂ, I * c * I = z • I) {k : ℕ} (hk : 2 ≤ k) :
    Module.finrank ℂ (spinorMonogenicSubmodule I k) +
        Module.finrank ℂ (spinorMonogenicSubmodule I (k - 1)) =
      2 ^ m * ((2 * m + k - 1).choose k - (2 * m + (k - 2) - 1).choose (k - 2)) ∧
    Module.finrank ℂ (spinorMonogenicSubmodule I k) +
        Module.finrank ℂ (spinorMonogenicSubmodule I (k - 1)) =
      Module.finrank ℂ (spinorHarmonicSubmodule I k) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  have h := (finrank_spinorHarmonic_succ (by omega) hI d).symm
  rw [Nat.add_sub_cancel]
  exact ⟨h.trans (finrank_spinorHarmonic_two_mul hm hI hI0 hprim hk).2.1, h⟩

end EvenDimension

/-! ### The projection of `H_k(S)` onto `M_k(S)` -/

/-- **The splitting `H_k = (1 + X∂/(m + 2k − 2)) H_k − X∂/(m + 2k − 2) H_k`** [BDS10, p. 9] for
spinor values, `n ≥ 1`, in degree `k + 1`: the first term is in `M_{k+1}(S)`, the second in
`X M_k(S)`. -/
theorem spinorHarmonic_projection (hn : 0 < n) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n} {k : ℕ}
    {f : ComplexCliffordPolynomial n} (hf : f ∈ spinorHarmonicSubmodule I (k + 1))
    (hc : (2 * ((k + 1 : ℕ) : ℝ) + n - 2) ≠ 0) :
    f + (2 * ((k + 1 : ℕ) : ℝ) + n - 2)⁻¹ •
        complexPolynomialPosition n (complexPolynomialDirac n f) ∈
      spinorMonogenicSubmodule I (k + 1) ∧
    (2 * ((k + 1 : ℕ) : ℝ) + n - 2)⁻¹ • complexPolynomialPosition n (complexPolynomialDirac n f) ∈
      spinorMonogenicPositionSubmodule I k := by
  obtain ⟨hH, hS⟩ := hf
  have hreal : ∀ g ∈ homogeneousHarmonicSubmodule n (k + 1),
      g + (2 * ((k + 1 : ℕ) : ℝ) + n - 2)⁻¹ • polynomialPosition (polynomialDirac g) ∈
        homogeneousMonogenicSubmodule n (k + 1) := fun g hg =>
    harmonicMonogenicProjection_eq_add ((mem_homogeneousHarmonicSubmodule g).1 hg).1 hc ▸
      harmonicMonogenicProjection_mem hn hg
  have hD : complexPolynomialDirac n f ∈ spinorMonogenicSubmodule I k := by
    refine ⟨⟨?_, ?_⟩, complexPolynomialDirac_mem_spinorPolynomialSubmodule hS⟩
    · rw [complexPolynomialDirac, complexifyRe_baseChange]
      exact polynomialDiracLinearMap_apply (complexifyRe f) ▸
        polynomialDirac_mem_homogeneousMonogenic_of_harmonic hH.1
    · rw [complexPolynomialDirac, complexifyIm_baseChange]
      exact polynomialDiracLinearMap_apply (complexifyIm f) ▸
        polynomialDirac_mem_homogeneousMonogenic_of_harmonic hH.2
  refine ⟨⟨⟨?_, ?_⟩, add_mem hS (Submodule.smul_of_tower_mem _ _
      (complexPolynomialPosition_mem_spinorPolynomialSubmodule
        (complexPolynomialDirac_mem_spinorPolynomialSubmodule hS)))⟩,
    ⟨(2 * ((k + 1 : ℕ) : ℝ) + n - 2)⁻¹ • complexPolynomialDirac n f,
      Submodule.smul_of_tower_mem _ _ hD, by rw [LinearMap.map_smul_of_tower]⟩⟩
  · rw [map_add, LinearMap.map_smul_of_tower, complexPolynomialPosition, complexPolynomialDirac,
      complexifyRe_baseChange, complexifyRe_baseChange, polynomialDiracLinearMap_apply]
    exact hreal _ hH.1
  · rw [map_add, LinearMap.map_smul_of_tower, complexPolynomialPosition, complexPolynomialDirac,
      complexifyIm_baseChange, complexifyIm_baseChange, polynomialDiracLinearMap_apply]
    exact hreal _ hH.2

end CliffordAnalysis

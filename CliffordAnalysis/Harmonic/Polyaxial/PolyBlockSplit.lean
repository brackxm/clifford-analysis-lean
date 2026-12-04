/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.SeparatelyMonogenicProducts
public import CliffordAnalysis.Spherical.Polyaxial.PolySphereSupBound

/-!
# One block of `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}` inside `Cl_{0,m}`

The integral representation of the projections of the polyaxial decomposition
[DSS92, II.2.2, p. 232] applies the one-sphere kernels `C⁺_{m_j,k_j}` (values in `Cl_{0,m_j}`) to
the `V`-valued functions `f(ω_1, …, ξ_j, …, ω_n)` of one block variable, the others fixed. With
`V = Cl_{0,m}` this needs the left `Cl_{0,m_j}`-module structure of `Cl_{0,m}`: for the block
`M_j` and `T` ranging over the subsets of the other coordinates, `Cl_{0,m} = ⨁_T Cl_{0,m_j} e_T`
(`polyBlockSplitEquiv`), so every `c ∈ Cl_{0,m}` is `∑_T ι_j(π_T c) e_T` with `π_T` linear and
`π_T(ι_j(y) c) = y π_T(c)`. Applied to the coefficients of a Clifford polynomial `F` on `ℝ^m`,
with the coordinates outside the block fixed, this gives Clifford polynomials `F_T` on `ℝ^{m_j}`
(`polyBlockSlice`) which inherit the block operators: `∂_{x_j}`, `E_j` and `x_j` become the
Dirac, Euler and position operators of `ℝ^{m_j}`. A polynomial monogenic and homogeneous of
degree `k` in `x_j` thus slices into spherical monogenics `F_T ∈ M_k(ℝ^{m_j})`.

* `polyIndexEmb`, `polyBlockMap` — the block's coordinates and the algebra embedding
  `ι_j : Cl_{0,m_j} → Cl_{0,m}`, `e_r ↦ e_{polyIndex m j r}`.
* `polyBlockSplit`, `polyBlockSplit_surjective`, `polyBlockSplitEquiv` — **`Cl_{0,m} =
  ⨁_T ι_j(Cl_{0,m_j}) e_T`**: `(a_T) ↦ ∑_T ι_j(a_T) e_T` is onto (its range is a left ideal
  containing `1`, `mul_mem_range_polyBlockSplit`) between spaces of dimension `2^m`
  (`finrank_polyCoblock_fun`), hence a linear isomorphism.
* `polyBlockSplitEquiv_symm_polyBlockMap_mul`, `sum_polyBlockMap_polyBlockSplitEquiv_symm` —
  `π_T(ι_j(y) c) = y π_T(c)` and `c = ∑_T ι_j(π_T c) e_T`.
* `polyBlockSlice`, `cliffordPolynomialRealize_polyBlockSlice` — `F_T(y) = π_T F(x_1, …, y, …,
  x_N)`.
* `polynomialDirac_polyBlockSlice`, `polynomialEuler_polyBlockSlice`,
  `polynomialPosition_polyBlockSlice` — `∂ F_T = (∂_{x_j} F)_T`, `E F_T = (E_j F)_T`,
  `x F_T = (x_j F)_T`.
* `polyBlockSlice_mem_homogeneousMonogenicSubmodule` — **`∂_{x_j} F = 0`, `E_j F = k F` give
  `F_T ∈ M_k(ℝ^{m_j})`**.

## Deviations from the source

The source leaves the module structure implicit: its kernels act on `V`-valued functions, `V` a
spinor space of `Pin(m)`. Here `V = Cl_{0,m}` and the action of `Cl_{0,m_j}` is made explicit by
the splitting, so that the one-sphere results, stated for `Cl_{0,m_j}`-valued polynomials, apply.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ} (m : Fin N → ℕ) (j : Fin N)

/-- The coordinates of the block `j`, as an embedding `Fin m_j ↪ Fin m`. -/
def polyIndexEmb : Fin (m j) ↪ Fin (polyDim m) :=
  ⟨polyIndex m j, polyIndex_injective m j⟩

/-- The embedding `Cl_{0,m_j} → Cl_{0,m}` of the block `j`, `e_r ↦ e_{polyIndex m j r}`. -/
abbrev polyBlockMap : EuclideanCliffordAlgebra (m j) →ₐ[ℝ] EuclideanCliffordAlgebra (polyDim m) :=
  CliffordAlgebra.map (coordExtendIsometry (polyIndexEmb m j))

/-- The subsets of the coordinates outside the block `j`. -/
abbrev PolyCoblock := {T : Finset (Fin (polyDim m)) // T ⊆ (polyBlock m j)ᶜ}

variable {m j}

theorem polyBlockMap_generator (r : Fin (m j)) :
    polyBlockMap m j (euclideanCliffordGenerator r) =
      euclideanCliffordGenerator (polyIndex m j r) :=
  cliffordMap_coordExtend_generator (polyIndexEmb m j) r

theorem not_mem_range_polyIndexEmb {i : Fin (polyDim m)} (hi : i ∉ polyBlock m j) :
    i ∉ Set.range (polyIndexEmb m j) := by
  rintro ⟨r, rfl⟩
  exact hi (mem_polyBlock.2 ⟨r, rfl⟩)

variable (m j)

/-- **The splitting** `(a_T)_T ↦ ∑_T a_T e_T` of `Cl_{0,m}` over the subalgebra `Cl_{0,m_j}` of
the block `j`, `T` ranging over the subsets of the other coordinates and `e_T` the Clifford
monomial. -/
def polyBlockSplit :
    (PolyCoblock m j → EuclideanCliffordAlgebra (m j)) →ₗ[ℝ]
      EuclideanCliffordAlgebra (polyDim m) where
  toFun a := ∑ T, polyBlockMap m j (a T) * euclideanCliffordMonomial _ T.1
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum]

variable {m j}

theorem polyBlockSplit_apply (a : PolyCoblock m j → EuclideanCliffordAlgebra (m j)) :
    polyBlockSplit m j a = ∑ T, polyBlockMap m j (a T) * euclideanCliffordMonomial _ T.1 :=
  rfl

/-- `ι(y) Ψ(a) = Ψ(y a)`. -/
theorem polyBlockMap_mul_polyBlockSplit (y : EuclideanCliffordAlgebra (m j))
    (a : PolyCoblock m j → EuclideanCliffordAlgebra (m j)) :
    polyBlockMap m j y * polyBlockSplit m j a = polyBlockSplit m j fun T => y * a T := by
  simp [polyBlockSplit_apply, Finset.mul_sum, mul_assoc]

theorem polyBlockSplit_single (T : PolyCoblock m j) (c : EuclideanCliffordAlgebra (m j)) :
    polyBlockSplit m j (Pi.single T c) = polyBlockMap m j c * euclideanCliffordMonomial _ T.1 := by
  classical
  rw [polyBlockSplit_apply, Finset.sum_eq_single T]
  · simp
  · intro T' _ hT'
    simp [hT']
  · simp

/-- The range of the splitting is a left ideal. -/
theorem mul_mem_range_polyBlockSplit (x : EuclideanCliffordAlgebra (polyDim m)) :
    ∀ z ∈ LinearMap.range (polyBlockSplit m j), x * z ∈ LinearMap.range (polyBlockSplit m j) := by
  classical
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
      intro z hz
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ r hz
  | ι v =>
      intro z hz
      have hv : CliffordAlgebra.ι (euclideanQuadraticForm (polyDim m)) v =
          ∑ i, v i • euclideanCliffordGenerator i := by
        conv_lhs => rw [show v = ∑ i, v i • standardBasisVector i by
          funext k; simp [standardBasisVector, Pi.single_apply]]
        simp [map_sum, map_smul, euclideanCliffordGenerator]
      rw [hv, Finset.sum_mul]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [smul_mul_assoc]
      refine Submodule.smul_mem _ _ ?_
      obtain ⟨a, rfl⟩ := hz
      by_cases hi : i ∈ polyBlock m j
      · obtain ⟨r, rfl⟩ := mem_polyBlock.1 hi
        rw [← polyBlockMap_generator, polyBlockMap_mul_polyBlockSplit]
        exact ⟨_, rfl⟩
      · rw [polyBlockSplit_apply, Finset.mul_sum]
        refine Submodule.sum_mem _ fun T _ => ?_
        rw [← mul_assoc, generator_mul_cliffordMap _ (not_mem_range_polyIndexEmb hi), mul_assoc,
          euclideanCliffordGenerator, gen_mul_euclideanCliffordMonomial, mul_smul_comm]
        refine Submodule.smul_mem _ _ ?_
        have hT : symmDiff T.1 {i} ⊆ (polyBlock m j)ᶜ := by
          intro t ht
          rcases Finset.mem_symmDiff.1 ht with ⟨ht, _⟩ | ⟨ht, _⟩
          · exact T.2 ht
          · rw [Finset.mem_singleton.1 ht]
            simpa using hi
        exact ⟨Pi.single ⟨_, hT⟩ (CliffordAlgebra.involute (a T)), polyBlockSplit_single _ _⟩
  | mul x y hx hy =>
      intro z hz
      rw [mul_assoc]
      exact hx _ (hy z hz)
  | add x y hx hy =>
      intro z hz
      rw [add_mul]
      exact Submodule.add_mem _ (hx z hz) (hy z hz)

theorem polyBlockSplit_surjective : Function.Surjective (polyBlockSplit m j) := by
  intro x
  have h1 : (1 : EuclideanCliffordAlgebra (polyDim m)) ∈ LinearMap.range (polyBlockSplit m j) :=
    ⟨Pi.single ⟨∅, Finset.empty_subset _⟩ 1, by
      rw [polyBlockSplit_single, map_one, one_mul, euclideanCliffordMonomial_empty]⟩
  simpa using mul_mem_range_polyBlockSplit x 1 h1

theorem card_polyBlock : (polyBlock m j).card = m j := by
  simp [polyBlock]

theorem finrank_polyCoblock_fun :
    Module.finrank ℝ (PolyCoblock m j → EuclideanCliffordAlgebra (m j)) =
      Module.finrank ℝ (EuclideanCliffordAlgebra (polyDim m)) := by
  classical
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    finrank_euclideanCliffordAlgebra, finrank_euclideanCliffordAlgebra]
  have hc : Fintype.card (PolyCoblock m j) = 2 ^ (polyDim m - m j) := by
    rw [show Fintype.card (PolyCoblock m j) = Fintype.card ((polyBlock m j)ᶜ.powerset) from
      Fintype.card_congr (Equiv.subtypeEquivRight fun T => Finset.mem_powerset.symm),
      Fintype.card_coe, Finset.card_powerset, Finset.card_compl, Fintype.card_fin, card_polyBlock]
  have hle : m j ≤ polyDim m := by
    simpa [card_polyBlock] using Finset.card_le_univ (polyBlock m j)
  rw [hc, ← pow_add, Nat.sub_add_cancel hle]

variable (m j) in
/-- **`Cl_{0,m} = ⨁_T Cl_{0,m_j} e_T`**: the splitting is a linear isomorphism. -/
def polyBlockSplitEquiv :
    (PolyCoblock m j → EuclideanCliffordAlgebra (m j)) ≃ₗ[ℝ]
      EuclideanCliffordAlgebra (polyDim m) :=
  LinearEquiv.ofBijective (polyBlockSplit m j)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank finrank_polyCoblock_fun).2
      polyBlockSplit_surjective, polyBlockSplit_surjective⟩

theorem polyBlockSplitEquiv_apply (a : PolyCoblock m j → EuclideanCliffordAlgebra (m j)) :
    polyBlockSplitEquiv m j a = polyBlockSplit m j a :=
  rfl

/-- The components commute with left multiplication by the block: `π_T(ι(y) c) = y π_T(c)`. -/
theorem polyBlockSplitEquiv_symm_polyBlockMap_mul (y : EuclideanCliffordAlgebra (m j))
    (c : EuclideanCliffordAlgebra (polyDim m)) (T : PolyCoblock m j) :
    (polyBlockSplitEquiv m j).symm (polyBlockMap m j y * c) T =
      y * (polyBlockSplitEquiv m j).symm c T := by
  obtain ⟨a, rfl⟩ := (polyBlockSplitEquiv m j).surjective c
  rw [LinearEquiv.symm_apply_apply, polyBlockSplitEquiv_apply, polyBlockMap_mul_polyBlockSplit,
    ← polyBlockSplitEquiv_apply, LinearEquiv.symm_apply_apply]

/-- Reconstruction: `c = ∑_T ι(π_T c) e_T`. -/
theorem sum_polyBlockMap_polyBlockSplitEquiv_symm (c : EuclideanCliffordAlgebra (polyDim m)) :
    ∑ T, polyBlockMap m j ((polyBlockSplitEquiv m j).symm c T) *
      euclideanCliffordMonomial _ T.1 = c := by
  rw [← polyBlockSplit_apply, ← polyBlockSplitEquiv_apply, LinearEquiv.apply_symm_apply]

/-! ## Slicing a Clifford polynomial along one block -/

variable (m j) in
/-- **The `T`-component of the slice** `π_T F(x_1, …, ·, …, x_N)`: the coordinates outside the
block `j` fixed at those of `x`, and the `T`-component `π_T` of the splitting
`Cl_{0,m} = ⨁_T Cl_{0,m_j} e_T` taken of the coefficients. A Clifford polynomial on `ℝ^{m_j}`. -/
def polyBlockSlice (T : PolyCoblock m j) (x : EuclideanPoint (polyDim m)) :
    CliffordPolynomial (polyDim m) →ₗ[ℝ] CliffordPolynomial (m j) :=
  TensorProduct.map ((LinearMap.proj T) ∘ₗ (polyBlockSplitEquiv m j).symm.toLinearMap)
    (polySlice m j x).toLinearMap

theorem polyBlockSlice_tmul (T : PolyCoblock m j) (x : EuclideanPoint (polyDim m))
    (a : EuclideanCliffordAlgebra (polyDim m)) (p : MvPolynomial (Fin (polyDim m)) ℝ) :
    polyBlockSlice m j T x (a ⊗ₜ[ℝ] p) =
      (polyBlockSplitEquiv m j).symm a T ⊗ₜ[ℝ] polySlice m j x p :=
  rfl

/-- **Evaluating the slice** at `y ∈ ℝ^{m_j}` is the `T`-component of `F` at `x` with its block
`j` replaced by `y`. -/
theorem cliffordPolynomialRealize_polyBlockSlice (T : PolyCoblock m j)
    (x : (j : Fin N) → EuclideanPoint (m j)) (F : CliffordPolynomial (polyDim m))
    (y : EuclideanPoint (m j)) :
    cliffordPolynomialRealize (m j) (polyBlockSlice m j T (polyFlattenEquiv m x) F) y =
      (polyBlockSplitEquiv m j).symm
        (cliffordPolynomialRealize (polyDim m) F
          (polyFlattenEquiv m (Function.update x j y))) T := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      rw [polyBlockSlice_tmul]
      change cliffordPolynomialRealize (m j) (CliffordPolynomial.tmul _ _) y =
        (polyBlockSplitEquiv m j).symm
          (cliffordPolynomialRealize (polyDim m) (CliffordPolynomial.tmul _ _) _) T
      rw [cliffordPolynomialRealize_tmul, cliffordPolynomialRealize_tmul, eval_polySlice, map_smul,
        Pi.smul_apply]
  | add F G hF hG => simp only [map_add, Pi.add_apply, hF, hG]

theorem polyBlockSlice_generator_smul (T : PolyCoblock m j) (x : EuclideanPoint (polyDim m))
    (r : Fin (m j)) (F : CliffordPolynomial (polyDim m)) :
    polyBlockSlice m j T x (euclideanCliffordGenerator (polyIndex m j r) • F) =
      euclideanCliffordGenerator r • polyBlockSlice m j T x F := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      rw [TensorProduct.smul_tmul', polyBlockSlice_tmul, polyBlockSlice_tmul,
        TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, ← polyBlockMap_generator,
        polyBlockSplitEquiv_symm_polyBlockMap_mul]
  | add F G hF hG => simp only [smul_add, map_add, hF, hG]

theorem polyBlockSlice_partialDerivative (T : PolyCoblock m j) (x : EuclideanPoint (polyDim m))
    (r : Fin (m j)) (F : CliffordPolynomial (polyDim m)) :
    polyBlockSlice m j T x (polynomialPartialDerivative (polyIndex m j r) F) =
      polynomialPartialDerivative r (polyBlockSlice m j T x F) := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      change polyBlockSlice m j T x (polynomialPartialDerivative _ (CliffordPolynomial.tmul a p)) =
        polynomialPartialDerivative r (polyBlockSlice m j T x (CliffordPolynomial.tmul a p))
      rw [polynomialPartialDerivative_tmul]
      change polyBlockSlice m j T x (a ⊗ₜ[ℝ] _) =
        polynomialPartialDerivative r (polyBlockSlice m j T x (a ⊗ₜ[ℝ] p))
      rw [polyBlockSlice_tmul, polyBlockSlice_tmul, polySlice_pderiv]
      exact (polynomialPartialDerivative_tmul r _ _).symm
  | add F G hF hG => simp only [map_add, hF, hG]

theorem polyBlockSlice_coordinateMultiplication (T : PolyCoblock m j)
    (x : EuclideanPoint (polyDim m)) (r : Fin (m j)) (F : CliffordPolynomial (polyDim m)) :
    polyBlockSlice m j T x (polynomialCoordinateMultiplication (polyIndex m j r) F) =
      polynomialCoordinateMultiplication r (polyBlockSlice m j T x F) := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      change polyBlockSlice m j T x
          (polynomialCoordinateMultiplication _ (CliffordPolynomial.tmul a p)) =
        polynomialCoordinateMultiplication r (polyBlockSlice m j T x (CliffordPolynomial.tmul a p))
      rw [polynomialCoordinateMultiplication_tmul]
      change polyBlockSlice m j T x (a ⊗ₜ[ℝ] _) =
        polynomialCoordinateMultiplication r (polyBlockSlice m j T x (a ⊗ₜ[ℝ] p))
      rw [polyBlockSlice_tmul, polyBlockSlice_tmul, map_mul, polySlice_X_polyIndex]
      exact (polynomialCoordinateMultiplication_tmul r _ _).symm
  | add F G hF hG => simp only [map_add, hF, hG]

/-- Slicing turns the Dirac operator of the block into the Dirac operator of `ℝ^{m_j}`. -/
theorem polynomialDirac_polyBlockSlice (T : PolyCoblock m j) (x : EuclideanPoint (polyDim m))
    (F : CliffordPolynomial (polyDim m)) :
    polynomialDirac (polyBlockSlice m j T x F) =
      polyBlockSlice m j T x (blockDirac (polyBlock m j) F) := by
  change ∑ r, euclideanCliffordGenerator r • polynomialPartialDerivative r _ = _
  rw [blockDirac_apply, polyBlock, Finset.sum_map, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Function.Embedding.coeFn_mk, polyBlockSlice_generator_smul,
    polyBlockSlice_partialDerivative]

/-- Slicing turns the Euler operator of the block into the Euler operator of `ℝ^{m_j}`. -/
theorem polynomialEuler_polyBlockSlice (T : PolyCoblock m j) (x : EuclideanPoint (polyDim m))
    (F : CliffordPolynomial (polyDim m)) :
    polynomialEuler (polyBlockSlice m j T x F) =
      polyBlockSlice m j T x (blockEuler (polyBlock m j) F) := by
  rw [polynomialEuler_eq_sum, blockEuler_apply, polyBlock, Finset.sum_map, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Function.Embedding.coeFn_mk, polyBlockSlice_coordinateMultiplication,
    polyBlockSlice_partialDerivative]

/-- Slicing turns the vector variable of the block into the vector variable of `ℝ^{m_j}`. -/
theorem polynomialPosition_polyBlockSlice (T : PolyCoblock m j) (x : EuclideanPoint (polyDim m))
    (F : CliffordPolynomial (polyDim m)) :
    polynomialPosition (polyBlockSlice m j T x F) =
      polyBlockSlice m j T x (blockPosition (polyBlock m j) F) := by
  rw [polynomialPosition_eq_sum, blockPosition_apply, polyBlock, Finset.sum_map, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Function.Embedding.coeFn_mk, polyBlockSlice_generator_smul,
    polyBlockSlice_coordinateMultiplication]

/-- **The slices of a polynomial monogenic and homogeneous of degree `k` in the block `j` are
spherical monogenics of degree `k` on `ℝ^{m_j}`.** -/
theorem polyBlockSlice_mem_homogeneousMonogenicSubmodule {k : ℕ}
    {F : CliffordPolynomial (polyDim m)} (hD : blockDirac (polyBlock m j) F = 0)
    (hE : blockEuler (polyBlock m j) F = (k : ℝ) • F) (T : PolyCoblock m j)
    (x : EuclideanPoint (polyDim m)) :
    polyBlockSlice m j T x F ∈ homogeneousMonogenicSubmodule (m j) k := by
  rw [mem_homogeneousMonogenicSubmodule]
  refine ⟨mem_homogeneous_of_polynomialEuler_eq ?_, ?_⟩
  · rw [polynomialEuler_polyBlockSlice, hE, map_smul]
  · change polynomialDirac _ = 0
    rw [polynomialDirac_polyBlockSlice, hD, map_zero]

end CliffordAnalysis

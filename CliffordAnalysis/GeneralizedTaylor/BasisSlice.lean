/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.Basis

/-!
# The space `W_k` of the generalized Taylor basis is `M⁺(p, k; C)`

For `ℝ^{a+b} = ℝ^a × ℝ^b`, the space `W_k` (`GeneralizedTaylor/Basis.lean`), the real span of
the slices `x ↦ P(x, y)` at every `y` of the polynomials `P` monogenic and homogeneous of degree `k`
in `x`, is the space of the slices at `y = 0` alone, and each of them is the slice of a polynomial
free of `y`: `W_k` consists of the inner spherical monogenics of degree `k` in `x` alone, with
values in `Cl_{0,a+b}`, the space `M⁺(p, k; C)` of [DSS92, II.5.2, Theorem 5.2.4, p. 270].

Substituting the constants `y` for the variables of the second block, `σ_y`, commutes with `∂_{x_i}`
and with multiplication by `x_i` (`pderiv_freezeSecond`, `freezeSecond_X_mul`), so with `∂_x` and
`E_x` (`blockDirac_freezeSecondPoly`, `blockEuler_freezeSecondPoly`); it keeps `M⁺` of the block `x`
and kills `∂_{y_j}`.

* `freezeSecond`, `freezeSecondPoly` — `σ_y`, on scalar and on Clifford-valued polynomials.
* `freezeSecondPoly_mem` — `σ_y` maps `M⁺` of degree `k` in `x` into itself.
* `polynomialPartialDerivative_freezeSecondPoly` — **`σ_y P` is free of `y`**: `∂_{y_j} σ_y P = 0`.
* `blockSlice_freezeSecondPoly` — the slice at any `y'` of `σ_y P` is the slice at `y` of `P`.
* `generalizedTaylorSpace_eq_map_blockSlice_zero` — **`W_k` is the space of the slices at `0`**.
* `generalizedTaylorSpace_eq_map_free` — **`W_k` is the space of the slices of the polynomials in
  `M⁺` free of `y`**, the inner spherical monogenics of degree `k` in `x` alone.

## Deviations from the source

Values are compared through their coordinates; `M⁺(p, k; C)` is read as the polynomials on
`ℝ^{a+b}` free of `y`, monogenic and homogeneous of degree `k` in `x`, with values in `Cl_{0,a+b}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial

open ClassicalAnalysis

namespace CliffordAnalysis

variable {a b : ℕ}

/-- **`σ_y`**: the substitution of the constants `y` for the variables of the second block,
`q(x, ·) ↦ q(x, y)`, as a polynomial on `ℝ^{a+b}`. -/
def freezeSecond (y : EuclideanPoint b) :
    MvPolynomial (Fin (a + b)) ℝ →ₐ[ℝ] MvPolynomial (Fin (a + b)) ℝ :=
  aeval (Fin.append (fun i => X (Fin.castAdd b i)) (fun j => C (y j)))

theorem freezeSecond_X_castAdd (y : EuclideanPoint b) (i : Fin a) :
    freezeSecond y (X (Fin.castAdd b i)) = X (Fin.castAdd b i) := by
  simp [freezeSecond, Fin.append_left]

theorem freezeSecond_X_natAdd (y : EuclideanPoint b) (j : Fin b) :
    freezeSecond (a := a) y (X (Fin.natAdd a j)) = C (y j) := by
  simp [freezeSecond, Fin.append_right]

theorem eval_freezeSecond (y y' : EuclideanPoint b) (x : EuclideanPoint a)
    (q : MvPolynomial (Fin (a + b)) ℝ) :
    eval (Fin.append x y') (freezeSecond y q) = eval (Fin.append x y) q := by
  have h : (aeval (Fin.append x y')).comp (freezeSecond (a := a) y) = aeval (Fin.append x y) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;>
      simp [freezeSecond, Fin.append_left, Fin.append_right]
  exact congrArg (fun φ : MvPolynomial (Fin (a + b)) ℝ →ₐ[ℝ] ℝ => φ q) h

/-- `σ_y` commutes with `∂_{x_i}`. -/
theorem pderiv_freezeSecond (y : EuclideanPoint b) (i : Fin a) (q : MvPolynomial (Fin (a + b)) ℝ) :
    pderiv (Fin.castAdd b i) (freezeSecond y q) = freezeSecond y (pderiv (Fin.castAdd b i) q) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
      have hX : pderiv (Fin.castAdd b i) (freezeSecond y (X j)) =
          freezeSecond y (pderiv (Fin.castAdd b i) (X j)) := by
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · rw [freezeSecond_X_castAdd, pderiv_X]
          by_cases h : i = j
          · subst h; simp
          · have h' : Fin.castAdd b j ≠ Fin.castAdd b i := fun e =>
              h (Fin.castAdd_injective _ _ e).symm
            rw [Pi.single_eq_of_ne h', map_zero]
        · rw [freezeSecond_X_natAdd, pderiv_X, pderiv_C]
          have h' : Fin.natAdd a j ≠ Fin.castAdd b i := fun e => by
            have := congrArg Fin.val e; simp at this; omega
          rw [Pi.single_eq_of_ne h', map_zero]
      rw [map_mul, Derivation.leibniz, Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, hp, hX]

/-- `σ_y` kills `∂_{y_j}`. -/
theorem pderiv_natAdd_freezeSecond (y : EuclideanPoint b) (j : Fin b)
    (q : MvPolynomial (Fin (a + b)) ℝ) : pderiv (Fin.natAdd a j) (freezeSecond y q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p i hp =>
      have hX : pderiv (Fin.natAdd a j) (freezeSecond y (X i)) = 0 := by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · rw [freezeSecond_X_castAdd, pderiv_X]
          have h' : Fin.castAdd b i ≠ Fin.natAdd a j := fun e => by
            have := congrArg Fin.val e; simp at this; omega
          rw [Pi.single_eq_of_ne h']
        · rw [freezeSecond_X_natAdd, pderiv_C]
      rw [map_mul, Derivation.leibniz, hp, hX, smul_zero, smul_zero, add_zero]

/-- `σ_y` commutes with multiplication by `x_i`. -/
theorem freezeSecond_X_mul (y : EuclideanPoint b) (i : Fin a) (q : MvPolynomial (Fin (a + b)) ℝ) :
    freezeSecond y (X (Fin.castAdd b i) * q) = X (Fin.castAdd b i) * freezeSecond y q := by
  rw [map_mul, freezeSecond_X_castAdd]

/-- **`σ_y` on Clifford-valued polynomials**, acting on the scalar factor. -/
def freezeSecondPoly (y : EuclideanPoint b) :
    CliffordPolynomial (a + b) →ₗ[EuclideanCliffordAlgebra (a + b)] CliffordPolynomial (a + b) :=
  TensorProduct.AlgebraTensorModule.lTensor (EuclideanCliffordAlgebra (a + b))
    (EuclideanCliffordAlgebra (a + b)) (freezeSecond y).toLinearMap

theorem freezeSecondPoly_tmul (y : EuclideanPoint b) (c : EuclideanCliffordAlgebra (a + b))
    (p : MvPolynomial (Fin (a + b)) ℝ) :
    freezeSecondPoly y (CliffordPolynomial.tmul c p) =
      CliffordPolynomial.tmul c (freezeSecond y p) :=
  rfl

theorem freezeSecondPoly_smul (y : EuclideanPoint b) (r : ℝ) (P : CliffordPolynomial (a + b)) :
    freezeSecondPoly y (r • P) = r • freezeSecondPoly y P :=
  ((freezeSecondPoly y).restrictScalars ℝ).map_smul r P

theorem polynomialPartialDerivative_castAdd_freezeSecondPoly (y : EuclideanPoint b) (i : Fin a)
    (P : CliffordPolynomial (a + b)) :
    polynomialPartialDerivative (Fin.castAdd b i) (freezeSecondPoly y P) =
      freezeSecondPoly y (polynomialPartialDerivative (Fin.castAdd b i) P) := by
  induction P using TensorProduct.inductionOn with
  | tmul c p =>
      change polynomialPartialDerivative _ (freezeSecondPoly y (CliffordPolynomial.tmul c p)) =
        freezeSecondPoly y (polynomialPartialDerivative _ (CliffordPolynomial.tmul c p))
      rw [freezeSecondPoly_tmul, polynomialPartialDerivative_tmul, polynomialPartialDerivative_tmul,
        freezeSecondPoly_tmul, pderiv_freezeSecond]
  | add P Q hP hQ => simp only [map_add, hP, hQ]

/-- **`σ_y P` is free of `y`**: `∂_{y_j} σ_y P = 0`. -/
theorem polynomialPartialDerivative_freezeSecondPoly (y : EuclideanPoint b) (j : Fin b)
    (P : CliffordPolynomial (a + b)) :
    polynomialPartialDerivative (Fin.natAdd a j) (freezeSecondPoly y P) = 0 := by
  induction P using TensorProduct.inductionOn with
  | tmul c p =>
      change polynomialPartialDerivative _ (freezeSecondPoly y (CliffordPolynomial.tmul c p)) = 0
      rw [freezeSecondPoly_tmul, polynomialPartialDerivative_tmul, pderiv_natAdd_freezeSecond]
      simp
  | add P Q hP hQ => simp only [map_add, hP, hQ, add_zero]

theorem polynomialCoordinateMultiplication_castAdd_freezeSecondPoly (y : EuclideanPoint b)
    (i : Fin a) (P : CliffordPolynomial (a + b)) :
    polynomialCoordinateMultiplication (Fin.castAdd b i) (freezeSecondPoly y P) =
      freezeSecondPoly y (polynomialCoordinateMultiplication (Fin.castAdd b i) P) := by
  induction P using TensorProduct.inductionOn with
  | tmul c p =>
      change polynomialCoordinateMultiplication _
          (freezeSecondPoly y (CliffordPolynomial.tmul c p)) =
        freezeSecondPoly y (polynomialCoordinateMultiplication _ (CliffordPolynomial.tmul c p))
      rw [freezeSecondPoly_tmul, polynomialCoordinateMultiplication_tmul,
        polynomialCoordinateMultiplication_tmul, freezeSecondPoly_tmul, freezeSecond_X_mul]
  | add P Q hP hQ => simp only [map_add, hP, hQ]

/-- `σ_y` commutes with `∂_x`. -/
theorem blockDirac_freezeSecondPoly (y : EuclideanPoint b) (P : CliffordPolynomial (a + b)) :
    blockDirac (firstBlock a b) (freezeSecondPoly y P) =
      freezeSecondPoly y (blockDirac (firstBlock a b) P) := by
  rw [blockDirac_apply, blockDirac_apply, map_sum]
  simp only [firstBlock, Finset.sum_map, Fin.castAddEmb_apply, map_smul,
    polynomialPartialDerivative_castAdd_freezeSecondPoly]

/-- `σ_y` commutes with `E_x`. -/
theorem blockEuler_freezeSecondPoly (y : EuclideanPoint b) (P : CliffordPolynomial (a + b)) :
    blockEuler (firstBlock a b) (freezeSecondPoly y P) =
      freezeSecondPoly y (blockEuler (firstBlock a b) P) := by
  simp only [blockEuler, LinearMap.sum_apply, map_sum, firstBlock, Finset.sum_map,
    Fin.castAddEmb_apply, LinearMap.restrictScalars_apply, LinearMap.comp_apply,
    polynomialPartialDerivative_castAdd_freezeSecondPoly,
    polynomialCoordinateMultiplication_castAdd_freezeSecondPoly]

/-- **`σ_y` keeps `M⁺` of degree `k` in `x`**. -/
theorem freezeSecondPoly_mem {k : ℕ} (y : EuclideanPoint b) {P : CliffordPolynomial (a + b)}
    (hP : P ∈ blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k) :
    freezeSecondPoly y P ∈ blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k :=
  fun j => ⟨by
    change blockDirac (firstBlock a b) _ = 0
    rw [blockDirac_freezeSecondPoly, show blockDirac (firstBlock a b) P = 0 from (hP j).1,
      map_zero],
    by
    change blockEuler (firstBlock a b) _ = _
    rw [blockEuler_freezeSecondPoly,
      show blockEuler (firstBlock a b) P = (k : ℝ) • P from (hP j).2, freezeSecondPoly_smul]⟩

/-- **The slice at any `y'` of `σ_y P` is the slice at `y` of `P`.** -/
theorem blockSlice_freezeSecondPoly (y y' : EuclideanPoint b) (P : CliffordPolynomial (a + b)) :
    blockSlice y' (freezeSecondPoly y P) = blockSlice y P := by
  induction P using TensorProduct.inductionOn with
  | tmul c p =>
      funext x
      change blockSlice y' (freezeSecondPoly y (CliffordPolynomial.tmul c p)) x =
        blockSlice y (CliffordPolynomial.tmul c p) x
      have h : cliffordPolynomialRealize (a + b) (CliffordPolynomial.tmul c (freezeSecond y p))
          (Fin.append x y') = cliffordPolynomialRealize (a + b) (CliffordPolynomial.tmul c p)
            (Fin.append x y) := by
        rw [cliffordPolynomialRealize_tmul, cliffordPolynomialRealize_tmul, eval_freezeSecond]
      rw [freezeSecondPoly_tmul, blockSlice_apply, blockSlice_apply, cliffordCoordinates_apply,
        cliffordCoordinates_apply, h]
  | add P Q hP hQ => simp only [map_add, hP, hQ]

/-- **`W_k` is the space of the slices at `y = 0`** ([DSS92, II.5.2, Theorem 5.2.4, p. 270]): the
slice at `y` of `P ∈ M⁺` is the slice at `0` of `σ_y P ∈ M⁺`. -/
theorem generalizedTaylorSpace_eq_map_blockSlice_zero (k : ℕ) :
    generalizedTaylorSpace a b k =
      (blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k).map
        (blockSlice 0) := by
  refine le_antisymm (iSup_le fun y => ?_) (le_iSup (fun y : EuclideanPoint b =>
    (blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k).map (blockSlice y)) 0)
  rintro _ ⟨P, hP, rfl⟩
  exact ⟨freezeSecondPoly y P, freezeSecondPoly_mem y hP, blockSlice_freezeSecondPoly y 0 P⟩

/-- **`W_k` is spanned by the inner spherical monogenics of degree `k` in `x` alone**
([DSS92, II.5.2, Theorem 5.2.4, p. 270, `M⁺(p, k; C)`]): `W_k` is the image under the slice at `0`
of the polynomials in `M⁺` of degree `k` in `x` that are free of `y` (`∂_{y_j} P = 0` for every
`j`), with values in `Cl_{0,a+b}`; their slices at every `y` agree. -/
theorem generalizedTaylorSpace_eq_map_free (k : ℕ) :
    generalizedTaylorSpace a b k =
      ((blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k) ⊓
        ⨅ j : Fin b, LinearMap.ker
          ((polynomialPartialDerivative (Fin.natAdd a j)).restrictScalars ℝ)).map
        (blockSlice 0) := by
  rw [generalizedTaylorSpace_eq_map_blockSlice_zero]
  refine le_antisymm ?_ (Submodule.map_mono inf_le_left)
  rintro _ ⟨P, hP, rfl⟩
  refine ⟨freezeSecondPoly 0 P, ⟨freezeSecondPoly_mem 0 hP, ?_⟩, blockSlice_freezeSecondPoly 0 0 P⟩
  exact Submodule.mem_iInf _ |>.2 fun j =>
    LinearMap.mem_ker.2 (polynomialPartialDerivative_freezeSecondPoly 0 j P)

end CliffordAnalysis

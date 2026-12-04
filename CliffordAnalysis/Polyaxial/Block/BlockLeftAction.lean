/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.PolyBlockSplit
public import CliffordAnalysis.Polyaxial.Block.NBlockFueterExpansion

/-!
# The block actions of the source: left multiplication in `Cl_{0,m}`

In [DSS92, II.3.1–3.3, pp. 243–246] the values of a separately monogenic function on
`ℝ^m = ℝ^{m₀} × ⋯ × ℝ^{m_{N−1}}` lie in `V = Cl_{0,m}`, and block `j` acts by left multiplication
through the embedding `ι_j : Cl_{0,m_j} → Cl_{0,m}`, `e_r ↦ e_{polyIndex m j r}` (`polyBlockMap`).
This file makes that action an algebra homomorphism `ρ_j` on the coordinates of `Cl_{0,m}`, so
that the `N`-block results stated for actions `ρ_j` on a space `W` apply, and derives the
commutation hypothesis of Theorem 3.3.1 (i): the products of the Fueter polynomials are inner
separately spherical monogenics in the source's setting, unconditionally.

* `polyBlockLeftAction m j` — `ρ_j(A) w = ι_j(A) w` in coordinates;
  `polyBlockLeftAction_apply`, `actDirac_polyBlockLeftAction` — `ρ_j(A)` is left multiplication
  by `ι_j(A)`, and the block Dirac operator is the source's `∂_{x_j} = ∑_r e_{(j,r)} ∂_{x_{(j,r)}}`
  [DSS92, II.3.1, (iv), p. 243].
* `commute_generator_mul_generator` — `e_p e_q` commutes with `e_r` for `r ∉ {p, q}`;
  `commute_polyBlockLeftAction` — for `i ≠ j`, `ρ_i(e_p e_q)` commutes with `ρ_j(e_r)`, the blocks
  being disjoint (`polyIndex_block_eq`).
* `polyBlockFueterProduct_polyBlockLeftAction` — `V_{(s)}(x) w = ι₀(V_{s₀}(x₀)) ⋯
  ι_{N−1}(V_{s_{N−1}}(x_{N−1})) w`, the product in `Cl_{0,m}`.
* `isSepDiagPoly_polyBlockFueterProduct_polyBlockLeftAction` — **Theorem 3.3.1 (i)**
  [DSS92, II.3.3, p. 245] in the source's setting: `x ↦ V_{(s)}(x) w` is, in each block `j`,
  homogeneous of degree `k_j` and monogenic, `Cl_{0,m}`-valued.

## Deviations from the source

The blocks have dimensions `a_j + 1`, as in `Polyaxial/Block/NBlockFueterExpansion.lean` (the Fueter
variables of a block single out its first coordinate); values in `Cl_{0,m}` are taken in
coordinates (`EuclideanCliffordCoordinates`), which carry the norm.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ}

/-- **The action of block `j` in the source's setting**: `Cl_{0,m_j}` acting on `Cl_{0,m}`, in
coordinates, by left multiplication through the block embedding `ι_j` (`polyBlockMap`). -/
def polyBlockLeftAction (m : Fin N → ℕ) (j : Fin N) :
    EuclideanCliffordAlgebra (m j) →ₐ[ℝ]
      Module.End ℝ (EuclideanCliffordCoordinates (polyDim m)) :=
  ((euclideanCliffordCoordinateEquiv (polyDim m)).conjAlgEquiv ℝ).toAlgHom.comp
    ((Algebra.lmul ℝ _).comp (polyBlockMap m j))

/-- `ρ_j(A)` is left multiplication by `ι_j(A)`. -/
theorem polyBlockLeftAction_apply (m : Fin N → ℕ) (j : Fin N) (A : EuclideanCliffordAlgebra (m j))
    (C : EuclideanCliffordAlgebra (polyDim m)) :
    polyBlockLeftAction m j A (euclideanCliffordCoordinateEquiv (polyDim m) C) =
      euclideanCliffordCoordinateEquiv (polyDim m) (polyBlockMap m j A * C) := by
  simp [polyBlockLeftAction, LinearEquiv.conjAlgEquiv_apply]

/-- With `V = Cl_{0,m}`, `actDirac` of block `j` is the source's
`∂_{x_j} = ∑_r e_{(j,r)} ∂_{x_{(j,r)}}` [DSS92, II.3.1, (iv), p. 243]. -/
theorem actDirac_polyBlockLeftAction (m : Fin N → ℕ) (j : Fin N)
    (g : EuclideanPoint (m j) → EuclideanCliffordCoordinates (polyDim m))
    (x : EuclideanPoint (m j)) :
    actDirac (polyBlockLeftAction m j) g x = euclideanCliffordCoordinateEquiv (polyDim m)
      (∑ r, euclideanCliffordGenerator (polyIndex m j r) *
        (euclideanCliffordCoordinateEquiv (polyDim m)).symm (coordPartial r g x)) := by
  rw [actDirac, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  conv_lhs =>
    rw [← (euclideanCliffordCoordinateEquiv (polyDim m)).apply_symm_apply (coordPartial r g x)]
  rw [polyBlockLeftAction_apply]
  exact congrArg _ (congrArg (· * _) (polyBlockMap_generator r))

/-- `e_p e_q` commutes with `e_r` for `r ∉ {p, q}`. -/
theorem commute_generator_mul_generator {n : ℕ} {p q r : Fin n} (hp : p ≠ r) (hq : q ≠ r) :
    Commute (euclideanCliffordGenerator p * euclideanCliffordGenerator q)
      (euclideanCliffordGenerator r) := by
  have h1 : euclideanCliffordGenerator q * euclideanCliffordGenerator r =
      -(euclideanCliffordGenerator r * euclideanCliffordGenerator q) :=
    eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute hq)
  have h2 : euclideanCliffordGenerator p * euclideanCliffordGenerator r =
      -(euclideanCliffordGenerator r * euclideanCliffordGenerator p) :=
    eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute hp)
  show _ * _ = _ * _
  rw [mul_assoc, h1, mul_neg, ← mul_assoc, h2, neg_mul, neg_neg, mul_assoc]

/-- **The commutation hypothesis of Theorem 3.3.1 (i) holds in the source's setting**: for
`i ≠ j`, `ρ_i(e_p e_q)` commutes with `ρ_j(e_r)`, left multiplications by `e_{(i,p)} e_{(i,q)}`
and `e_{(j,r)}`, distinct blocks having distinct coordinates. -/
theorem commute_polyBlockLeftAction (m : Fin N → ℕ) {i j : Fin N} (hij : i ≠ j)
    (p q : Fin (m i)) (r : Fin (m j)) :
    Commute (polyBlockLeftAction m i
        (CliffordAlgebra.ι (euclideanQuadraticForm (m i)) (standardBasisVector p) *
          CliffordAlgebra.ι (euclideanQuadraticForm (m i)) (standardBasisVector q)))
      (polyBlockLeftAction m j
        (CliffordAlgebra.ι (euclideanQuadraticForm (m j)) (standardBasisVector r))) := by
  have hc : Commute (polyBlockMap m i
        (euclideanCliffordGenerator p * euclideanCliffordGenerator q))
      (polyBlockMap m j (euclideanCliffordGenerator r)) := by
    rw [map_mul, polyBlockMap_generator, polyBlockMap_generator, polyBlockMap_generator]
    exact commute_generator_mul_generator (fun h => hij (polyIndex_block_eq m h))
      (fun h => hij (polyIndex_block_eq m h))
  exact hc.map (((euclideanCliffordCoordinateEquiv (polyDim m)).conjAlgEquiv ℝ).toAlgHom.comp
    (Algebra.lmul ℝ _))

/-- In the source's setting the product of the Fueter polynomials acts by left multiplication:
`V_{(s)}(x) w = ι₀(V_{s₀}(x₀)) ⋯ ι_{N−1}(V_{s_{N−1}}(x_{N−1})) w` in `Cl_{0,m}`. -/
theorem polyBlockFueterProduct_polyBlockLeftAction {a k : Fin N → ℕ}
    (s : ∀ j, Fin (k j) → Fin (a j)) (x : ∀ j, EuclideanPoint (a j + 1))
    (C : EuclideanCliffordAlgebra (polyDim fun j => a j + 1)) :
    polyBlockFueterProduct (fun j => polyBlockLeftAction (fun j => a j + 1) j) s x
        (euclideanCliffordCoordinateEquiv _ C) =
      euclideanCliffordCoordinateEquiv _ ((List.ofFn fun j =>
        polyBlockMap (fun j => a j + 1) j (blockFueterPolynomial (s j) (x j))).prod * C) := by
  have h : (List.ofFn fun j => polyBlockLeftAction (fun j => a j + 1) j
      (blockFueterPolynomial (s j) (x j))).prod =
      (((euclideanCliffordCoordinateEquiv _).conjAlgEquiv ℝ).toAlgHom.comp
        (Algebra.lmul ℝ _)) ((List.ofFn fun j =>
          polyBlockMap (fun j => a j + 1) j (blockFueterPolynomial (s j) (x j))).prod) := by
    rw [map_list_prod, List.map_ofFn]
    rfl
  rw [polyBlockFueterProduct, h]
  simp [LinearEquiv.conjAlgEquiv_apply]

/-- **Theorem 3.3.1 (i) in the source's setting** [DSS92, II.3.3, p. 245]: with values in
`Cl_{0,m}`, `m = ∑ⱼ (a_j + 1)`, and block `j` acting by left multiplication through `ι_j`,
`x ↦ ι₀(V_{s₀}(x₀)) ⋯ ι_{N−1}(V_{s_{N−1}}(x_{N−1})) w` is, in each block `j`, homogeneous of
degree `k_j` and monogenic; no hypothesis remains (`commute_polyBlockLeftAction`). -/
theorem isSepDiagPoly_polyBlockFueterProduct_polyBlockLeftAction {a k : Fin N → ℕ}
    (s : ∀ j, Fin (k j) → Fin (a j)) (w : EuclideanCliffordCoordinates (polyDim fun j => a j + 1)) :
    IsSepDiagPoly (fun j => polyBlockLeftAction (fun j => a j + 1) j) k
      fun x => polyBlockFueterProduct (fun j => polyBlockLeftAction (fun j => a j + 1) j) s x w :=
  isSepDiagPoly_polyBlockFueterProduct
    (fun _ _ hij p q r => commute_polyBlockLeftAction (fun j => a j + 1) hij p q r) s w

end CliffordAnalysis

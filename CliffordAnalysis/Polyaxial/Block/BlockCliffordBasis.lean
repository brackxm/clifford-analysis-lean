/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockLeftAction
public import CliffordAnalysis.Polyaxial.Block.NBlockSeparatelyMonogenicTaylorDerivatives

/-!
# The basis `V_{(s)} e_A` and the Taylor series of `N` blocks in `Cl_{0,m}`

[DSS92, II.3.3, Theorems 3.3.1 and 3.3.2, pp. 245–246] in the source's setting: values in
`Cl_{0,m}`, `m = ∑ⱼ (a_j + 1)`, block `j` acting by left multiplication through
`ι_j : Cl_{0,a_j+1} → Cl_{0,m}` (`polyBlockLeftAction`). With
`V_{(s)}(x) = ι₀(V_{s₀}(x₀)) ⋯ ι_{N−1}(V_{s_{N−1}}(x_{N−1})) ∈ Cl_{0,m}` (`polyFueterMonomial`) and
`e_A` the Clifford monomials, the real span of the `V_{(s)} e_A` is the space of inner separately
spherical monogenics of degree `(k)`, with unique coefficients: the source's basis (Theorem 3.3.1,
and the remark after it, p. 246, for `V = Cl_{0,m}`). The Taylor series of Theorem 3.3.2 is then
written in this basis.

* `isSepDiagPoly_polyFueterMonomial_mul` — **(i)**: `x ↦ V_{(s)}(x) C` is, in each block,
  homogeneous of degree `k_j` and monogenic, for every `C ∈ Cl_{0,m}`.
* `IsSepDiagPoly.eq_sum_polyFueterMonomial` — **spanning**: an inner separately spherical
  monogenic `F` of degree `(k)` is
  `F(x) = ∑_{(s)} ∑_A ((∏ⱼ kⱼ!)⁻¹ a_{(s),A}(F)) V_{(s)}(x) e_A`, `a_{(s),A}(F)` the `e_A`-coordinate
  of the mixed derivative `a_{(s)}(F)` at the origin.
* `eq_polyBlockTaylorCoeff_of_eq_sum_polyFueterMonomial` — **uniqueness**: if
  `F(x) = ∑_{(s)} ∑_A d_{(s),A} V_{(s)}(x) e_A` with `d` symmetric in each word, then
  `d_{(s),A} = (∏ⱼ kⱼ!)⁻¹ a_{(s),A}(F)`; `eq_zero_of_sum_polyFueterMonomial_mul_monomial` — the
  `V_{(s)} e_A` are linearly independent over symmetric families.
* `hasSum_sum_polyFueterMonomial` — **Theorem 3.3.2 in `Cl_{0,m}`**: for `f` separately monogenic
  near `∏ⱼ B̄(0, Rⱼ)`, continuous there, and `x` in the open product,
  `f(x) = ∑_{(k)} ∑_{(s)} ∑_A ((∏ⱼ kⱼ!)⁻¹ a_{(s),A}(f)) V_{(s)}(x) e_A`, the coordinates of the
  mixed derivatives `(∏ⱼ ∂^{(s)_j}_{x_j}) f(0)`; `eq_coeff_of_hasSum_sum_polyFueterMonomial` —
  the coefficients of any such expansion of `f`, symmetric in each word, are these.

## Deviations from the source

The source indexes its basis by combinations `(i)_{j,k_j}` (multisets); here the index is words
`s_j ∈ {1,…,a_j}^{k_j}` and the coefficient families are symmetric in each word, so that the
uniqueness reads: two symmetric families giving the same function coincide. Convergence is in the
coordinates of `Cl_{0,m}` (`euclideanCliffordCoordinateEquiv`), which carry the norm; blocks have
dimension `a_j + 1 ≥ 2` for the series, and `f` is continuous on the closed product and `C¹` in
each block, as in `Polyaxial/Block/NBlockSeparatelyMonogenicTaylor.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set

open ClassicalAnalysis

namespace CliffordAnalysis

/-- The coordinates of `∑_A t_A e_A` are `t`. -/
theorem euclideanCliffordCoordinateEquiv_sum_smul_monomial {n : ℕ} (t : Finset (Fin n) → ℝ) :
    euclideanCliffordCoordinateEquiv n (∑ A, t A • euclideanCliffordMonomial n A) = t := by
  classical
  funext B
  simp [← euclideanCliffordBasis_eq_monomial, euclideanCliffordCoordinateEquiv, Pi.single_apply]

/-- Every `C ∈ Cl_{0,m}` is `∑_A C_A e_A`, `C_A` its coordinates
(`sum_coord_smul_euclideanCliffordMonomial`, read the other way). -/
theorem eq_sum_coord_smul_monomial {n : ℕ} (C : EuclideanCliffordAlgebra n) :
    C = ∑ A, euclideanCliffordCoordinateEquiv n C A • euclideanCliffordMonomial n A :=
  (sum_coord_smul_euclideanCliffordMonomial C).symm

variable {N : ℕ} {a : Fin N → ℕ}

/-- The block actions of the source: block `j` acts on `Cl_{0,m}`, `m = ∑ⱼ (a_j + 1)`, by left
multiplication through `ι_j`. -/
abbrev sourceBlockAction (a : Fin N → ℕ) :
    ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ]
      Module.End ℝ (EuclideanCliffordCoordinates (polyDim fun j => a j + 1)) :=
  fun j => polyBlockLeftAction (fun j => a j + 1) j

/-- The product `V_{(s)}(x) = ι₀(V_{s₀}(x₀)) ⋯ ι_{N−1}(V_{s_{N−1}}(x_{N−1}))` of the blocks'
Fueter polynomials in `Cl_{0,m}`. -/
def polyFueterMonomial {k : Fin N → ℕ} (s : ∀ j, Fin (k j) → Fin (a j))
    (x : ∀ j, EuclideanPoint (a j + 1)) : EuclideanCliffordAlgebra (polyDim fun j => a j + 1) :=
  (List.ofFn fun j => polyBlockMap (fun j => a j + 1) j (blockFueterPolynomial (s j) (x j))).prod

/-- `V_{(s)}(x)` acting on `C`, in coordinates. -/
theorem polyBlockFueterProduct_sourceBlockAction {k : Fin N → ℕ}
    (s : ∀ j, Fin (k j) → Fin (a j)) (x : ∀ j, EuclideanPoint (a j + 1))
    (C : EuclideanCliffordAlgebra (polyDim fun j => a j + 1)) :
    polyBlockFueterProduct (sourceBlockAction a) s x (euclideanCliffordCoordinateEquiv _ C) =
      euclideanCliffordCoordinateEquiv _ (polyFueterMonomial s x * C) :=
  polyBlockFueterProduct_polyBlockLeftAction s x C

/-- **(i)**: `x ↦ V_{(s)}(x) C` is an inner separately spherical monogenic of degree `(k)`
[DSS92, II.3.3, Theorem 3.3.1 (i), p. 245]. -/
theorem isSepDiagPoly_polyFueterMonomial_mul {k : Fin N → ℕ} (s : ∀ j, Fin (k j) → Fin (a j))
    (C : EuclideanCliffordAlgebra (polyDim fun j => a j + 1)) :
    IsSepDiagPoly (sourceBlockAction a) k fun x =>
      euclideanCliffordCoordinateEquiv _ (polyFueterMonomial s x * C) := by
  have h := isSepDiagPoly_polyBlockFueterProduct_polyBlockLeftAction s
    (euclideanCliffordCoordinateEquiv _ C)
  simp only [polyBlockFueterProduct_sourceBlockAction] at h
  exact h

/-- A combination `(∏ⱼ kⱼ!)⁻¹ ∑_{(s)} V_{(s)}(x) c_{(s)}`, `c_{(s)}` in coordinates, written in
the `V_{(s)} e_A`. -/
theorem smul_sum_polyBlockFueterProduct_eq {k : Fin N → ℕ} (r : ℝ)
    (c : (∀ j, Fin (k j) → Fin (a j)) → EuclideanCliffordCoordinates (polyDim fun j => a j + 1))
    (x : ∀ j, EuclideanPoint (a j + 1)) :
    r • ∑ s, polyBlockFueterProduct (sourceBlockAction a) s x (c s) =
      euclideanCliffordCoordinateEquiv _ (∑ s, ∑ A, (r * c s A) •
        (polyFueterMonomial s x * euclideanCliffordMonomial _ A)) := by
  rw [Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e1 : ∑ A, (r * c s A) • (polyFueterMonomial s x * euclideanCliffordMonomial _ A) =
      polyFueterMonomial s x * ∑ A, (r * c s A) • euclideanCliffordMonomial _ A := by
    simp only [Finset.mul_sum, mul_smul_comm]
  rw [e1, ← polyBlockFueterProduct_sourceBlockAction,
    euclideanCliffordCoordinateEquiv_sum_smul_monomial, ← map_smul]
  rfl

/-- **Spanning** [DSS92, II.3.3, Theorem 3.3.1 (ii), p. 245, with `V = Cl_{0,m}`]: an inner
separately spherical monogenic `F` of degree `(k)` is
`F(x) = ∑_{(s)} ∑_A ((∏ⱼ kⱼ!)⁻¹ a_{(s),A}(F)) V_{(s)}(x) e_A`. -/
theorem IsSepDiagPoly.eq_sum_polyFueterMonomial {k : Fin N → ℕ}
    {F : (∀ j, EuclideanPoint (a j + 1)) → EuclideanCliffordAlgebra (polyDim fun j => a j + 1)}
    (h : IsSepDiagPoly (sourceBlockAction a) k fun x => euclideanCliffordCoordinateEquiv _ (F x))
    (x : ∀ j, EuclideanPoint (a j + 1)) :
    F x = ∑ s : ∀ j, Fin (k j) → Fin (a j), ∑ A, ((∏ j, ((k j).factorial : ℝ))⁻¹ *
      polyBlockTaylorCoeff s (fun x => euclideanCliffordCoordinateEquiv _ (F x)) A) •
        (polyFueterMonomial s x * euclideanCliffordMonomial _ A) := by
  refine (euclideanCliffordCoordinateEquiv _).injective ?_
  rw [h.eq_sum_polyBlockFueterProduct x, smul_sum_polyBlockFueterProduct_eq]

/-- **Uniqueness of the coefficients** [DSS92, II.3.3, Theorem 3.3.1 (ii), p. 245]: if
`F(x) = ∑_{(s)} ∑_A d_{(s),A} V_{(s)}(x) e_A` with `d` symmetric in each word, then
`d_{(s),A} = (∏ⱼ kⱼ!)⁻¹ a_{(s),A}(F)`. -/
theorem eq_polyBlockTaylorCoeff_of_eq_sum_polyFueterMonomial {k : Fin N → ℕ}
    {d : (∀ j, Fin (k j) → Fin (a j)) → Finset (Fin (polyDim fun j => a j + 1)) → ℝ}
    (hd : ∀ s j (σ : Equiv.Perm (Fin (k j))), d (Function.update s j (s j ∘ σ)) = d s)
    {F : (∀ j, EuclideanPoint (a j + 1)) → EuclideanCliffordAlgebra (polyDim fun j => a j + 1)}
    (hF : ∀ x, F x = ∑ s, ∑ A, d s A • (polyFueterMonomial s x * euclideanCliffordMonomial _ A))
    (s : ∀ j, Fin (k j) → Fin (a j)) (A : Finset (Fin (polyDim fun j => a j + 1))) :
    d s A = (∏ j, ((k j).factorial : ℝ))⁻¹ *
      polyBlockTaylorCoeff s (fun x => euclideanCliffordCoordinateEquiv _ (F x)) A := by
  have hP : (∏ j, ((k j).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => by positivity
  have h := eq_polyBlockTaylorCoeff_of_eq_sum (sourceBlockAction a)
    (c := fun s => (∏ j, ((k j).factorial : ℝ)) • d s) (fun s j σ => by rw [hd])
    (F := fun x => euclideanCliffordCoordinateEquiv _ (F x)) (fun x => by
      rw [smul_sum_polyBlockFueterProduct_eq, hF x]
      congr 1
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun A _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hP, one_mul]) s
  rw [← h, Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hP, one_mul]

/-- **Linear independence** [DSS92, II.3.3, Theorem 3.3.1 (ii), p. 245]: a family `d` symmetric
in each word with `∑_{(s)} ∑_A d_{(s),A} V_{(s)}(x) e_A = 0` for all `x` vanishes. -/
theorem eq_zero_of_sum_polyFueterMonomial_mul_monomial {k : Fin N → ℕ}
    {d : (∀ j, Fin (k j) → Fin (a j)) → Finset (Fin (polyDim fun j => a j + 1)) → ℝ}
    (hd : ∀ s j (σ : Equiv.Perm (Fin (k j))), d (Function.update s j (s j ∘ σ)) = d s)
    (h0 : ∀ x : ∀ j, EuclideanPoint (a j + 1),
      ∑ s, ∑ A, d s A • (polyFueterMonomial s x * euclideanCliffordMonomial _ A) = 0) :
    d = 0 := by
  funext s A
  rw [eq_polyBlockTaylorCoeff_of_eq_sum_polyFueterMonomial hd (F := fun _ => 0)
    (fun x => (h0 x).symm) s A]
  simp only [map_zero, polyBlockTaylorCoeff_zero, Pi.zero_apply, mul_zero]

/-- **Theorem 3.3.2 in `Cl_{0,m}`** [DSS92, II.3.3, p. 246], blocks of dimension at least `2`:
for `f` separately monogenic on an open `Ω ⊇ ∏ⱼ B̄(0, Rⱼ)` (block `j` acting by left
multiplication through `ι_j`) and continuous on the closed product, and `x` in the open product,
`f(x) = ∑_{(k)} ∑_{(s)} ∑_A ((∏ⱼ kⱼ!)⁻¹ a_{(s),A}(f)) V_{(s)}(x) e_A` in the coordinates of
`Cl_{0,m}`, `a_{(s),A}(f)` the `e_A`-coordinate of `(∏ⱼ ∂^{(s)_j}_{x_j}) f(0)`. -/
theorem hasSum_sum_polyFueterMonomial (ha : ∀ j, 2 ≤ a j + 1) {R : Fin N → ℝ}
    {x : ∀ j, EuclideanPoint (a j + 1)} (hx : ∀ i, x i ∈ euclideanBall 0 (R i))
    {f : (∀ j, EuclideanPoint (a j + 1)) → EuclideanCliffordAlgebra (polyDim fun j => a j + 1)}
    {Ω : Set (∀ j, EuclideanPoint (a j + 1))} (hΩ : IsOpen Ω)
    (hsub : Set.pi univ (fun i => euclideanClosedBall 0 (R i)) ⊆ Ω)
    (hf : IsPolySeparatelyMonogenicOn (sourceBlockAction a)
      (fun x => euclideanCliffordCoordinateEquiv _ (f x)) Ω)
    (hc : ContinuousOn (fun x => euclideanCliffordCoordinateEquiv _ (f x))
      (Set.pi univ fun i => euclideanClosedBall 0 (R i))) :
    HasSum (fun k : Fin N → ℕ => euclideanCliffordCoordinateEquiv _
      (∑ s : ∀ j, Fin (k j) → Fin (a j), ∑ A, ((∏ j, ((k j).factorial : ℝ))⁻¹ *
        polyBlockTaylorCoeff (k := k) s (fun x => euclideanCliffordCoordinateEquiv _ (f x)) A) •
          (polyFueterMonomial s x * euclideanCliffordMonomial _ A)))
      (euclideanCliffordCoordinateEquiv _ (f x)) := by
  have h := hasSum_sum_polyBlockFueterProduct_polyBlockTaylorCoeff ha (sourceBlockAction a) hx
    hΩ hsub hf hc
  simp only [smul_sum_polyBlockFueterProduct_eq] at h
  exact h

/-- **The coefficients of Theorem 3.3.2 in `Cl_{0,m}` are unique** [DSS92, II.3.3, p. 246]: if
`f(x) = ∑_{(k)} ∑_{(s)} ∑_A d^{(k)}_{(s),A} V_{(s)}(x) e_A` on the open product, in coordinates,
each `d^{(k)}` symmetric in each word, then `d^{(k)}_{(s),A} = (∏ⱼ kⱼ!)⁻¹ a_{(s),A}(f)`. -/
theorem eq_coeff_of_hasSum_sum_polyFueterMonomial (ha : ∀ j, 2 ≤ a j + 1) {R : Fin N → ℝ}
    (hR : ∀ i, 0 < R i)
    {f : (∀ j, EuclideanPoint (a j + 1)) → EuclideanCliffordAlgebra (polyDim fun j => a j + 1)}
    {Ω : Set (∀ j, EuclideanPoint (a j + 1))} (hΩ : IsOpen Ω)
    (hsub : Set.pi univ (fun i => euclideanClosedBall 0 (R i)) ⊆ Ω)
    (hf : IsPolySeparatelyMonogenicOn (sourceBlockAction a)
      (fun x => euclideanCliffordCoordinateEquiv _ (f x)) Ω)
    (hc : ContinuousOn (fun x => euclideanCliffordCoordinateEquiv _ (f x))
      (Set.pi univ fun i => euclideanClosedBall 0 (R i)))
    {d : ∀ k : Fin N → ℕ, (∀ j, Fin (k j) → Fin (a j)) →
      Finset (Fin (polyDim fun j => a j + 1)) → ℝ}
    (hd : ∀ k s j (σ : Equiv.Perm (Fin (k j))), d k (Function.update s j (s j ∘ σ)) = d k s)
    (hsum : ∀ x : ∀ j, EuclideanPoint (a j + 1), (∀ i, x i ∈ euclideanBall 0 (R i)) →
      HasSum (fun k : Fin N → ℕ => euclideanCliffordCoordinateEquiv _
        (∑ s : ∀ j, Fin (k j) → Fin (a j), ∑ A, d k s A •
          (polyFueterMonomial s x * euclideanCliffordMonomial _ A)))
        (euclideanCliffordCoordinateEquiv _ (f x)))
    (k : Fin N → ℕ) (s : ∀ j, Fin (k j) → Fin (a j))
    (A : Finset (Fin (polyDim fun j => a j + 1))) :
    d k s A = (∏ j, ((k j).factorial : ℝ))⁻¹ *
      polyBlockTaylorCoeff s (fun x => euclideanCliffordCoordinateEquiv _ (f x)) A := by
  have hP : ∀ k : Fin N → ℕ, (∏ j, ((k j).factorial : ℝ)) ≠ 0 := fun k =>
    Finset.prod_ne_zero_iff.2 fun j _ => by positivity
  have h := eq_polyBlockTaylorCoeff_of_hasSum_fun ha (sourceBlockAction a) hR hΩ hsub hf hc
    (c := fun k s => (∏ j, ((k j).factorial : ℝ)) • d k s) (fun k s j σ => by rw [hd])
    (fun x hx => by
      convert hsum x hx using 2 with k
      rw [smul_sum_polyBlockFueterProduct_eq]
      congr 1
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun A _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (hP k), one_mul]) k s
  rw [← h, Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (hP k), one_mul]

end CliffordAnalysis

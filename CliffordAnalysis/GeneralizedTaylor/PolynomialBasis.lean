/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.Existence
public import CliffordAnalysis.GeneralizedTaylor.BasisAnalytic
public import CliffordAnalysis.GeneralizedTaylor.BasisSlice

/-!
# The generalized Taylor expansion of a polynomial along a basis

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`, and a basis `(P_{k,α})` of `W_k`
(`GeneralizedTaylor/Basis.lean`, the space `M⁺(p, k; C)` of the source): there are polynomials
`Q_α`, monogenic and homogeneous of degree `k` in `x` and free of `y`, with slices `P_{k,α}`, such
that every polynomial `H` monogenic and homogeneous of degree `k` in `x` is
`H(x, y) = ∑_α Q_α(x) B_α(y)` with real polynomials `B_α(y)`, `B_α(y)` the coordinate `α` of the
slice `H(·, y)`; so every monogenic polynomial `G` of `T_k` (`Π(k) G = G`) is the sum
`G = ∑_α G_α` of the polynomials `G_α` of `T_k` with coefficient `Q_α B_α` — the closing expansion
of [DSS92, II.5.2, Theorem 5.2.4, p. 270], `f_k = ∑_α f_{k,α}`, for a polynomial of `T_k`.

* `freezeFirst`, `eval_freezeFirst` — substituting constants `x` for the variables of the first
  block, a polynomial in `y`.
* `exists_basis_repr_eq_sum_eval` — the coordinates in a basis of `W_k` are linear combinations of
  finitely many point values (`exists_finset_ker_eval_eq_bot`).
* `exists_generalizedTaylorBasisPolynomial` — polynomials `Q_α ∈ M⁺`, free of `y`, with slices
  `P_{k,α}` at every `y` (`generalizedTaylorSpace_eq_map_blockSlice_zero`, `freezeSecondPoly`).
* `exists_eq_sum_scalarMul_basis` — **`H = ∑_α Q_α B_α(y)`**, `B_α(y)` the coordinates of `H(·, y)`.
* `exists_eq_sum_generalizedTaylorPolynomial_basis` — **`G = ∑_α G_α`** with `G_α` monogenic,
  `Π(k) G_α = G_α` and part of `x`-degree `k` equal to `Q_α B_α`
  (`existsUnique_generalizedTaylorPolynomial_scalarMul`).

## Deviations from the source

Polynomials only: the source's expansion of a monogenic function `f_k = ∑_α f_{k,α}` near the
origin needs the generalized CK extension of the analytic coefficients `T_{k,α}(f)` and its
convergence, not done here. A real basis of the real span `W_k` of the slices and real polynomial
coefficients `B_α`, as in `GeneralizedTaylor/Basis.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial

open ClassicalAnalysis

namespace CliffordAnalysis

variable {a b : ℕ}

/-- Substituting the constants `x` for the variables of the first block: a polynomial in `y`. -/
def freezeFirst (x : EuclideanPoint a) :
    MvPolynomial (Fin (a + b)) ℝ →ₐ[ℝ] MvPolynomial (Fin b) ℝ :=
  aeval (Fin.append (fun i => C (x i)) X)

theorem eval_freezeFirst (x : EuclideanPoint a) (y : EuclideanPoint b)
    (q : MvPolynomial (Fin (a + b)) ℝ) :
    eval y (freezeFirst x q) = eval (Fin.append x y) q := by
  have h : (aeval y).comp (freezeFirst (b := b) x) = aeval (Fin.append x y) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;>
      simp [freezeFirst, Fin.append_left, Fin.append_right]
  exact congrArg (fun φ : MvPolynomial (Fin (a + b)) ℝ →ₐ[ℝ] ℝ => φ q) h

/-- **The coordinates in a basis of `W_k` are linear combinations of finitely many point
values**: `repr w α = ∑_{(x, s)} c_{α, x, s} w(x)_s`, over a finite set of points `x` and the
coordinates `s`. -/
theorem exists_basis_repr_eq_sum_eval {ι : Type*} {k : ℕ}
    (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k)) :
    ∃ (S : Finset (EuclideanPoint a)) (c : ι → S × Finset (Fin (a + b)) → ℝ),
      ∀ (w : generalizedTaylorSpace a b k) (α : ι),
        β.repr w α = ∑ p : S × Finset (Fin (a + b)),
          c α p * (w : EuclideanPoint a → EuclideanCliffordCoordinates (a + b)) p.1 p.2 := by
  obtain ⟨S, hS⟩ := exists_finset_ker_eval_eq_bot (generalizedTaylorSpace a b k)
  let E : generalizedTaylorSpace a b k →ₗ[ℝ] (S × Finset (Fin (a + b)) → ℝ) :=
    { toFun := fun w p => (w : EuclideanPoint a → EuclideanCliffordCoordinates (a + b)) p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hE : LinearMap.ker E = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun w hw => hS w fun x hx => ?_
    funext s
    exact congrFun hw (⟨x, hx⟩, s)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective E hE
  refine ⟨S, fun α p => (β.coord α).comp g (fun q => if p = q then 1 else 0), fun w α => ?_⟩
  have h1 : β.repr w α = ((β.coord α).comp g) (E w) := by
    rw [LinearMap.comp_apply, ← LinearMap.comp_apply g E, hg, LinearMap.id_apply,
      Module.Basis.coord_apply]
  rw [h1, LinearMap.pi_apply_eq_sum_univ ((β.coord α).comp g) (E w)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_eq_mul, mul_comm]
  rfl

/-- **Polynomials for a basis of `W_k`**: for a basis `(P_{k,α})` of `W_k` there are polynomials
`Q_α` monogenic and homogeneous of degree `k` in `x` whose slice at every `y` is `P_{k,α}`
([DSS92, II.5.2, Theorem 5.2.4, p. 270], `P_{k,α} ∈ M⁺(p, k; C)`). -/
theorem exists_generalizedTaylorBasisPolynomial {ι : Type*} {k : ℕ}
    (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k)) :
    ∃ Q : ι → CliffordPolynomial (a + b), ∀ α,
      Q α ∈ (blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k) ∧
        ∀ y, blockSlice y (Q α) = (β α : EuclideanPoint a → _) := by
  have h : ∀ α, ∃ P, P ∈ (blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k) ∧
      blockSlice 0 P = (β α : EuclideanPoint a → _) := fun α => by
    exact (SetLike.ext_iff.1 (generalizedTaylorSpace_eq_map_blockSlice_zero (a := a) (b := b) k)
      _).1 (β α).2
  choose P hP hPs using h
  exact ⟨fun α => freezeSecondPoly 0 (P α), fun α =>
    ⟨freezeSecondPoly_mem 0 (hP α), fun y => by rw [blockSlice_freezeSecondPoly, hPs]⟩⟩

/-- The slice at `y` of a polynomial monogenic and homogeneous of degree `k` in `x` lies in
`W_k`. -/
theorem blockSlice_mem_generalizedTaylorSpace {k : ℕ} {H : CliffordPolynomial (a + b)}
    (hH : H ∈ (blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k))
    (y : EuclideanPoint b) : blockSlice y H ∈ generalizedTaylorSpace a b k :=
  le_iSup (fun y : EuclideanPoint b =>
    (blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k).map (blockSlice y)) y
      ⟨H, hH, rfl⟩

/-- **The expansion of a coefficient along a basis** ([DSS92, II.5.2, Theorem 5.2.4, p. 270], for
polynomials): for a basis `(P_{k,α})` of `W_k` and polynomials `Q_α ∈ M⁺`, free of `y`, with slices
`P_{k,α}`, every `H` monogenic and homogeneous of degree `k` in `x` is `∑_α B_α(y) Q_α(x, y)` with
real polynomials `B_α` in `y`, `B_α(y)` the coordinate `α` of `H(·, y)`. -/
theorem exists_eq_sum_scalarMul_basis {ι : Type*} [Fintype ι] {k : ℕ}
    (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k)) {Q : ι → CliffordPolynomial (a + b)}
    (hQ : ∀ α y, blockSlice y (Q α) = (β α : EuclideanPoint a → _))
    {H : CliffordPolynomial (a + b)}
    (hH : H ∈ (blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k)) :
    ∃ B : ι → MvPolynomial (Fin b) ℝ,
      (∀ α y, eval y (B α) = β.repr ⟨_, blockSlice_mem_generalizedTaylorSpace hH y⟩ α) ∧
        H = ∑ α, polynomialScalarMul (rename (Fin.natAdd a) (B α)) (Q α) := by
  obtain ⟨S, c, hc⟩ := exists_basis_repr_eq_sum_eval β
  obtain ⟨B, hB⟩ : ∃ B : ι → MvPolynomial (Fin b) ℝ,
      ∀ α y, eval y (B α) = β.repr ⟨_, blockSlice_mem_generalizedTaylorSpace hH y⟩ α := by
    refine ⟨fun α => ∑ p : S × Finset (Fin (a + b)),
      c α p • freezeFirst (p.1 : EuclideanPoint a) (cliffordPolynomialCoordinate (a + b) H p.2),
      fun α y => ?_⟩
    rw [hc, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, map_mul, eval_C, eval_freezeFirst]
    congr 1
    show _ = blockSlice y H p.1 p.2
    rw [blockSlice_apply, cliffordCoordinates_apply,
      euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize]
  refine ⟨B, hB, ?_⟩
  refine cliffordPolynomialRealize_injective (a + b) (funext fun z => ?_)
  obtain ⟨x, y, rfl⟩ : ∃ x y, z = Fin.append x y :=
    ⟨fun i => z (Fin.castAdd b i), fun j => z (Fin.natAdd a j),
      (Fin.append_castAdd_natAdd (f := z)).symm⟩
  refine (euclideanCliffordCoordinateEquiv (a + b)).injective (funext fun s => ?_)
  have hsum := congrArg (fun v : generalizedTaylorSpace a b k =>
    (v : EuclideanPoint a → EuclideanCliffordCoordinates (a + b)) x s)
    (β.sum_repr ⟨_, blockSlice_mem_generalizedTaylorSpace hH y⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at hsum
  rw [blockSlice_apply, cliffordCoordinates_apply] at hsum
  rw [← hsum, map_sum, Finset.sum_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [cliffordPolynomialRealize_polynomialScalarMul, map_smul, Pi.smul_apply, smul_eq_mul,
    eval_rename]
  have hQα := congrFun (congrFun (hQ α y) x) s
  rw [blockSlice_apply, cliffordCoordinates_apply] at hQα
  rw [hQα]
  congr 1
  have hy : (Fin.append x y ∘ Fin.natAdd a) = y := funext fun j => Fin.append_right x y j
  rw [hy]
  exact (hB α y).symm

/-- **The expansion of a polynomial of `T_k` along a basis** ([DSS92, II.5.2, Theorem 5.2.4,
p. 270], `f_k = ∑_α f_{k,α}`, for polynomials), `0 < a`, `0 < b`: for a basis `(P_{k,α})` of `W_k`
and polynomials `Q_α ∈ M⁺`, free of `y`, with slices `P_{k,α}`, every monogenic `G` with
`Π(k) G = G` is `∑_α G_α`, `G_α` the monogenic polynomial with `Π(k) G_α = G_α` and part of
`x`-degree `k` equal to `Q_α(x) B_α(y)`, `B_α(y)` the coordinate `α` of the part of `x`-degree `k`
of `G` at `y`. -/
theorem exists_eq_sum_generalizedTaylorPolynomial_basis (ha : 0 < a) (hb : 0 < b) {ι : Type*}
    [Fintype ι] {k : ℕ} (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k))
    {Q : ι → CliffordPolynomial (a + b)}
    (hQm : ∀ α, Q α ∈ blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k)
    (hQ : ∀ α y, blockSlice y (Q α) = (β α : EuclideanPoint a → _))
    {G : CliffordPolynomial (a + b)} (hm : PolynomialMonogenic G)
    (hG : blockProjection (twoBlocks a b) 0 k G = G) :
    ∃ (B : ι → MvPolynomial (Fin b) ℝ) (Gα : ι → CliffordPolynomial (a + b)),
      (∀ α, PolynomialMonogenic (Gα α) ∧ blockProjection (twoBlocks a b) 0 k (Gα α) = Gα α ∧
        blockComponent (firstBlock a b) k (Gα α) =
          polynomialScalarMul (rename (Fin.natAdd a) (B α)) (Q α)) ∧
      G = ∑ α, Gα α := by
  have hH := blockComponent_blockProjection_self_mem ha hb k G
  rw [hG] at hH
  obtain ⟨B, -, hB⟩ := exists_eq_sum_scalarMul_basis β hQ hH
  choose Gα hGα _ using fun α =>
    existsUnique_generalizedTaylorPolynomial_scalarMul ha hb (hQm α) (B α)
  refine ⟨B, Gα, hGα, eq_of_blockComponent_eq ha hb hm ?_ hG ?_ ?_⟩
  · rw [PolynomialMonogenic, ← polynomialDiracLinearMap_apply, map_sum]
    exact Finset.sum_eq_zero fun α _ => by rw [polynomialDiracLinearMap_apply]; exact (hGα α).1
  · rw [map_sum]
    exact Finset.sum_congr rfl fun α _ => (hGα α).2.1
  · rw [map_sum, hB]
    exact Finset.sum_congr rfl fun α _ => ((hGα α).2.2).symm

end CliffordAnalysis

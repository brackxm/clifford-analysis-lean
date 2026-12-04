/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.BlockFueterBasis
public import CliffordAnalysis.Polyaxial.SeparatelyMonogenicTaylorCoefficients

/-!
# Inner separately spherical monogenics of `N` blocks in the products of the Fueter bases

**Theorem 3.3.1** of [DSS92, II.3.3, p. 245] for `ℝ^m = ℝ^{a₀+1} × ⋯ × ℝ^{a_{N−1}+1}`: (i) the
products `V_{(s)}(x) = ∏ⱼ V_j^{(s_j)}(x_j)` of the blocks' Fueter polynomials are inner separately
spherical monogenics of degree `(k)`; (ii) every inner separately spherical monogenic polynomial
`P_{(k)}` decomposes uniquely as `∑_{(s)} V_{(s)}(x) a_{(s)}`, with `a_{(s)}` the mixed derivatives
`(∏ⱼ ∂^{(s_j)}_{x_j}) P_{(k)}` at the origin. Values are in a finite-dimensional real normed
space `W` on which block `j` acts through `ρⱼ : Cl_{0,a_j+1} → End W`; the product is
`ρ₀(V_{s₀}(x₀)) ⋯ ρ_{N−1}(V_{s_{N−1}}(x_{N−1}))`. One and two blocks are
`Harmonic/Polyaxial/BlockFueterExpansion.lean`, `Harmonic/Polyaxial/BlockFueterBasis.lean` and
`Polyaxial/SeparatelyMonogenicTaylorCoefficients.lean`,
`Polyaxial/SeparatelyMonogenicTaylorUniqueness.lean`.

* `IsSepDiagPoly ρ k F` — in each block `j`, every slice `y ↦ F(x with x_j := y)` is homogeneous
  of degree `k_j` and monogenic.
* `polyBlockTaylorCoeff s F` — the mixed coefficient: `blockTaylorCoeff s₀` in `x₀` at `x₀ = 0`,
  then the same in the remaining blocks, by recursion on `N`; `polyBlockFueterProduct ρ s x` —
  the ordered product of the `ρⱼ(V_{s_j}(x_j))`.
* `IsSepDiagPoly.blockTaylorCoeff_cons` — the coefficient function
  `x' ↦ (∂^{s₀}_{x₀} F)(0, x')` is again separately homogeneous and monogenic (polarization in
  `x₀`, `IsDiagPoly.iteratedFDeriv_eq_sum_powerset`).
* `IsSepDiagPoly.eq_sum_polyBlockFueterProduct` — **(ii), the expansion**:
  `F(x) = (∏ⱼ k_j!)⁻¹ ∑_s ρ₀(V_{s₀}(x₀)) ⋯ ρ_{N−1}(V_{s_{N−1}}(x_{N−1})) a_s(F)`, by induction
  on `N`.
* `polyBlockTaylorCoeff_sum_polyBlockFueterProduct` — for `c` symmetric in each word,
  `a_s(∑_{s'} V_{s'} c_{s'}) = (∏ⱼ k_j!) c_s`; hence **linear independence**
  (`eq_zero_of_sum_polyBlockFueterProduct_eq_zero`) and **uniqueness**
  (`eq_polyBlockTaylorCoeff_of_eq_sum`).
* `isSepDiagPoly_polyBlockFueterProduct` — **(i)**: when the even elements `e_p e_q` of each block
  commute with the vectors of the others, `x ↦ ρ₀(V_{s₀}(x₀)) ⋯ w` is separately homogeneous and
  monogenic; the Fueter polynomials are even (`commute_blockFueterPolynomial`), so the factors of
  the other blocks pass through each block's Dirac operator (`actDirac_comp_of_commute`).

## Deviations from the source

Combinations are read as words with weights `1/k_j!` and coefficient families symmetric in each
word, as in `Harmonic/Polyaxial/BlockFueterBasis.lean`. The blocks act on `W` through separate `ρⱼ`; (i)
assumes that the even elements of each block commute with the vectors of the others, as they do for
left multiplication through the block embeddings into `Cl_{0,m}` of the source (`e_p e_q` commutes
with `e_r`, `r ∉ {p, q}`; that instance is not derived here); (ii) needs no relation between the
`ρⱼ`. The Taylor series of Theorem 3.3.2 for `N` blocks, through Cauchy's formula on a product of
`N` balls, is `Polyaxial/Block/NBlockSeparatelyMonogenicTaylorDerivatives.lean`; two blocks are
`Polyaxial/SeparatelyMonogenicTaylorDerivatives.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

open ClassicalAnalysis

namespace CliffordAnalysis

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `F` on `ℝ^{a₀+1} × ⋯ × ℝ^{a_{N−1}+1}` is, in each block `j`, homogeneous of degree `kⱼ` and
monogenic (`∂_{x_j} F = 0`, `e` acting through `ρⱼ`): an inner separately spherical monogenic
polynomial of degree `(k)` [DSS92, II.2.2; II.3.3, p. 245]. -/
def IsSepDiagPoly {N : ℕ} {a : Fin N → ℕ}
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W) (k : Fin N → ℕ)
    (F : (∀ j, EuclideanPoint (a j + 1)) → W) : Prop :=
  ∀ j x, IsDiagPoly (k j) (fun y => F (Function.update x j y)) ∧
    ∀ y, actDirac (ρ j) (fun y => F (Function.update x j y)) y = 0

/-- **The mixed coefficient** `(∂^{s_{N−1}}_{x_{N−1}} ⋯ ∂^{s_0}_{x_0} F)(0)` along words
`s_j ∈ {1,…,a_j}^{k_j}`: the derivatives in the first block at `x_0 = 0`, then in the next, and
so on (`blockTaylorCoeff` in each block). -/
def polyBlockTaylorCoeff : {N : ℕ} → {a k : Fin N → ℕ} → (∀ j, Fin (k j) → Fin (a j)) →
    ((∀ j, EuclideanPoint (a j + 1)) → W) → W
  | 0, _, _, _, F => F fun j => Fin.elim0 j
  | _ + 1, _, _, s, F => polyBlockTaylorCoeff (fun j => s j.succ)
      fun x' => blockTaylorCoeff (s 0) fun x₀ => F (Fin.cons x₀ x')

/-- The ordered product `ρ₀(V_{s₀}(x₀)) ⋯ ρ_{N−1}(V_{s_{N−1}}(x_{N−1}))` of the blocks' Fueter
polynomials, acting on `W`. -/
def polyBlockFueterProduct {N : ℕ} {a k : Fin N → ℕ}
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    (s : ∀ j, Fin (k j) → Fin (a j)) (x : ∀ j, EuclideanPoint (a j + 1)) : Module.End ℝ W :=
  (List.ofFn fun j => ρ j (blockFueterPolynomial (s j) (x j))).prod

/-- `V_{(s)}(x) = ρ₀(V_{s₀}(x₀)) V_{(s')}(x')` for `N + 1` blocks. -/
theorem polyBlockFueterProduct_succ {N : ℕ} {a k : Fin (N + 1) → ℕ}
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    (s : ∀ j, Fin (k j) → Fin (a j)) (x : ∀ j, EuclideanPoint (a j + 1)) :
    polyBlockFueterProduct ρ s x = ρ 0 (blockFueterPolynomial (s 0) (x 0)) *
      polyBlockFueterProduct (fun j => ρ j.succ) (fun j => s j.succ) (fun j => x j.succ) := by
  simp [polyBlockFueterProduct, List.ofFn_succ]

/-- The coefficient function `x' ↦ (∂^{s₀}_{x₀} F)(0, x')` is, by polarization in `x₀`, a finite
combination of slices `x' ↦ F(v, x')`; so it is again separately homogeneous and monogenic in
the remaining blocks. -/
theorem IsSepDiagPoly.blockTaylorCoeff_cons {N : ℕ} {a k : Fin (N + 1) → ℕ}
    {ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W}
    {F : (∀ j, EuclideanPoint (a j + 1)) → W} (h : IsSepDiagPoly ρ k F)
    (s₀ : Fin (k 0) → Fin (a 0)) :
    IsSepDiagPoly (fun j => ρ j.succ) (fun j => k j.succ)
      (fun x' => blockTaylorCoeff s₀ fun x₀ => F (Fin.cons x₀ x')) := by
  have hpol : ∀ x' : ∀ j : Fin N, EuclideanPoint (a j.succ + 1),
      blockTaylorCoeff s₀ (fun x₀ => F (Fin.cons x₀ x')) = ∑ S : Finset (Fin (k 0)),
        ((-1 : ℝ) ^ (k 0 - S.card)) •
          F (Fin.cons (∑ i ∈ S, standardBasisVector (s₀ i).succ) x') := fun x' => by
    have hd : IsDiagPoly (k 0) (fun y => F (Fin.cons y x')) := by
      have := (h 0 (Fin.cons 0 x')).1
      simpa only [Fin.update_cons_zero] using this
    exact hd.iteratedFDeriv_eq_sum_powerset 0 _
  intro j x'
  have hfun : (fun y => blockTaylorCoeff s₀ fun x₀ => F (Fin.cons x₀ (Function.update x' j y))) =
      fun y => ∑ S : Finset (Fin (k 0)), ((-1 : ℝ) ^ (k 0 - S.card)) •
        F (Function.update (Fin.cons (∑ i ∈ S, standardBasisVector (s₀ i).succ) x') j.succ y) :=
    funext fun y => by rw [hpol]; simp only [Fin.cons_update]
  rw [hfun]
  refine ⟨IsDiagPoly.sum _ fun S _ => (h j.succ _).1.smul _, fun y => ?_⟩
  rw [actDirac_sum_smul (ρ j.succ) _ _
    (fun S _ => ((h j.succ _).1.contDiff (n := ⊤)).differentiable (by simp))]
  simp [(h j.succ _).2]

/-- The recursion of `polyBlockTaylorCoeff`: first block `s₀`, then the others. -/
theorem polyBlockTaylorCoeff_cons {N : ℕ} {a k : Fin (N + 1) → ℕ}
    (s₀ : Fin (k 0) → Fin (a 0)) (s' : ∀ j : Fin N, Fin (k j.succ) → Fin (a j.succ))
    (F : (∀ j, EuclideanPoint (a j + 1)) → W) :
    polyBlockTaylorCoeff (Fin.cons s₀ s' : ∀ j, Fin (k j) → Fin (a j)) F =
      polyBlockTaylorCoeff s' fun x' => blockTaylorCoeff s₀ fun x₀ => F (Fin.cons x₀ x') := rfl

/-- `x` with its first block replaced by `y` is `Fin.cons y (Fin.tail x)`. -/
theorem update_zero_eq_cons {N : ℕ} {a : Fin (N + 1) → ℕ} (x : ∀ j, EuclideanPoint (a j + 1))
    (y : EuclideanPoint (a 0 + 1)) :
    Function.update x 0 y = Fin.cons y (Fin.tail x) := by
  conv_lhs => rw [← Fin.cons_self_tail x]
  exact Fin.update_cons_zero _ _ _

/-- **The coefficients of a combination of products of Fueter polynomials**, `N` blocks: for `c`
symmetric in each word, `a_s(∑_{s'} ρ₀(V_{s'₀}) ⋯ ρ_{N−1}(V_{s'_{N−1}}) c_{s'}) = (∏ⱼ k_j!) c_s`. -/
theorem polyBlockTaylorCoeff_sum_polyBlockFueterProduct : ∀ {N : ℕ} {a k : Fin N → ℕ}
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    {c : (∀ j, Fin (k j) → Fin (a j)) → W}
    (_ : ∀ s j (σ : Equiv.Perm (Fin (k j))), c (Function.update s j (s j ∘ σ)) = c s)
    (s : ∀ j, Fin (k j) → Fin (a j)),
    polyBlockTaylorCoeff s (fun x => ∑ s', polyBlockFueterProduct ρ s' x (c s')) =
      (∏ j, ((k j).factorial : ℝ)) • c s
  | 0, a, k, ρ, c, _, s => by
    rw [Fintype.prod_empty, one_smul]
    simp only [polyBlockTaylorCoeff, Fintype.sum_unique, polyBlockFueterProduct,
      List.ofFn_zero, List.prod_nil, one_apply_eq_self]
    exact congrArg c (Subsingleton.elim _ _)
  | N + 1, a, k, ρ, c, hc, s => by
    obtain ⟨s₀, s', rfl⟩ : ∃ s₀ s', s = (Fin.cons s₀ s' : ∀ j, Fin (k j) → Fin (a j)) :=
      ⟨s 0, Fin.tail s, (Fin.cons_self_tail s).symm⟩
    rw [polyBlockTaylorCoeff_cons]
    have hsplit : ∀ x', (fun x₀ => ∑ t, polyBlockFueterProduct ρ t (Fin.cons x₀ x') (c t)) =
        fun x₀ => ∑ t₀, ρ 0 (blockFueterPolynomial t₀ x₀) (∑ t',
          polyBlockFueterProduct (fun j => ρ j.succ) t' x' (c (Fin.cons t₀ t'))) :=
      fun x' => funext fun x₀ => by
      rw [← (Fin.consEquiv fun j => Fin (k j) → Fin (a j)).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t₀ _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun t' _ => ?_
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, polyBlockFueterProduct_succ, Fin.cons_zero,
        Fin.cons_succ, mul_apply_eq_comp]
    have hB : ∀ x', blockTaylorCoeff s₀
        (fun x₀ => ∑ t, polyBlockFueterProduct ρ t (Fin.cons x₀ x') (c t)) =
        ∑ t', polyBlockFueterProduct (fun j => ρ j.succ) t' x'
          (((k 0).factorial : ℝ) • c (Fin.cons s₀ t')) := fun x' => by
      rw [hsplit, blockTaylorCoeff_sum_blockFueterPolynomial (ρ 0) (fun t₀ σ => by
        simp only [← hc (Fin.cons t₀ _) 0 σ, Fin.update_cons_zero, Fin.cons_zero]) s₀]
      simp only [Finset.smul_sum, map_smul]
    simp only [hB]
    rw [polyBlockTaylorCoeff_sum_polyBlockFueterProduct (fun j => ρ j.succ)
      (c := fun t' => ((k 0).factorial : ℝ) • c (Fin.cons s₀ t')) (fun t' j σ => by
        rw [← hc (Fin.cons s₀ t') j.succ σ, ← Fin.cons_update, Fin.cons_succ]) s',
      Fin.prod_univ_succ, smul_smul, mul_comm]

/-- The coefficients of the zero function vanish. -/
theorem polyBlockTaylorCoeff_zero : ∀ {N : ℕ} {a k : Fin N → ℕ} (s : ∀ j, Fin (k j) → Fin (a j)),
    polyBlockTaylorCoeff s (fun _ : (∀ j, EuclideanPoint (a j + 1)) => (0 : W)) = 0
  | 0, _, _, _ => rfl
  | N + 1, a, k, s => by
    rw [polyBlockTaylorCoeff]
    simp only [blockTaylorCoeff, iteratedFDeriv_fun_zero]
    exact polyBlockTaylorCoeff_zero _

/-- **Linear independence of the products of Fueter polynomials** [DSS92, II.3.3,
Theorem 3.3.1 (ii), "unique decomposition", p. 245], `N` blocks: a family `c` symmetric in each
word with `∑_s ρ₀(V_{s₀}(x₀)) ⋯ ρ_{N−1}(V_{s_{N−1}}(x_{N−1})) c_s = 0` for all `x` vanishes. -/
theorem eq_zero_of_sum_polyBlockFueterProduct_eq_zero {N : ℕ} {a k : Fin N → ℕ}
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    {c : (∀ j, Fin (k j) → Fin (a j)) → W}
    (hc : ∀ s j (σ : Equiv.Perm (Fin (k j))), c (Function.update s j (s j ∘ σ)) = c s)
    (h0 : ∀ x, ∑ s, polyBlockFueterProduct ρ s x (c s) = 0) : c = 0 := by
  funext s
  have h := polyBlockTaylorCoeff_sum_polyBlockFueterProduct ρ hc s
  rw [show (fun x => ∑ s', polyBlockFueterProduct ρ s' x (c s')) = fun _ => 0 from funext h0,
    polyBlockTaylorCoeff_zero] at h
  have h' := h.symm
  rw [smul_eq_zero] at h'
  exact h'.resolve_left (Finset.prod_ne_zero_iff.2 fun j _ => by positivity)

/-- **The decomposition is unique**: if `F(x) = (∏ⱼ k_j!)⁻¹ ∑_s ρ₀(V_{s₀}(x₀)) ⋯ c_s` with `c`
symmetric in each word, then `c_s` is the mixed derivative `a_s(F)`. -/
theorem eq_polyBlockTaylorCoeff_of_eq_sum {N : ℕ} {a k : Fin N → ℕ}
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    {c : (∀ j, Fin (k j) → Fin (a j)) → W}
    (hc : ∀ s j (σ : Equiv.Perm (Fin (k j))), c (Function.update s j (s j ∘ σ)) = c s)
    {F : (∀ j, EuclideanPoint (a j + 1)) → W}
    (hF : ∀ x, F x = (∏ j, ((k j).factorial : ℝ))⁻¹ • ∑ s, polyBlockFueterProduct ρ s x (c s))
    (s : ∀ j, Fin (k j) → Fin (a j)) : c s = polyBlockTaylorCoeff s F := by
  have hF' : F = fun x => ∑ s, polyBlockFueterProduct ρ s x
      ((∏ j, ((k j).factorial : ℝ))⁻¹ • c s) :=
    funext fun x => by rw [hF, Finset.smul_sum]; simp only [map_smul]
  rw [hF', polyBlockTaylorCoeff_sum_polyBlockFueterProduct ρ (fun s j σ => by rw [hc]), smul_smul,
    mul_inv_cancel₀ (Finset.prod_ne_zero_iff.2 fun j _ => by positivity), one_smul]

variable [FiniteDimensional ℝ W]

/-- **The inner separately spherical monogenics in the products of the Fueter bases**
[DSS92, II.3.3, Theorem 3.3.1 (ii), p. 245], `N` blocks: if `F` is, in each block `j`,
homogeneous of degree `k_j` and monogenic, then
`F(x) = (∏ⱼ k_j!)⁻¹ ∑_{s} ρ₀(V_{s₀}(x₀)) ⋯ ρ_{N−1}(V_{s_{N−1}}(x_{N−1})) a_s(F)`, the sum over
words `s_j ∈ {1,…,a_j}^{k_j}` and `a_s(F)` the mixed derivatives at the origin
(`polyBlockTaylorCoeff`). By induction on `N`: the one-block expansion in `x₀`, then the
expansion of each coefficient function (`IsSepDiagPoly.blockTaylorCoeff_cons`). -/
theorem IsSepDiagPoly.eq_sum_polyBlockFueterProduct : ∀ {N : ℕ} {a k : Fin N → ℕ}
    {ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W}
    {F : (∀ j, EuclideanPoint (a j + 1)) → W}, IsSepDiagPoly ρ k F →
    ∀ x, F x = (∏ j, ((k j).factorial : ℝ))⁻¹ •
      ∑ s : ∀ j, Fin (k j) → Fin (a j), polyBlockFueterProduct ρ s x (polyBlockTaylorCoeff s F)
  | 0, a, k, ρ, F, _, x => by
    rw [Fintype.prod_empty, inv_one, one_smul, Fintype.sum_unique]
    simp only [polyBlockFueterProduct, List.ofFn_zero, List.prod_nil, one_apply_eq_self,
      polyBlockTaylorCoeff]
    exact congrArg F (Subsingleton.elim _ _)
  | N + 1, a, k, ρ, F, h, x => by
    have h0 : IsDiagPoly (k 0) (fun y => F (Fin.cons y (Fin.tail x))) ∧
        ∀ y, actDirac (ρ 0) (fun y => F (Fin.cons y (Fin.tail x))) y = 0 := by
      have := h 0 x
      simpa only [update_zero_eq_cons] using this
    have e1 := h0.1.eq_sum_blockFueterPolynomial (ρ 0) h0.2 (x 0)
    have e2 := fun s₀ => IsSepDiagPoly.eq_sum_polyBlockFueterProduct
      (h.blockTaylorCoeff_cons s₀) (Fin.tail x)
    rw [show F x = F (Fin.cons (x 0) (Fin.tail x)) by rw [Fin.cons_self_tail], e1]
    simp_rw [e2]
    rw [← (Fin.consEquiv fun j => Fin (k j) → Fin (a j)).sum_comp, Fintype.sum_prod_type,
      Fin.prod_univ_succ, mul_inv, ← smul_smul, Finset.smul_sum]
    simp only [map_smul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s₀ _ => Finset.sum_congr rfl fun s' _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, polyBlockFueterProduct_succ, Fin.cons_zero,
      Fin.cons_succ, mul_apply_eq_comp, polyBlockTaylorCoeff_cons]
    rfl

omit [FiniteDimensional ℝ W] in
/-- The Fueter polynomials of a block are even: `ρ(V_l(x))` commutes with every `T` commuting with
the `ρ(e₀ e_p)`. -/
theorem commute_blockFueterPolynomial {b k : ℕ}
    (ρ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) {T : Module.End ℝ W}
    (hT : ∀ p : Fin b, Commute (ρ (CliffordAlgebra.ι (euclideanQuadraticForm (b + 1))
      (standardBasisVector 0) * CliffordAlgebra.ι (euclideanQuadraticForm (b + 1))
        (standardBasisVector p.succ))) T)
    (l : Fin k → Fin b) (x : EuclideanPoint (b + 1)) :
    Commute (ρ (blockFueterPolynomial l x)) T := by
  rw [blockFueterPolynomial, map_smul, map_sum]
  refine Commute.smul_left ?_ _
  refine Commute.sum_left _ _ _ fun σ _ => ?_
  rw [blockFueterWord, map_list_prod]
  refine Commute.list_prod_left _ _ fun A hA => ?_
  obtain ⟨_, hy, rfl⟩ := List.mem_map.1 hA
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
  rw [blockFueterVariable, map_add, map_smul, AlgHom.commutes]
  exact (Algebra.commute_algebraMap_left _ _).add_left ((hT _).smul_left _)

/-- A homogeneous polynomial composed with a linear map of `W` is homogeneous. -/
theorem IsDiagPoly.comp_linearMap {m k : ℕ} {g : EuclideanPoint m → W} (h : IsDiagPoly k g)
    (A : W →ₗ[ℝ] W) : IsDiagPoly k fun y => A (g y) := by
  obtain ⟨N, hN⟩ := h
  exact ⟨(LinearMap.toContinuousLinearMap A).compContinuousMultilinearMap N, fun y => by
    simp [hN]⟩

/-- The block Dirac operator commutes with an endomorphism commuting with the `ρ(eᵢ)`. -/
theorem actDirac_comp_of_commute {m : ℕ} (ρ : EuclideanCliffordAlgebra m →ₐ[ℝ] Module.End ℝ W)
    {A : Module.End ℝ W}
    (hA : ∀ r : Fin m, Commute A (ρ (CliffordAlgebra.ι (euclideanQuadraticForm m)
      (standardBasisVector r))))
    {g : EuclideanPoint m → W} {y : EuclideanPoint m} (hg : DifferentiableAt ℝ g y) :
    actDirac ρ (fun z => A (g z)) y = A (actDirac ρ g y) := by
  simp only [actDirac, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show (fun z => A (g z)) = fun z => LinearMap.toContinuousLinearMap A (g z) from rfl,
    coordPartial_clm_comp _ hg, LinearMap.coe_toContinuousLinearMap']
  exact (congrFun (congrArg DFunLike.coe (hA r).eq) _).symm

/-- **The products of Fueter polynomials are inner separately spherical monogenics**
[DSS92, II.3.3, Theorem 3.3.1 (i), p. 245], `N` blocks: when the even elements `e_p e_q` of each
block commute with the vectors of the others (as for the block embeddings into `Cl_{0,m}`),
`x ↦ ρ₀(V_{s₀}(x₀)) ⋯ ρ_{N−1}(V_{s_{N−1}}(x_{N−1})) w` is, in each block `j`, homogeneous of degree
`k_j` and monogenic. -/
theorem isSepDiagPoly_polyBlockFueterProduct : ∀ {N : ℕ} {a k : Fin N → ℕ}
    {ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W},
    (∀ i j, i ≠ j → ∀ (p q : Fin (a i + 1)) (r : Fin (a j + 1)),
      Commute (ρ i (CliffordAlgebra.ι (euclideanQuadraticForm (a i + 1)) (standardBasisVector p) *
        CliffordAlgebra.ι (euclideanQuadraticForm (a i + 1)) (standardBasisVector q)))
        (ρ j (CliffordAlgebra.ι (euclideanQuadraticForm (a j + 1)) (standardBasisVector r)))) →
    ∀ (s : ∀ j, Fin (k j) → Fin (a j)) (w : W),
      IsSepDiagPoly ρ k fun x => polyBlockFueterProduct ρ s x w
  | 0, _, _, _, _, _, _ => fun j => Fin.elim0 j
  | N + 1, a, k, ρ, hcomm, s, w => by
    intro j x
    induction j using Fin.cases with
    | zero =>
      have hf : (fun y => polyBlockFueterProduct ρ s (Function.update x 0 y) w) =
          fun y => ρ 0 (blockFueterPolynomial (s 0) y)
            (polyBlockFueterProduct (fun j => ρ j.succ) (fun j => s j.succ)
              (fun i => x i.succ) w) := funext fun y => by
        rw [polyBlockFueterProduct_succ, mul_apply_eq_comp, Function.update_self]
        congr 3
      rw [hf]
      exact ⟨isDiagPoly_blockFueterPolynomial (ρ 0) (s 0) _,
        actDirac_blockFueterPolynomial (ρ 0) (s 0) _⟩
    | succ j =>
      have hf : (fun y => polyBlockFueterProduct ρ s (Function.update x j.succ y) w) =
          fun y => ρ 0 (blockFueterPolynomial (s 0) (x 0))
            ((fun x' => polyBlockFueterProduct (fun j => ρ j.succ) (fun j => s j.succ) x' w)
              (Function.update (fun i => x i.succ) j y)) := funext fun y => by
        rw [polyBlockFueterProduct_succ, mul_apply_eq_comp,
          Function.update_of_ne (Fin.succ_ne_zero j).symm]
        congr 3
        funext i
        by_cases h : i = j
        · subst h; simp
        · rw [Function.update_of_ne h, Function.update_of_ne ((Fin.succ_injective _).ne h)]
      rw [hf]
      have ih := isSepDiagPoly_polyBlockFueterProduct (ρ := fun j => ρ j.succ)
        (fun i j hij p q r => hcomm i.succ j.succ ((Fin.succ_injective _).ne hij) p q r)
        (fun j => s j.succ) w j (fun i => x i.succ)
      have hA : ∀ r, Commute (ρ 0 (blockFueterPolynomial (s 0) (x 0)))
          (ρ j.succ (CliffordAlgebra.ι (euclideanQuadraticForm (a j.succ + 1))
            (standardBasisVector r))) := fun r =>
        commute_blockFueterPolynomial (ρ 0)
          (fun p => hcomm 0 j.succ (Fin.succ_ne_zero j).symm 0 p.succ r) (s 0) (x 0)
      refine ⟨ih.1.comp_linearMap _, fun y => ?_⟩
      rw [actDirac_comp_of_commute (ρ j.succ) hA
        ((ih.1.contDiff (n := ⊤)).differentiable (by simp) y), ih.2 y, map_zero]

end CliffordAnalysis

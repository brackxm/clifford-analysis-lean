/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.GroupTheory.Perm.DomMulAct
public import CliffordAnalysis.Polyaxial.Block.NBlockFueterMultisetBasis

/-!
# The coefficients of the `N`-block Fueter basis over the multisets

[DSS92, II.3.3, Theorem 3.3.1 (ii), p. 245]: in the decomposition
`P_{(k)}(x) = ∑_{(α)} V_{(α)}(x) a_{(α)}` over the tuples of combinations, the coefficient is the
mixed derivative at the origin divided by `α! = ∏ⱼ α_j!`. `Polyaxial/Block/NBlockFueterMultisetBasis.lean`
leaves the coefficient `c_{(α)}(F)` as `(∏ⱼ k_j!)⁻¹` times the sum of the mixed derivatives over
the tuples of words of `(α)`; this file shows that these derivatives coincide and reduces
`c_{(α)}(F)` to one of them.

* `symFactorial α = α! = ∏ᵢ (multiplicity of i in α)!`; `symWordCount_mul_symFactorial` — **the
  number of words of `α` is the multinomial coefficient**, `n(α) · α! = k!`, counting the
  permutations `σ` with `l_α ∘ σ` a given word (the stabilizer of `l_α` has `α!` elements,
  `DomMulAct.stabilizer_card`); `symWordCount_div_factorial` — `n(α)/k! = 1/α!`.
* `eq_sum_blockFueterSym_symFactorial` — one block: `P(x) = ∑_α (1/α!) ρ(V_α(x)) ∂^α P(0)`.
* `polySymWordCount_eq_prod` — the number of tuples of words of `(α)` is `∏ⱼ n(α_j)`.
* `polyBlockTaylorCoeff_eq_smul_polyFueterSymCoeff`,
  `polyBlockTaylorCoeff_eq_of_polySymOfWord_eq` — for `F` an inner separately spherical
  monogenic, the mixed derivative `a_{(s)}(F)` depends only on the tuple of multisets of `(s)`; by
  the uniqueness of `Polyaxial/Block/NBlockFueterExpansion.lean` (`eq_polyBlockTaylorCoeff_of_eq_sum`)
  applied to a family constant on the fibres.
* `polyFueterSymCoeff_eq` — `c_{(α)}(F) = (1/α!) ∂^{(α)} F(0)`, `α! = ∏ⱼ α_j!`.
* `eq_sum_polyFueterSymProduct_polyBlockTaylorCoeff` — **Theorem 3.3.1 (ii) with the source's
  coefficients**: `F(x) = ∑_{(α)} V_{(α)}(x) (1/α!) ∂^{(α)} F(0)`;
  `eq_polyBlockTaylorCoeff_of_eq_sum_polyFueterSymProduct` — these coefficients are unique.
* `IsSepDiagPoly.eq_sum_polyFueterMonomial_symWord` — the same in `Cl_{0,m}`, in the basis
  `V_{(α)} e_A`.

## Deviations from the source

The proofs are not the source's (Theorem 1.5.3). `∂^{(α)} F(0)` is the mixed
derivative along the chosen tuple of words `symWord`; by
`polyBlockTaylorCoeff_eq_of_polySymOfWord_eq` any tuple of words of `(α)` gives the same value.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

open ClassicalAnalysis

namespace CliffordAnalysis

section Multinomial

variable {a k : ℕ}

/-- `α! = ∏ᵢ (multiplicity of i in α)!` for a multiset `α` of `{1, …, a}`. -/
def symFactorial (α : Sym (Fin a) k) : ℕ :=
  ∏ i, (Multiset.count i (α : Multiset (Fin a))).factorial

/-- The multiplicity of a letter in the multiset of a word is the number of its occurrences. -/
theorem count_symOfWord (l : Fin k → Fin a) (i : Fin a) :
    Multiset.count i (symOfWord l : Multiset (Fin a)) = Fintype.card {j // l j = i} := by
  classical
  rw [Fintype.card_subtype, show (symOfWord l : Multiset (Fin a)) =
    Multiset.map l Finset.univ.val from (Fin.univ_val_map l).symm, Multiset.count_map,
    Finset.card, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun j _ => eq_comm

/-- **The number of words of a multiset is the multinomial coefficient**:
`(k!/α!) · α! = k!`, by counting the permutations `σ` with `l_α ∘ σ` a given word of `α`. -/
theorem symWordCount_mul_symFactorial (α : Sym (Fin a) k) :
    symWordCount α * symFactorial α = k.factorial := by
  classical
  obtain ⟨l, hl⟩ : ∃ l, l = symWord α := ⟨_, rfl⟩
  have hα : symOfWord l = α := by rw [hl, symOfWord_symWord]
  have hstab : Fintype.card {g : Equiv.Perm (Fin k) // l ∘ g = l} = symFactorial α := by
    rw [DomMulAct.stabilizer_card, symFactorial]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hα, count_symOfWord]
  have hfib : ∀ l' ∈ Finset.univ.filter (fun l' : Fin k → Fin a => symOfWord l' = α),
      (Finset.univ.filter fun σ : Equiv.Perm (Fin k) => l ∘ σ = l').card = symFactorial α := by
    intro l' hl'
    obtain ⟨τ, hτ⟩ := exists_perm_of_symOfWord_eq (hα.trans (Finset.mem_filter.1 hl').2.symm)
    rw [← hstab, Fintype.card_subtype]
    refine Finset.card_bij (fun σ _ => σ * τ.symm) (fun σ hσ => ?_) (fun σ _ σ' _ h => ?_)
      (fun g hg => ⟨g * τ, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      funext j
      have := congrFun (hσ.trans hτ) (τ.symm j)
      simpa using this
    · simpa using h
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [hτ]
      funext j
      exact congrFun hg (τ j)
    · exact Equiv.ext fun j => by simp [Equiv.Perm.mul_apply]
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
      l ∘ σ ∈ Finset.univ.filter (fun l' : Fin k → Fin a => symOfWord l' = α) := fun σ _ => by
    simp [symOfWord_comp_perm, hα]
  have := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at this
  rw [this]
  rfl

/-- `(k!/α!)/k! = 1/α!`. -/
theorem symWordCount_div_factorial (α : Sym (Fin a) k) :
    (symWordCount α : ℝ) / k.factorial = ((symFactorial α : ℝ))⁻¹ := by
  have h := symWordCount_mul_symFactorial α
  have hf : (symFactorial α : ℝ) ≠ 0 := by
    have : 0 < symFactorial α := Finset.prod_pos fun i _ => Nat.factorial_pos _
    exact_mod_cast this.ne'
  rw [div_eq_iff (by positivity), ← h, Nat.cast_mul]
  field_simp

/-- **One block, with the source's coefficients** [DSS92, II.3.3, Theorem 3.3.1 (ii), p. 245]:
a homogeneous monogenic polynomial `P` of degree `k` on `ℝ^{a+1}` is
`P(x) = ∑_α (1/α!) ρ(V_α(x)) ∂^α P(0)`. -/
theorem eq_sum_blockFueterSym_symFactorial {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    {P : EuclideanPoint (a + 1) → W} (hP : P ∈ blockHomogeneousMonogenic ρ k)
    (x : EuclideanPoint (a + 1)) :
    P x = ∑ α : Sym (Fin a) k, ((symFactorial α : ℝ))⁻¹ •
      ρ (blockFueterSym α x) (blockTaylorCoeff (symWord α) P) := by
  rw [eq_sum_blockFueterSym ρ hP x]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← symWordCount_div_factorial, inv_mul_eq_div]

end Multinomial

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {N : ℕ} {a k : Fin N → ℕ}

/-- The number of tuples of words over `(α)` is `∏ⱼ k_j!/α_j!`. -/
theorem polySymWordCount_eq_prod (α : ∀ j, Sym (Fin (a j)) (k j)) :
    polySymWordCount α = ∏ j, symWordCount (α j) := by
  classical
  rw [polySymWordCount, show (∏ j, symWordCount (α j)) = ∏ j,
      (Finset.univ.filter fun l : Fin (k j) → Fin (a j) => symOfWord l = α j).card from rfl,
    ← Fintype.card_piFinset]
  congr 1
  ext s
  simp [Fintype.mem_piFinset, polySymOfWord, funext_iff]

/-- The coefficient `c_{(α)}(F)` of `eq_sum_polyFueterSymProduct`. -/
def polyFueterSymCoeff (F : (∀ j, EuclideanPoint (a j + 1)) → W)
    (α : ∀ j, Sym (Fin (a j)) (k j)) : W :=
  (∏ j, ((k j).factorial : ℝ))⁻¹ •
    ∑ s ∈ Finset.univ.filter (fun s => polySymOfWord s = α), polyBlockTaylorCoeff s F

variable [FiniteDimensional ℝ W]

/-- The mixed derivatives at the origin depend only on the tuple of multisets:
`a_{(s)}(F) = (∏ⱼ k_j!) (k!/α!)⁻¹ c_{(α)}(F)` for `(α)` the multisets of `(s)`. -/
theorem polyBlockTaylorCoeff_eq_smul_polyFueterSymCoeff
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    {F : (∀ j, EuclideanPoint (a j + 1)) → W} (hF : IsSepDiagPoly ρ k F)
    (s : ∀ j, Fin (k j) → Fin (a j)) :
    polyBlockTaylorCoeff s F = ((∏ j, ((k j).factorial : ℝ)) *
      ((polySymWordCount (polySymOfWord s) : ℝ))⁻¹) • polyFueterSymCoeff F (polySymOfWord s) := by
  classical
  have hP : (∏ j, ((k j).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => by positivity
  refine (eq_polyBlockTaylorCoeff_of_eq_sum ρ
    (c := fun s => ((∏ j, ((k j).factorial : ℝ)) *
      ((polySymWordCount (polySymOfWord s) : ℝ))⁻¹) • polyFueterSymCoeff F (polySymOfWord s))
    (fun s j σ => by simp only [polySymOfWord_update_comp_perm]) (fun x => ?_) s).symm
  rw [show F x = ∑ α, polyFueterSymProduct ρ α x (polyFueterSymCoeff F α) from
    eq_sum_polyFueterSymProduct ρ hF x]
  conv_rhs => rw [← Finset.sum_fiberwise Finset.univ polySymOfWord]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_congr rfl fun s hs => by
      rw [polyBlockFueterProduct_eq_polyFueterSymProduct, (Finset.mem_filter.1 hs).2],
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, smul_smul, smul_smul,
    show ((Finset.univ.filter fun s => polySymOfWord s = α).card : ℝ) =
      polySymWordCount α from rfl]
  have hc : (polySymWordCount α : ℝ) ≠ 0 := by exact_mod_cast (polySymWordCount_pos α).ne'
  rw [show (∏ j, ((k j).factorial : ℝ))⁻¹ * (polySymWordCount α : ℝ) *
      ((∏ j, ((k j).factorial : ℝ)) * (polySymWordCount α : ℝ)⁻¹) = 1 by field_simp, one_smul]


/-- **The mixed derivatives depend only on the multisets**: two tuples of words with the same
tuple of multisets give the same `a_{(s)}(F)`, for `F` an inner separately spherical monogenic. -/
theorem polyBlockTaylorCoeff_eq_of_polySymOfWord_eq
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    {F : (∀ j, EuclideanPoint (a j + 1)) → W} (hF : IsSepDiagPoly ρ k F)
    {s s' : ∀ j, Fin (k j) → Fin (a j)} (h : polySymOfWord s = polySymOfWord s') :
    polyBlockTaylorCoeff s F = polyBlockTaylorCoeff s' F := by
  rw [polyBlockTaylorCoeff_eq_smul_polyFueterSymCoeff ρ hF s,
    polyBlockTaylorCoeff_eq_smul_polyFueterSymCoeff ρ hF s', h]

/-- **The coefficient over a tuple of multisets** [DSS92, II.3.3, Theorem 3.3.1 (ii), p. 245]:
`c_{(α)}(F) = (1/α!) ∂^{(α)} F(0)`, `α! = ∏ⱼ α_j!` (`symFactorial`), and
`∂^{(α)} F(0)` the mixed derivative along any tuple of words of `(α)`. -/
theorem polyFueterSymCoeff_eq
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    {F : (∀ j, EuclideanPoint (a j + 1)) → W} (hF : IsSepDiagPoly ρ k F)
    (α : ∀ j, Sym (Fin (a j)) (k j)) :
    polyFueterSymCoeff F α = (∏ j, (symFactorial (α j) : ℝ))⁻¹ •
      polyBlockTaylorCoeff (fun j => symWord (α j)) F := by
  rw [show (∏ j, (symFactorial (α j) : ℝ))⁻¹ =
      ∏ j, (symWordCount (α j) : ℝ) / (k j).factorial by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun j _ => (symWordCount_div_factorial (α j)).symm]
  have hα : polySymOfWord (fun j => symWord (α j)) = α := funext fun j => symOfWord_symWord _
  have hP : (∏ j, ((k j).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => by positivity
  have hc : (polySymWordCount α : ℝ) ≠ 0 := by exact_mod_cast (polySymWordCount_pos α).ne'
  rw [polyBlockTaylorCoeff_eq_smul_polyFueterSymCoeff ρ hF, hα, smul_smul, Finset.prod_div_distrib,
    ← Nat.cast_prod, ← polySymWordCount_eq_prod]
  rw [show (polySymWordCount α : ℝ) / (∏ j, ((k j).factorial : ℝ)) *
      ((∏ j, ((k j).factorial : ℝ)) * (polySymWordCount α : ℝ)⁻¹) = 1 by field_simp, one_smul]

/-- **Theorem 3.3.1 (ii) over the tuples of multisets, with the source's coefficients**
[DSS92, II.3.3, p. 245]: an inner separately spherical monogenic of degree `(k)` is
`F(x) = ∑_{(α)} V_{(α)}(x) (1/α!) ∂^{(α)} F(0)`, `α! = ∏ⱼ α_j!`. -/
theorem eq_sum_polyFueterSymProduct_polyBlockTaylorCoeff
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    {F : (∀ j, EuclideanPoint (a j + 1)) → W} (hF : IsSepDiagPoly ρ k F)
    (x : ∀ j, EuclideanPoint (a j + 1)) :
    F x = ∑ α : ∀ j, Sym (Fin (a j)) (k j), polyFueterSymProduct ρ α x
      ((∏ j, (symFactorial (α j) : ℝ))⁻¹ •
        polyBlockTaylorCoeff (fun j => symWord (α j)) F) := by
  rw [show F x = ∑ α, polyFueterSymProduct ρ α x (polyFueterSymCoeff F α) from
    eq_sum_polyFueterSymProduct ρ hF x]
  simp only [polyFueterSymCoeff_eq ρ hF]

/-- **The coefficients are unique** [DSS92, II.3.3, Theorem 3.3.1 (ii), p. 245]: if
`F(x) = ∑_{(α)} V_{(α)}(x) d_{(α)}` for all `x`, then `d_{(α)} = (1/α!) ∂^{(α)} F(0)`. -/
theorem eq_polyBlockTaylorCoeff_of_eq_sum_polyFueterSymProduct
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W)
    {F : (∀ j, EuclideanPoint (a j + 1)) → W} (hF : IsSepDiagPoly ρ k F)
    {d : (∀ j, Sym (Fin (a j)) (k j)) → W}
    (hd : ∀ x, F x = ∑ α, polyFueterSymProduct ρ α x (d α)) (α : ∀ j, Sym (Fin (a j)) (k j)) :
    d α = (∏ j, (symFactorial (α j) : ℝ))⁻¹ •
      polyBlockTaylorCoeff (fun j => symWord (α j)) F := by
  have h := eq_zero_of_sum_polyFueterSymProduct_eq_zero ρ
    (c := fun α => d α - (∏ j, (symFactorial (α j) : ℝ))⁻¹ •
      polyBlockTaylorCoeff (fun j => symWord (α j)) F) (fun x => by
      simp only [map_sub, Finset.sum_sub_distrib, ← hd x,
        ← eq_sum_polyFueterSymProduct_polyBlockTaylorCoeff ρ hF x, sub_self])
  exact sub_eq_zero.1 (congrFun h α)


omit [FiniteDimensional ℝ W] in
/-- **The expansion in `Cl_{0,m}` over the tuples of multisets** [DSS92, II.3.3, Theorem 3.3.1
(ii), p. 245, and the remark after it, p. 246]: for `F` an inner separately spherical monogenic
of degree `(k)`, block `j` acting by left multiplication through `ι_j`,
`F(x) = ∑_{(α)} ∑_A ((1/α!) a_{(α),A}(F)) V_{(α)}(x) e_A`, `a_{(α),A}(F)` the
`e_A`-coordinate of the mixed derivative `∂^{(α)} F(0)`. -/
theorem IsSepDiagPoly.eq_sum_polyFueterMonomial_symWord {a k : Fin N → ℕ}
    {F : (∀ j, EuclideanPoint (a j + 1)) → EuclideanCliffordAlgebra (polyDim fun j => a j + 1)}
    (h : IsSepDiagPoly (sourceBlockAction a) k fun x => euclideanCliffordCoordinateEquiv _ (F x))
    (x : ∀ j, EuclideanPoint (a j + 1)) :
    F x = ∑ α : ∀ j, Sym (Fin (a j)) (k j), ∑ A,
      ((∏ j, (symFactorial (α j) : ℝ))⁻¹ *
        polyBlockTaylorCoeff (fun j => symWord (α j))
          (fun x => euclideanCliffordCoordinateEquiv _ (F x)) A) •
        (polyFueterMonomial (fun j => symWord (α j)) x * euclideanCliffordMonomial _ A) := by
  refine (euclideanCliffordCoordinateEquiv _).injective ?_
  rw [eq_sum_polyFueterSymProduct_polyBlockTaylorCoeff (sourceBlockAction a) h x, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  obtain ⟨C, hC⟩ := (euclideanCliffordCoordinateEquiv (polyDim fun j => a j + 1)).surjective
    ((∏ j, (symFactorial (α j) : ℝ))⁻¹ •
      polyBlockTaylorCoeff (fun j => symWord (α j))
        (fun x => euclideanCliffordCoordinateEquiv _ (F x)))
  rw [← hC, polyFueterSymProduct_eq, polyBlockFueterProduct_sourceBlockAction]
  congr 1
  rw [eq_sum_coord_smul_monomial C, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [mul_smul_comm, hC, Pi.smul_apply, smul_eq_mul]

end CliffordAnalysis

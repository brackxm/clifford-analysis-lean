/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.BlockFueterExpansion

/-!
# The Fueter polynomials of a block form a basis

[DSS92, II.3.3, Theorem 3.3.1, p. 245]: (i) the Fueter polynomials `V^{(l)}` of a block are inner
spherical monogenics of degree `k`; (ii) every inner spherical monogenic `P_{(k)}` decomposes
uniquely as `∑_{(l)} V^{(l)}(x) a_{(l)}`. `Harmonic/Polyaxial/BlockFueterExpansion.lean` proves the existence
of the decomposition, with `a_l` the derivatives at the origin; this file proves (i) and the
uniqueness, for one block `ℝ^{a+1}` with values in a real normed space `W` on which `Cl_{0,a+1}`
acts through `ρ`. Two blocks are `Polyaxial/SeparatelyMonogenicTaylorUniqueness.lean`.

* `MultilinearMap.continuous_of_euclideanPoint`, `MultilinearMap.toContinuousEuclidean` — a
  multilinear map on `(ℝⁿ)ᵏ` is continuous.
* `blockFueterVariableLinear p` — `z_p` as a linear map; `z_p(e_{q}) = δ_{pq}` on the spatial
  basis vectors, `z_p(e_0) = e_0 e_p`; `blockFueterWord_smul`, `blockFueterPolynomial_smul` —
  homogeneity of degree `k`.
* `blockFueterWordCMM` — `(x¹, …, xᵏ) ↦ ρ(z_{l₁}(x¹) ⋯ z_{l_k}(xᵏ)) w`;
  `blockFueterWordCMM_apply_succ` — its value on spatial basis vectors is `δ_{lm} w`.
* `blockTaylorCoeff_sum_blockFueterPolynomial` — for `c` symmetric in the word,
  `∂_{x_{m₁}} ⋯ ∂_{x_{m_k}} [∑_l V_l(x) c_l](0) = k! c_m`; hence **linear independence**
  (`eq_zero_of_sum_blockFueterPolynomial_eq_zero`, `eq_of_sum_blockFueterPolynomial_eq`) and the
  **uniqueness of the decomposition** (`eq_blockTaylorCoeff_of_eq_sum_blockFueterPolynomial`):
  `P = (1/k!) ∑_l V_l c_l` forces `c_m = ∂_{x_{m₁}} ⋯ ∂_{x_{m_k}} P(0)`.
* `actDirac_sum_smul_rho_pow` — for linear `Z_j : ℝ^{a+1} → Cl_{0,a+1}` with commuting values and
  `∑ᵢ eᵢ Z_j(eᵢ) = 0`, `∂_x ∑_j c_j ρ(Z_j(x)ᵏ) w = 0`, from
  `∂ᵢ ρ(Z(x)ᵏ) w = k ρ(Z(eᵢ) Z(x)^{k−1}) w`
  (`hasDerivAt_rho_pow_update`, the binomial theorem for commuting elements).
* `blockFueterPolynomial_eq_sum_powerset` —
  `V_l(x) = (1/k!) ∑_S (−1)^{k−|S|} (∑_{i∈S} z_{lᵢ}(x))ᵏ`.
* `actDirac_blockFueterPolynomial`, `isDiagPoly_blockFueterPolynomial` — **Theorem 3.3.1 (i)**:
  `x ↦ ρ(V_l(x)) w` is homogeneous of degree `k` and monogenic; for the left-regular action, `V_l`
  is left monogenic.

## Deviations from the source

The source's combinations `(l)` (multisets of `{2, …, m_j}`) are read as words `l ∈ {1, …, a}^k`
with coefficient families symmetric in the word (`c (l ∘ σ) = c l`), which are the families
indexed by the combinations; linear independence of the `V^{(l)}` over the combinations is the
statement that such a family with `∑_l V_l c_l = 0` vanishes. The proofs are not the source's,
which refers to Theorems 1.5.3–1.5.4: monogenicity is reduced by polarization to the powers
`Z_S(x)ᵏ` of sums of Fueter variables, which lie in a commutative subalgebra, and uniqueness
reads the coefficients off as derivatives at the origin along the spatial basis vectors, where
the `z_p` are scalars.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

open ClassicalAnalysis

namespace CliffordAnalysis

section Multilinear

variable {k n : ℕ} {M W : Type*} [AddCommGroup M] [Module ℝ M]

variable [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A multilinear map on `(ℝⁿ)ᵏ` is continuous: it is a finite sum of coordinate monomials. -/
theorem MultilinearMap.continuous_of_euclideanPoint
    (N : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => EuclideanPoint n) W) : Continuous N := by
  classical
  have h : ∀ v : Fin k → EuclideanPoint n, N v =
      ∑ r : Fin k → Fin n, (∏ i, v i (r i)) • N (fun i => standardBasisVector (r i)) := by
    intro v
    have hv : v = fun i => ∑ j, v i j • standardBasisVector j := funext fun i => funext fun m => by
      simp [standardBasisVector, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [N.map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [N.map_smul_univ, Finset.prod_congr rfl fun i _ => RingHom.id_apply _]
  rw [show (N : (Fin k → EuclideanPoint n) → W) = fun v => ∑ r : Fin k → Fin n,
    (∏ i, v i (r i)) • N (fun i => standardBasisVector (r i)) from funext h]
  fun_prop

/-- A multilinear map on `(ℝⁿ)ᵏ` as a continuous multilinear map. -/
def MultilinearMap.toContinuousEuclidean
    (N : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => EuclideanPoint n) W) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanPoint n) W :=
  ⟨N, MultilinearMap.continuous_of_euclideanPoint N⟩

/-- `toContinuousEuclidean` does not change the map. -/
@[simp]
theorem MultilinearMap.toContinuousEuclidean_apply
    (N : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => EuclideanPoint n) W)
    (v : Fin k → EuclideanPoint n) :
    MultilinearMap.toContinuousEuclidean N v = N v := rfl

end Multilinear

section Block

variable {a k : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The Fueter variable `z_p` as a linear map `ℝ^{a+1} → Cl_{0,a+1}`. -/
def blockFueterVariableLinear (p : Fin a) :
    EuclideanPoint (a + 1) →ₗ[ℝ] EuclideanCliffordAlgebra (a + 1) where
  toFun := blockFueterVariable p
  map_add' x y := by
    simp only [blockFueterVariable, Pi.add_apply, map_add, add_smul]
    abel
  map_smul' c x := by
    simp only [blockFueterVariable, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Algebra.algebraMap_eq_smul_one, smul_add, smul_smul]

/-- `blockFueterVariableLinear p` is `z_p`. -/
@[simp]
theorem blockFueterVariableLinear_apply (p : Fin a) (x : EuclideanPoint (a + 1)) :
    blockFueterVariableLinear p x = blockFueterVariable p x := rfl

/-- `z_p(e_{q+1}) = δ_{pq}`: on the spatial basis vectors the Fueter variables are scalars. -/
theorem blockFueterVariable_standardBasisVector_succ (p q : Fin a) :
    blockFueterVariable p (standardBasisVector q.succ) =
      algebraMap ℝ _ (if p = q then 1 else 0) := by
  simp [blockFueterVariable, standardBasisVector, Pi.single_apply, Fin.succ_ne_zero,
    eq_comm]

/-- `z_p(e_0) = e_0 e_p`. -/
theorem blockFueterVariable_standardBasisVector_zero (p : Fin a) :
    blockFueterVariable p (standardBasisVector 0) =
      CliffordAlgebra.ι (euclideanQuadraticForm (a + 1)) (standardBasisVector 0) *
        CliffordAlgebra.ι (euclideanQuadraticForm (a + 1)) (standardBasisVector p.succ) := by
  simp [blockFueterVariable, standardBasisVector, (Fin.succ_ne_zero p)]

/-- The ordered Fueter products are homogeneous: `Z_l(t x) = tᵏ Z_l(x)`. -/
theorem blockFueterWord_smul (l : Fin k → Fin a) (t : ℝ) (x : EuclideanPoint (a + 1)) :
    blockFueterWord l (t • x) = t ^ k • blockFueterWord l x := by
  have h := (MultilinearMap.mkPiAlgebraFin ℝ k (EuclideanCliffordAlgebra (a + 1))).map_smul_univ
    (fun _ => t) (fun i => blockFueterVariable (l i) x)
  simp only [MultilinearMap.mkPiAlgebraFin_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, RingHom.id_apply] at h
  rw [blockFueterWord, blockFueterWord, ← h]
  exact congrArg _ (congrArg _ (funext fun i => (blockFueterVariableLinear (l i)).map_smul t x))

/-- The Fueter polynomials are homogeneous: `V_l(t x) = tᵏ V_l(x)`. -/
theorem blockFueterPolynomial_smul (l : Fin k → Fin a) (t : ℝ) (x : EuclideanPoint (a + 1)) :
    blockFueterPolynomial l (t • x) = t ^ k • blockFueterPolynomial l x := by
  simp only [blockFueterPolynomial, blockFueterWord_smul, ← Finset.smul_sum, smul_comm (t ^ k)]

/-- The ordered Fueter product as a continuous multilinear map:
`(x¹, …, xᵏ) ↦ ρ(z_{l₁}(x¹) ⋯ z_{l_k}(xᵏ)) w`. -/
def blockFueterWordCMM (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (l : Fin k → Fin a) (w : W) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanPoint (a + 1)) W :=
  MultilinearMap.toContinuousEuclidean
    (((LinearMap.applyₗ w).comp ρ.toLinearMap).compMultilinearMap
      ((MultilinearMap.mkPiAlgebraFin ℝ k (EuclideanCliffordAlgebra (a + 1))).compLinearMap
        fun i => blockFueterVariableLinear (l i)))

/-- The value of `blockFueterWordCMM`. -/
theorem blockFueterWordCMM_apply (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (l : Fin k → Fin a) (w : W) (v : Fin k → EuclideanPoint (a + 1)) :
    blockFueterWordCMM ρ l w v =
      ρ (List.ofFn fun i => blockFueterVariable (l i) (v i)).prod w := rfl

/-- `x ↦ ρ(Z_l(x)) w` is a homogeneous polynomial of degree `k`. -/
theorem isDiagPoly_blockFueterWord (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (l : Fin k → Fin a) (w : W) : IsDiagPoly k fun x => ρ (blockFueterWord l x) w :=
  ⟨blockFueterWordCMM ρ l w, fun _ => rfl⟩

/-- On the spatial basis vectors, `ρ(z_{l₁}(e_{m₁}) ⋯ z_{l_k}(e_{m_k})) w = δ_{lm} w`. -/
theorem blockFueterWordCMM_apply_succ
    (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W) (l m : Fin k → Fin a) (w : W) :
    blockFueterWordCMM ρ l w (fun i => standardBasisVector (m i).succ) =
      if l = m then w else 0 := by
  classical
  rw [blockFueterWordCMM_apply]
  simp only [blockFueterVariable_standardBasisVector_succ]
  rw [show (List.ofFn fun i => algebraMap ℝ (EuclideanCliffordAlgebra (a + 1))
      (if l i = m i then (1 : ℝ) else 0)) =
      (List.ofFn fun i => if l i = m i then (1 : ℝ) else 0).map
      (algebraMap ℝ (EuclideanCliffordAlgebra (a + 1))) from (List.map_ofFn).symm,
    ← map_list_prod, List.prod_ofFn, AlgHom.commutes, Module.algebraMap_end_apply,
    Finset.prod_boole]
  by_cases h : l = m
  · simp [h]
  · simpa [h] using fun h' => absurd (funext h') h

/-- **The coefficients of a symmetric combination of ordered Fueter products**: for a family `c`
of vectors symmetric in the word (`c (l ∘ σ) = c l`),
`∂_{x_{m₁}} ⋯ ∂_{x_{m_k}} [∑_l Z_l(x) c_l](0) = k! c_m`. -/
theorem blockTaylorCoeff_sum_blockFueterWord
    (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W) {c : (Fin k → Fin a) → W}
    (hc : ∀ l (σ : Equiv.Perm (Fin k)), c (l ∘ σ) = c l) (m : Fin k → Fin a) :
    blockTaylorCoeff m (fun x => ∑ l, ρ (blockFueterWord l x) (c l)) =
      (k.factorial : ℝ) • c m := by
  classical
  have hP : (fun x => ∑ l, ρ (blockFueterWord l x) (c l)) =
      fun x => (∑ l, blockFueterWordCMM ρ l (c l)) fun _ => x := funext fun x => by
    rw [sum_apply]; rfl
  rw [blockTaylorCoeff, hP, ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal]
  have h1 : ∀ σ : Equiv.Perm (Fin k), (∑ l, blockFueterWordCMM ρ l (c l))
      (fun i => standardBasisVector (m (σ i)).succ) = c m := fun σ => by
    rw [sum_apply]
    simp_rw [show (fun i => standardBasisVector (m (σ i)).succ) =
      fun i => standardBasisVector ((m ∘ σ) i).succ from rfl, blockFueterWordCMM_apply_succ]
    rw [Finset.sum_ite_eq' Finset.univ (m ∘ σ) c]
    simp only [Finset.mem_univ, ↓reduceIte, hc]
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]

/-- Against a symmetric family of coefficients the Fueter polynomials and the ordered products
give the same sum. -/
theorem sum_blockFueterPolynomial_eq_of_symm
    (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W) {c : (Fin k → Fin a) → W}
    (hc : ∀ l (σ : Equiv.Perm (Fin k)), c (l ∘ σ) = c l) (x : EuclideanPoint (a + 1)) :
    ∑ l, ρ (blockFueterPolynomial l x) (c l) = ∑ l, ρ (blockFueterWord l x) (c l) := by
  have hσ : ∀ σ : Equiv.Perm (Fin k), ∑ l : Fin k → Fin a,
      ρ (blockFueterWord (l ∘ σ) x) (c l) = ∑ l, ρ (blockFueterWord l x) (c l) := by
    intro σ
    rw [Finset.sum_congr rfl fun l _ => by rw [← hc l σ]]
    exact Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl _)) _ _ fun l => rfl
  simp only [blockFueterPolynomial, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp_rw [hσ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- **The coefficients in the Fueter basis are the derivatives** [DSS92, II.3.3, Theorem 3.3.1
(ii), p. 245]: for `c` symmetric in the word,
`∂_{x_{m₁}} ⋯ ∂_{x_{m_k}} [∑_l V_l(x) c_l](0) = k! c_m`. -/
theorem blockTaylorCoeff_sum_blockFueterPolynomial
    (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W) {c : (Fin k → Fin a) → W}
    (hc : ∀ l (σ : Equiv.Perm (Fin k)), c (l ∘ σ) = c l) (m : Fin k → Fin a) :
    blockTaylorCoeff m (fun x => ∑ l, ρ (blockFueterPolynomial l x) (c l)) =
      (k.factorial : ℝ) • c m := by
  simp_rw [sum_blockFueterPolynomial_eq_of_symm ρ hc]
  exact blockTaylorCoeff_sum_blockFueterWord ρ hc m

/-- **Linear independence of the Fueter polynomials** [DSS92, II.3.3, Theorem 3.3.1 (ii),
"unique decomposition", p. 245]: if `∑_l V_l(x) c_l = 0` for all `x`, with `c` symmetric in the
word (a family indexed by the combinations), then `c = 0`. -/
theorem eq_zero_of_sum_blockFueterPolynomial_eq_zero
    (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W) {c : (Fin k → Fin a) → W}
    (hc : ∀ l (σ : Equiv.Perm (Fin k)), c (l ∘ σ) = c l)
    (h0 : ∀ x, ∑ l, ρ (blockFueterPolynomial l x) (c l) = 0) : c = 0 := by
  funext m
  have h := blockTaylorCoeff_sum_blockFueterPolynomial ρ hc m
  rw [show (fun x => ∑ l, ρ (blockFueterPolynomial l x) (c l)) = fun _ => 0 from funext h0,
    blockTaylorCoeff, iteratedFDeriv_fun_zero] at h
  exact (smul_eq_zero.1 h.symm).resolve_left (by positivity)

/-- Two symmetric families giving the same combination of Fueter polynomials coincide. -/
theorem eq_of_sum_blockFueterPolynomial_eq
    (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W) {c d : (Fin k → Fin a) → W}
    (hc : ∀ l (σ : Equiv.Perm (Fin k)), c (l ∘ σ) = c l)
    (hd : ∀ l (σ : Equiv.Perm (Fin k)), d (l ∘ σ) = d l)
    (h : ∀ x, ∑ l, ρ (blockFueterPolynomial l x) (c l) =
      ∑ l, ρ (blockFueterPolynomial l x) (d l)) : c = d := by
  have h0 := eq_zero_of_sum_blockFueterPolynomial_eq_zero ρ (c := c - d)
    (fun l σ => by simp only [Pi.sub_apply, hc, hd])
    (fun x => by simp only [Pi.sub_apply, map_sub, Finset.sum_sub_distrib, h x, sub_self])
  exact funext fun m => sub_eq_zero.1 (congrFun h0 m)

/-- **The decomposition of Theorem 3.3.1 (ii) is unique**: if
`P(x) = (1/k!) ∑_l V_l(x) c_l` with `c` symmetric in the word, then `c_m` is the derivative
`∂_{x_{m₁}} ⋯ ∂_{x_{m_k}} P(0)`, the coefficient of `IsDiagPoly.eq_sum_blockFueterPolynomial`. -/
theorem eq_blockTaylorCoeff_of_eq_sum_blockFueterPolynomial
    (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W) {c : (Fin k → Fin a) → W}
    (hc : ∀ l (σ : Equiv.Perm (Fin k)), c (l ∘ σ) = c l) {P : EuclideanPoint (a + 1) → W}
    (hP : ∀ x, P x = ((k.factorial : ℝ))⁻¹ • ∑ l, ρ (blockFueterPolynomial l x) (c l))
    (m : Fin k → Fin a) : c m = blockTaylorCoeff m P := by
  have hP' : P = fun x => ∑ l, ρ (blockFueterPolynomial l x) (((k.factorial : ℝ))⁻¹ • c l) :=
    funext fun x => by rw [hP, Finset.smul_sum]; simp only [map_smul]
  rw [hP', blockTaylorCoeff_sum_blockFueterPolynomial ρ (fun l σ => by rw [hc]), smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]

end Block

section Monogenic

variable {a k : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The derivative of a polynomial `τ ↦ ∑ₘ (τ − τ₀)ᵐ vₘ` at `τ₀`. -/
theorem hasDerivAt_sum_sub_pow_smul (n : ℕ) (v : ℕ → W) (τ₀ : ℝ) :
    HasDerivAt (fun τ : ℝ => ∑ m ∈ Finset.range n, (τ - τ₀) ^ m • v m)
      (∑ m ∈ Finset.range n, ((m : ℝ) * (τ₀ - τ₀) ^ (m - 1) * 1) • v m) τ₀ :=
  HasDerivAt.fun_sum fun m _ => (((hasDerivAt_id τ₀).sub_const τ₀).pow m).smul_const (v m)

/-- Along a coordinate line, for `Z` linear with commuting values:
`∂ᵢ ρ(Z(x)ᵏ) w = k ρ(Z(eᵢ) Z(x)^{k−1}) w`. -/
theorem hasDerivAt_rho_pow_update (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (Z : EuclideanPoint (a + 1) →ₗ[ℝ] EuclideanCliffordAlgebra (a + 1))
    (hZ : ∀ x y, Commute (Z x) (Z y)) (k : ℕ) (w : W) (y : EuclideanPoint (a + 1))
    (i : Fin (a + 1)) :
    HasDerivAt (fun s => ρ (Z (Function.update y i s) ^ k) w)
      ((k : ℝ) • ρ (Z (standardBasisVector i) * Z y ^ (k - 1)) w) (y i) := by
  classical
  have hupd : ∀ s, Function.update y i s = y + (s - y i) • standardBasisVector i := fun s => by
    funext j
    rcases eq_or_ne j i with rfl | h <;> simp [standardBasisVector, *]
  have hexp : ∀ s, ρ (Z (Function.update y i s) ^ k) w = ∑ m ∈ Finset.range (k + 1),
      (s - y i) ^ m •
        (((k.choose m : ℕ) : ℝ) • ρ (Z (standardBasisVector i) ^ m * Z y ^ (k - m)) w) :=
    fun s => by
    rw [hupd, map_add, map_smul, add_comm (Z y),
      ((hZ (standardBasisVector i) y).smul_left (s - y i)).add_pow, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_pow, smul_mul_assoc, smul_mul_assoc, ← nsmul_eq_mul', map_smul, map_nsmul,
      LinearMap.smul_apply, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [show (fun s => ρ (Z (Function.update y i s) ^ k) w) = _ from funext hexp]
  convert hasDerivAt_sum_sub_pow_smul (k + 1) _ (y i) using 1
  rcases k with _ | k
  · simp
  · rw [Finset.sum_eq_single 1 (fun m _ hm => by
      rcases m with _ | _ | m
      · simp
      · exact absurd rfl hm
      · simp) (fun h => absurd (Finset.mem_range.2 (by omega)) h)]
    simp

/-- **A finite combination of powers of commuting linear Clifford-valued functions is monogenic**
when each satisfies `∑ᵢ eᵢ Z(eᵢ) = 0`: `∂_x ∑_j c_j ρ(Z_j(x)ᵏ) w = 0`. -/
theorem actDirac_sum_smul_rho_pow (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    {ι : Type*} (u : Finset ι)
    (Z : ι → EuclideanPoint (a + 1) →ₗ[ℝ] EuclideanCliffordAlgebra (a + 1))
    (hZ : ∀ j x y, Commute (Z j x) (Z j y))
    (hD : ∀ j, ∑ i, CliffordAlgebra.ι (euclideanQuadraticForm (a + 1)) (standardBasisVector i) *
      Z j (standardBasisVector i) = 0) (c : ι → ℝ) (k : ℕ) (w : W) (y : EuclideanPoint (a + 1)) :
    actDirac ρ (fun x => ∑ j ∈ u, c j • ρ (Z j x ^ k) w) y = 0 := by
  have hpart : ∀ i, coordPartial i (fun x => ∑ j ∈ u, c j • ρ (Z j x ^ k) w) y =
      ∑ j ∈ u, c j • ((k : ℝ) • ρ (Z j (standardBasisVector i) * Z j y ^ (k - 1)) w) := fun i =>
    (HasDerivAt.fun_sum fun j _ =>
      (hasDerivAt_rho_pow_update ρ (Z j) (hZ j) k w y i).const_smul (c j)).deriv
  simp only [actDirac, hpart, map_sum, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h : ∑ i, ρ (CliffordAlgebra.ι (euclideanQuadraticForm (a + 1)) (standardBasisVector i))
      (ρ (Z j (standardBasisVector i) * Z j y ^ (k - 1)) w) =
      ρ ((∑ i, CliffordAlgebra.ι (euclideanQuadraticForm (a + 1)) (standardBasisVector i) *
        Z j (standardBasisVector i)) * Z j y ^ (k - 1)) w := by
    simp only [Finset.sum_mul, map_sum, LinearMap.sum_apply, map_mul, mul_apply_eq_comp]
  rw [← Finset.smul_sum, ← Finset.smul_sum, h, hD j]
  simp

/-- The Dirac condition for one Fueter variable: `∑ᵢ eᵢ z_p(eᵢ) = e₀ e₀ e_p + e_p = 0`. -/
theorem sum_ι_mul_blockFueterVariable (p : Fin a) :
    ∑ i, CliffordAlgebra.ι (euclideanQuadraticForm (a + 1)) (standardBasisVector i) *
      blockFueterVariable p (standardBasisVector i) = 0 := by
  classical
  rw [Fin.sum_univ_succ, blockFueterVariable_standardBasisVector_zero]
  simp only [blockFueterVariable_standardBasisVector_succ, apply_ite (algebraMap ℝ _), map_one,
    map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← mul_assoc, CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_standardBasisVector,
    map_neg, map_one, neg_one_mul, neg_add_cancel]

/-- A sum of Fueter variables `Z_S = ∑_{i∈S} z_{lᵢ}` is
`x ↦ ∑_{i∈S} x_{lᵢ} + x₀ ∑_{i∈S} e₀e_{lᵢ}`. -/
theorem sum_blockFueterVariableLinear_apply {ι : Type*} (S : Finset ι) (l : ι → Fin a)
    (x : EuclideanPoint (a + 1)) :
    (∑ i ∈ S, blockFueterVariableLinear (l i)) x =
      algebraMap ℝ _ (∑ i ∈ S, x (l i).succ) +
        x 0 • ∑ i ∈ S, CliffordAlgebra.ι (euclideanQuadraticForm (a + 1)) (standardBasisVector 0) *
          CliffordAlgebra.ι (euclideanQuadraticForm (a + 1)) (standardBasisVector (l i).succ) := by
  simp [LinearMap.sum_apply, blockFueterVariable, Finset.sum_add_distrib,
    Finset.smul_sum, map_sum]

/-- The values of a sum of Fueter variables commute: all lie in `ℝ[ε_S]`. -/
theorem commute_sum_blockFueterVariableLinear {ι : Type*} (S : Finset ι) (l : ι → Fin a)
    (x y : EuclideanPoint (a + 1)) :
    Commute ((∑ i ∈ S, blockFueterVariableLinear (l i)) x)
      ((∑ i ∈ S, blockFueterVariableLinear (l i)) y) := by
  rw [sum_blockFueterVariableLinear_apply, sum_blockFueterVariableLinear_apply]
  refine Commute.add_left (Commute.add_right ?_ ?_) (Commute.add_right ?_ ?_)
  · exact Algebra.commute_algebraMap_left _ _
  · exact Algebra.commute_algebraMap_left _ _
  · exact Algebra.commute_algebraMap_right _ _
  · exact ((Commute.refl _).smul_left _).smul_right _

/-- The Dirac condition `∑ᵢ eᵢ Z_S(eᵢ) = 0` for a sum of Fueter variables. -/
theorem sum_ι_mul_sum_blockFueterVariableLinear {ι : Type*} (S : Finset ι) (l : ι → Fin a) :
    ∑ i, CliffordAlgebra.ι (euclideanQuadraticForm (a + 1)) (standardBasisVector i) *
      (∑ j ∈ S, blockFueterVariableLinear (l j)) (standardBasisVector i) = 0 := by
  simp only [LinearMap.sum_apply, blockFueterVariableLinear_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => sum_ι_mul_blockFueterVariable (l j)

/-- **The Fueter polynomials by polarization**:
`k! V_l(x) = ∑_{S ⊆ {1,…,k}} (−1)^{k−|S|} (∑_{i∈S} z_{lᵢ}(x))ᵏ`. -/
theorem blockFueterPolynomial_eq_sum_powerset (l : Fin k → Fin a) (x : EuclideanPoint (a + 1)) :
    blockFueterPolynomial l x = ∑ S : Finset (Fin k),
      (((k.factorial : ℝ))⁻¹ * (-1 : ℝ) ^ (k - S.card)) •
        ((∑ i ∈ S, blockFueterVariableLinear (l i)) x) ^ k := by
  have h := MultilinearMap.sum_perm_eq_sum_powerset
    (MultilinearMap.mkPiAlgebraFin ℝ k (EuclideanCliffordAlgebra (a + 1)))
    (fun i => blockFueterVariable (l i) x)
  simp only [MultilinearMap.mkPiAlgebraFin_apply_const] at h
  rw [blockFueterPolynomial]
  simp only [MultilinearMap.mkPiAlgebraFin_apply] at h
  rw [show (∑ σ : Equiv.Perm (Fin k), blockFueterWord (l ∘ σ) x) =
    ∑ σ : Equiv.Perm (Fin k), (List.ofFn fun i => blockFueterVariable (l (σ i)) x).prod from rfl,
    h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [smul_smul]
  congr 2
  simp [LinearMap.sum_apply]

/-- **The Fueter polynomials are monogenic** [DSS92, II.3.3, Theorem 3.3.1 (i), p. 245]: for every
`w`, `∂_x ρ(V_l(x)) w = 0`; with the left-regular action, `V_l` is left monogenic. By
polarization `V_l` is a combination of powers `Z_S(x)ᵏ` of sums of Fueter variables, and
`Z_S(x) = λ(x) + x₀ ε_S` lies in the commutative algebra `ℝ[ε_S]` with `∑ᵢ eᵢ Z_S(eᵢ) = 0`. -/
theorem actDirac_blockFueterPolynomial
    (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W) (l : Fin k → Fin a) (w : W)
    (y : EuclideanPoint (a + 1)) : actDirac ρ (fun x => ρ (blockFueterPolynomial l x) w) y = 0 := by
  have h : (fun x => ρ (blockFueterPolynomial l x) w) = fun x => ∑ S ∈ Finset.univ,
      (((k.factorial : ℝ))⁻¹ * (-1 : ℝ) ^ (k - S.card)) •
        ρ (((∑ i ∈ S, blockFueterVariableLinear (l i)) x) ^ k) w := funext fun x => by
    rw [blockFueterPolynomial_eq_sum_powerset, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply]
  rw [h]
  exact actDirac_sum_smul_rho_pow ρ Finset.univ _
    (fun S => commute_sum_blockFueterVariableLinear S l)
    (fun S => sum_ι_mul_sum_blockFueterVariableLinear S l) _ k w y

/-- `x ↦ ρ(V_l(x)) w` is a homogeneous polynomial of degree `k`: with
`actDirac_blockFueterPolynomial`, an inner spherical monogenic of degree `k`
[DSS92, II.3.3, Theorem 3.3.1 (i), p. 245]. -/
theorem isDiagPoly_blockFueterPolynomial
    (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W) (l : Fin k → Fin a) (w : W) :
    IsDiagPoly k fun x => ρ (blockFueterPolynomial l x) w := by
  have h : (fun x => ρ (blockFueterPolynomial l x) w) = fun x =>
      ((k.factorial : ℝ))⁻¹ • ∑ σ : Equiv.Perm (Fin k), ρ (blockFueterWord (l ∘ σ) x) w :=
    funext fun x => by
      simp only [blockFueterPolynomial, map_smul, map_sum, LinearMap.smul_apply,
        LinearMap.sum_apply]
  rw [h]
  exact (IsDiagPoly.sum (Finset.univ : Finset (Equiv.Perm (Fin k)))
    fun σ _ => isDiagPoly_blockFueterWord ρ (l ∘ σ) w).smul _

end Monogenic

end CliffordAnalysis

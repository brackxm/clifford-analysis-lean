/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockMonogenicSplittingDimension

/-!
# The radial factors of the splitting of `M⁺(m; s)`, `N` blocks

[DSS92, II.4, (4.1)–(4.2), p. 256, Lemma 4.3, pp. 256–258; II.2.3.4, p. 239]: the members of the
splitting of `M⁺(m; s)` are radial factors times elements of `M⁺_{(k)}`; for two blocks the
radial factors are the Jacobi polynomials of Lemma 4.4. For `N` blocks this file describes them
as the kernel of the coefficient matrix of `∂ₓ` on the pieces `r^{2i} x^σ P`.

* `polyaxialLaurentCoeff_true_monomial`, `polyaxialLaurentCoeff_false_monomial`,
  `polyDiracCoeff`, `polyDiracSign`, `polyRadialIndex_update_odd`, `polyRadialIndex_update_even`,
  `blockDirac_polyaxialFischerPiece_polyRadialIndex` — **`∂_{x_j}` on a piece, in degrees**: for
  `P ∈ M⁺_{(k)}` the piece of degrees `x` (`x_j = 2 i_j + σ_j`) goes to `ε_j(x) c_j(x)` times the
  piece of degrees `x − e_j`, `c_j(x) = x_j` for `x_j` even and `−(2k_j + m_j + x_j − 1)` for
  `x_j` odd.
* `polyRadialCombination m c v P = ∑_{|x|=c} v_x r^{2i(x)} x^{σ(x)} P`, `polyRadialDirac` — the
  matrix `(D v)_y = ∑_j ε_j(y + e_j) c_j(y + e_j) v_{y+e_j}`;
  `polynomialDirac_polyRadialCombination` — `∂ₓ(R_v P) = R_{Dv} P`.
* `polyRadialFactors m k c` — **the radial factors of codegree `c`**, the coefficient vectors on
  `|x| = c` with `D v = 0`; `polyRadialCombination_mem_polyMonogenicSplitPiece` — `R_v P` lies in
  `W_{|k|+c,(k)}` for every radial factor `v` and `P ∈ M⁺_{(k)}`.
* `linearIndependent_polyRadialCombination`, `mem_span_polyRadialCombination`,
  `polyRadialFactorBasis` — **the basis of `W_{|k|+c,(k)}` by radial factors**: for bases
  `(v_ν)` of the radial factors and `(P_ι)` of `M⁺_{(k)}`, the products `R_{v_ν} P_ι` form a basis
  of `W_{|k|+c,(k)}`; the coefficient vectors of an element of `W_{|k|+c,(k)}` in each `P_ι` are
  radial factors, `∂ₓ` acting on them through `D` and the block Fischer decomposition being
  unique.
* `finrank_polyRadialFactors_mul` — `dim R_c · dim M⁺_{(k)} = ((N − 1) multichoose c) dim M⁺_{(k)}`,
  so the radial factors of codegree `c` number `(N − 1) multichoose c` when `M⁺_{(k)} ≠ 0`.

## Deviations from the source

The source writes the radial factors through Jacobi polynomials for two blocks; here they are the
solution space of the linear system `D v = 0`, for any number of blocks, and no closed form is
given.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CliffordAnalysis

section Coefficients

variable {n N : ℕ}

/-- `∂_j` of the radial monomial with `σ_j = 1`: `−((2k_j + m_j) + 2 i_j) r^{2i}`. -/
theorem polyaxialLaurentCoeff_true_monomial (M : Fin N → Finset (Fin n)) (k : Fin N → ℕ)
    (j : Fin N) (i : Fin N →₀ ℕ) :
    polyaxialLaurentCoeff M k j true (MvPolynomial.monomial i 1) =
      (-((2 * k j + (M j).card : ℝ) + 2 * i j)) • MvPolynomial.monomial i 1 := by
  have hX : MvPolynomial.X j * MvPolynomial.pderiv j (MvPolynomial.monomial i (1 : ℝ)) =
      (i j : ℝ) • MvPolynomial.monomial i 1 := by
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    by_cases h : i j = 0
    · simp [h]
    · have hs : Finsupp.single j 1 + (i - Finsupp.single j 1) = i := by
        ext t
        by_cases ht : j = t
        · subst ht; simp; omega
        · simp [ht]
      rw [hs, one_mul]
  simp only [polyaxialLaurentCoeff, ↓reduceIte, hX, smul_smul, ← add_smul, neg_smul]

/-- `∂_j` of the radial monomial with `σ_j = 0`: `2 i_j r^{2(i − e_j)}`. -/
theorem polyaxialLaurentCoeff_false_monomial (M : Fin N → Finset (Fin n)) (k : Fin N → ℕ)
    (j : Fin N) (i : Fin N →₀ ℕ) :
    polyaxialLaurentCoeff M k j false (MvPolynomial.monomial i 1) =
      (2 * i j : ℝ) • MvPolynomial.monomial (i - Finsupp.single j 1) 1 := by
  simp only [polyaxialLaurentCoeff, Bool.false_eq_true, ↓reduceIte, MvPolynomial.pderiv_monomial,
    one_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

/-- The coefficient of `∂_{x_j}` on the piece of degrees `x`: `x_j` for `x_j` even and
`−(2k_j + m_j + x_j − 1)` for `x_j` odd ([DSS92, II.2.3.4, p. 239]). -/
def polyDiracCoeff (M : Fin N → Finset (Fin n)) (k : Fin N → ℕ) (x : Fin N → ℕ) (j : Fin N) :
    ℝ :=
  if x j % 2 = 1 then -((2 * k j + (M j).card : ℝ) + ((x j - 1 : ℕ) : ℝ)) else (x j : ℝ)

/-- The sign `(−1)^{σ_1 + ⋯ + σ_{j−1}}` of `∂_{x_j}` on the piece of degrees `x`. -/
def polyDiracSign (x : Fin N → ℕ) (j : Fin N) : ℝ :=
  (-1 : ℝ) ^ blockSignExponent (polyRadialIndex x).2 j

/-- Lowering an odd degree `x_j`: `σ_j` drops, `i` stays. -/
theorem polyRadialIndex_update_odd (x : Fin N → ℕ) (j : Fin N) (hx : x j % 2 = 1) :
    polyRadialIndex (Function.update x j (x j - 1)) =
      ((polyRadialIndex x).1, Function.update (polyRadialIndex x).2 j false) := by
  refine Prod.ext (Finsupp.ext fun t => ?_) (funext fun t => ?_)
  · by_cases ht : t = j
    · subst ht
      simp only [polyRadialIndex, Finsupp.coe_equivFunOnFinite_symm, Function.update_self]
      omega
    · simp [polyRadialIndex, Function.update_of_ne ht]
  · by_cases ht : t = j
    · subst ht
      simp only [polyRadialIndex, Function.update_self]
      simp only [decide_eq_false_iff_not]
      omega
    · simp [polyRadialIndex, Function.update_of_ne ht]

/-- Lowering a nonzero even degree `x_j`: `i_j` drops by one, `σ_j` rises. -/
theorem polyRadialIndex_update_even (x : Fin N → ℕ) (j : Fin N) (hx : x j % 2 = 0)
    (hx0 : x j ≠ 0) :
    polyRadialIndex (Function.update x j (x j - 1)) =
      ((polyRadialIndex x).1 - Finsupp.single j 1,
        Function.update (polyRadialIndex x).2 j true) := by
  refine Prod.ext (Finsupp.ext fun t => ?_) (funext fun t => ?_)
  · by_cases ht : t = j
    · subst ht
      simp only [polyRadialIndex, Finsupp.coe_equivFunOnFinite_symm, Function.update_self,
        Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      omega
    · simp [polyRadialIndex, Function.update_of_ne ht, Ne.symm ht]
  · by_cases ht : t = j
    · subst ht
      simp only [polyRadialIndex, Function.update_self, decide_eq_true_iff]
      omega
    · simp [polyRadialIndex, Function.update_of_ne ht]

/-- **`∂_{x_j}` on a piece, in degrees**: for `P` separately monogenic of degree `(k)`,
`∂_{x_j}(r^{2i(x)} x^{σ(x)} P) = ε_j(x) c_j(x) r^{2i(x−e_j)} x^{σ(x−e_j)} P`, the piece of
degrees `x − e_j` ([DSS92, II.2.3.4, p. 239]). -/
theorem blockDirac_polyaxialFischerPiece_polyRadialIndex (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (k : Fin N → ℕ)
    {P : CliffordPolynomial n} (hD : ∀ j, blockDirac (M j) P = 0)
    (hE : ∀ j, blockEuler (M j) P = (k j : ℝ) • P) (x : Fin N → ℕ) (j : Fin N) :
    blockDirac (M j) (polyaxialFischerPiece M (polyRadialIndex x).1 (polyRadialIndex x).2 P) =
      (polyDiracSign x j * polyDiracCoeff M k x j) •
        polyaxialFischerPiece M (polyRadialIndex (Function.update x j (x j - 1))).1
          (polyRadialIndex (Function.update x j (x j - 1))).2 P := by
  rw [polyaxialFischerPiece_apply, blockDirac_blockRadial_blockPositionMonomial M hdisj k hD hE]
  rcases Nat.mod_two_eq_zero_or_one (x j) with hx | hx
  · have hσ : (polyRadialIndex x).2 j = false := by simp [polyRadialIndex, hx]
    rw [hσ, polyaxialLaurentCoeff_false_monomial]
    by_cases hx0 : x j = 0
    · have hi : (polyRadialIndex x).1 j = 0 := by simp [polyRadialIndex, hx0]
      simp [hi, polyDiracCoeff, hx0, blockRadial, polynomialScalarMul_zero]
    · rw [polyRadialIndex_update_even x j hx hx0, polyaxialFischerPiece_apply, blockRadial,
        map_smul, ← blockRadial, polynomialScalarMul_smul, smul_smul, Bool.not_false]
      congr 2
      simp only [polyDiracCoeff, hx, zero_ne_one, ↓reduceIte]
      have : 2 * (x j / 2) = x j := by omega
      simp only [polyRadialIndex, Finsupp.coe_equivFunOnFinite_symm]
      exact_mod_cast this
  · have hσ : (polyRadialIndex x).2 j = true := by simp [polyRadialIndex, hx]
    rw [hσ, polyaxialLaurentCoeff_true_monomial, polyRadialIndex_update_odd x j hx,
      polyaxialFischerPiece_apply, blockRadial, map_smul, ← blockRadial, polynomialScalarMul_smul,
      smul_smul, Bool.not_true]
    congr 2
    simp only [polyDiracCoeff, hx, ↓reduceIte]
    congr 1
    have : 2 * (x j / 2) = x j - 1 := by omega
    simp only [polyRadialIndex, Finsupp.coe_equivFunOnFinite_symm]
    rw [← this]
    push_cast
    ring

end Coefficients


section Combination

variable {N : ℕ}

/-- `∑ᵢ (update x j a) i + x_j = ∑ᵢ xᵢ + a`. -/
theorem sum_update_add (x : Fin N → ℕ) (j : Fin N) (a : ℕ) :
    ∑ i, Function.update x j a i + x j = ∑ i, x i + a := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have : ∑ i ∈ Finset.univ \ {j}, x i = ∑ i ∈ Finset.univ.erase j, x i := by
    rw [Finset.sdiff_singleton_eq_erase]
  rw [this]
  ring

variable {m : Fin N → ℕ}

/-- **The radial combination** `∑_{|x| = c} v_x r^{2i(x)} x^{σ(x)} P` of a coefficient vector `v`
and `P`: the radial factor `∑_x v_x r^{2i(x)} x^{σ(x)}` times `P`. -/
def polyRadialCombination (m : Fin N → ℕ) (c : ℕ) (v : (Fin N → ℕ) → ℝ)
    (P : CliffordPolynomial (polyDim m)) : CliffordPolynomial (polyDim m) :=
  ∑ x ∈ Nat.antidiagonalTuple N c,
    v x • polyaxialFischerPiece (polyBlock m) (polyRadialIndex x).1 (polyRadialIndex x).2 P

/-- **The coefficient matrix of `∂ₓ` on the radial factors**:
`(D v)_y = ∑_j ε_j(y + e_j) c_j(y + e_j) v_{y + e_j}`. -/
def polyRadialDirac (m k : Fin N → ℕ) (v : (Fin N → ℕ) → ℝ) (y : Fin N → ℕ) : ℝ :=
  ∑ j, polyDiracSign (Function.update y j (y j + 1)) j *
    polyDiracCoeff (polyBlock m) k (Function.update y j (y j + 1)) j *
      v (Function.update y j (y j + 1))

/-- **`∂ₓ` on a radial combination**: `∂ₓ(R_v P) = R_{D v} P` for `P ∈ M⁺_{(k)}`; the Dirac
operator acts on the radial factors through the scalar matrix `D` of `polyRadialDirac`. -/
theorem polynomialDirac_polyRadialCombination {k : Fin N → ℕ}
    {P : CliffordPolynomial (polyDim m)} (hP : P ∈ blockMonogenicSubmodule (polyBlock m) k)
    (c : ℕ) (v : (Fin N → ℕ) → ℝ) :
    polynomialDirac (polyRadialCombination m (c + 1) v P) =
      polyRadialCombination m c (polyRadialDirac m k v) P := by
  classical
  have hcov := polyBlock_cover (m := m)
  have hdisj := polyBlock_disjoint m
  simp only [polyRadialCombination, polyRadialDirac, polynomialDirac_eq_sum_blockDirac
    (polyBlock m) hdisj hcov, map_sum, map_smul,
    blockDirac_polyaxialFischerPiece_polyRadialIndex (polyBlock m) hdisj k
      (fun j => (hP j).1) (fun j => (hP j).2), smul_smul, Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hz : ∀ x : Fin N → ℕ, x j = 0 → polyDiracCoeff (polyBlock m) k x j = 0 := by
    intro x hx
    simp [polyDiracCoeff, hx]
  have hup : ∀ x : Fin N → ℕ, x j ≠ 0 →
      Function.update (Function.update x j (x j - 1)) j
        (Function.update x j (x j - 1) j + 1) = x := by
    intro x hx
    funext t
    by_cases ht : t = j
    · subst ht; simp; omega
    · simp [Function.update_of_ne ht]
  have hdown : ∀ y : Fin N → ℕ,
      Function.update (Function.update y j (y j + 1)) j
        (Function.update y j (y j + 1) j - 1) = y := by
    intro y
    funext t
    by_cases ht : t = j
    · subst ht; simp
    · simp [Function.update_of_ne ht]
  refine Finset.sum_bij_ne_zero (fun x _ _ => Function.update x j (x j - 1))
    (fun x hx hne => ?_) (fun x₁ _ h₁ x₂ _ h₂ he => ?_) (fun y hy hne => ?_)
    (fun x _ hne => ?_)
  · have hxj : x j ≠ 0 := fun h0 => hne (by rw [hz x h0]; simp)
    rw [Nat.mem_antidiagonalTuple] at hx ⊢
    have := sum_update_add x j (x j - 1)
    omega
  · have h₁' : x₁ j ≠ 0 := fun h0 => h₁ (by rw [hz x₁ h0]; simp)
    have h₂' : x₂ j ≠ 0 := fun h0 => h₂ (by rw [hz x₂ h0]; simp)
    rw [← hup x₁ h₁', ← hup x₂ h₂', he]
  · refine ⟨Function.update y j (y j + 1), ?_, ?_, hdown y⟩
    · rw [Nat.mem_antidiagonalTuple] at hy ⊢
      have := sum_update_add y j (y j + 1)
      omega
    · rw [hdown y]
      intro h0
      apply hne
      rw [← h0]
      ring_nf
  · have hxj : x j ≠ 0 := fun h0 => hne (by rw [hz x h0]; simp)
    rw [hup x hxj]
    ring_nf

end Combination


section Factors

variable {N : ℕ} {m : Fin N → ℕ}

/-- A coefficient vector on the degrees `|x| = c`, extended by `0`. -/
def polyRadialExtend {c : ℕ} (v : Nat.antidiagonalTuple N c → ℝ) : (Fin N → ℕ) → ℝ :=
  fun x => if h : x ∈ Nat.antidiagonalTuple N c then v ⟨x, h⟩ else 0

theorem polyRadialExtend_add {c : ℕ} (v w : Nat.antidiagonalTuple N c → ℝ) :
    polyRadialExtend (v + w) = polyRadialExtend v + polyRadialExtend w := by
  funext x
  simp only [polyRadialExtend, Pi.add_apply]
  split_ifs <;> simp

theorem polyRadialExtend_smul {c : ℕ} (a : ℝ) (v : Nat.antidiagonalTuple N c → ℝ) :
    polyRadialExtend (a • v) = a • polyRadialExtend v := by
  funext x
  simp only [polyRadialExtend, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem polyRadialDirac_add (k : Fin N → ℕ) (v w : (Fin N → ℕ) → ℝ) (y : Fin N → ℕ) :
    polyRadialDirac m k (v + w) y = polyRadialDirac m k v y + polyRadialDirac m k w y := by
  simp only [polyRadialDirac, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem polyRadialDirac_smul (k : Fin N → ℕ) (a : ℝ) (v : (Fin N → ℕ) → ℝ) (y : Fin N → ℕ) :
    polyRadialDirac m k (a • v) y = a * polyRadialDirac m k v y := by
  simp only [polyRadialDirac, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

variable (m) in
/-- **The radial factors of codegree `c`** for `M⁺_{(k)}`: the coefficient vectors `v` on the
degrees `|x| = c` with `D v = 0` on `|y| = c − 1`, `D` the coefficient matrix of `∂ₓ`
(`polyRadialDirac`). For `c = 0` the condition is empty. -/
def polyRadialFactors (k : Fin N → ℕ) (c : ℕ) :
    Submodule ℝ (Nat.antidiagonalTuple N c → ℝ) where
  carrier := {v | ∀ y ∈ Nat.antidiagonalTuple N (c - 1),
    polyRadialDirac m k (polyRadialExtend v) y = 0}
  add_mem' {v w} hv hw y hy := by
    rw [polyRadialExtend_add, polyRadialDirac_add, hv y hy, hw y hy, add_zero]
  zero_mem' y _ := by
    have : polyRadialExtend (0 : Nat.antidiagonalTuple N c → ℝ) = 0 := by
      funext x; simp [polyRadialExtend]
    rw [this]
    simp [polyRadialDirac]
  smul_mem' a v hv y hy := by
    rw [polyRadialExtend_smul, polyRadialDirac_smul, hv y hy, mul_zero]

/-- The radial combination of an extended vector is a sum over the degrees `|x| = c`. -/
theorem polyRadialCombination_extend {c : ℕ} (v : Nat.antidiagonalTuple N c → ℝ)
    (P : CliffordPolynomial (polyDim m)) :
    polyRadialCombination m c (polyRadialExtend v) P =
      ∑ x : Nat.antidiagonalTuple N c, v x •
        polyaxialFischerPiece (polyBlock m) (polyRadialIndex x.1).1 (polyRadialIndex x.1).2 P := by
  rw [polyRadialCombination, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [polyRadialExtend, x.2]

/-- The radial combination as a value of `polyDegreePartMap`. -/
theorem polyRadialCombination_extend_eq_polyDegreePartMap {k : Fin N → ℕ} {c : ℕ}
    (v : Nat.antidiagonalTuple N c → ℝ) (P : blockMonogenicSubmodule (polyBlock m) k) :
    polyRadialCombination m c (polyRadialExtend v) P =
      polyDegreePartMap m k c (fun x => v x • P) := by
  rw [polyRadialCombination_extend, polyDegreePartMap_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Submodule.coe_smul, map_smul]

/-- `∂ₓ` kills the radial combinations of codegree `0`. -/
theorem polynomialDirac_polyRadialCombination_zero {k : Fin N → ℕ}
    {P : CliffordPolynomial (polyDim m)} (hP : P ∈ blockMonogenicSubmodule (polyBlock m) k)
    (v : (Fin N → ℕ) → ℝ) : polynomialDirac (polyRadialCombination m 0 v P) = 0 := by
  have hdisj := polyBlock_disjoint m
  simp only [polyRadialCombination, Nat.antidiagonalTuple_zero_right, Finset.sum_singleton,
    map_smul, polynomialDirac_eq_sum_blockDirac (polyBlock m) hdisj polyBlock_cover,
    blockDirac_polyaxialFischerPiece_polyRadialIndex (polyBlock m) hdisj k
      (fun j => (hP j).1) (fun j => (hP j).2)]
  simp [polyDiracCoeff]

/-- **A radial factor times `P ∈ M⁺_{(k)}` lies in `W_{|k|+c,(k)}`.** -/
theorem polyRadialCombination_mem_polyMonogenicSplitPiece {k : Fin N → ℕ} {c : ℕ}
    {v : Nat.antidiagonalTuple N c → ℝ} (hv : v ∈ polyRadialFactors m k c)
    (P : blockMonogenicSubmodule (polyBlock m) k) :
    polyRadialCombination m c (polyRadialExtend v) P ∈
      polyMonogenicSplitPiece m (∑ j, k j + c) k := by
  rw [polyMonogenicSplitPiece_eq_inf_ker]
  refine ⟨?_, ?_⟩
  · rw [polyRadialCombination_extend_eq_polyDegreePartMap]
    exact polyDegreePartMap_mem k c _
  · change polynomialDiracLinearMap (polyRadialCombination m c (polyRadialExtend v) P) = 0
    rw [polynomialDiracLinearMap_apply]
    cases c with
    | zero => exact polynomialDirac_polyRadialCombination_zero P.2 _
    | succ c =>
      rw [polynomialDirac_polyRadialCombination P.2, polyRadialCombination]
      exact Finset.sum_eq_zero fun y hy => by rw [hv y hy, zero_smul]

end Factors


/-- The vectors of a basis of a submodule are linearly independent in the ambient space. -/
theorem linearIndependent_coe_basis {V : Type*} [AddCommGroup V] [Module ℝ V]
    {p : Submodule ℝ V} {κ : Type*} [Fintype κ] (b : Module.Basis κ ℝ p) :
    LinearIndependent ℝ fun i => (b i : V) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 : ∑ j, g j • b j = 0 := by
    refine Subtype.ext ?_
    rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
    simpa only [Submodule.coe_smul] using hg
  have := congrArg (fun x => b.repr x i) h0
  simpa [b.repr_sum_self, Finsupp.single_apply] using this

section Basis

variable {N : ℕ} {m : Fin N → ℕ}

/-- A radial combination as a value of `polyDegreePartMap`, for any coefficient function. -/
theorem polyRadialCombination_eq_polyDegreePartMap {k : Fin N → ℕ} {c : ℕ}
    (u : (Fin N → ℕ) → ℝ) (P : blockMonogenicSubmodule (polyBlock m) k) :
    polyRadialCombination m c u P = polyDegreePartMap m k c (fun x => u x.1 • P) := by
  rw [polyRadialCombination, polyDegreePartMap_apply, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Submodule.coe_smul, map_smul]

/-- In codegree `0` every coefficient vector is a radial factor. -/
theorem polyRadialFactors_zero (k : Fin N → ℕ) : polyRadialFactors m k 0 = ⊤ := by
  refine eq_top_iff.2 fun v _ y hy => ?_
  simp only [polyRadialDirac]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hy0 : y = 0 := by
    simpa [Nat.antidiagonalTuple_zero_right] using hy
  have hx : Function.update y j (y j + 1) ∉ Nat.antidiagonalTuple N 0 := by
    rw [Nat.mem_antidiagonalTuple]
    have := sum_update_add y j (y j + 1)
    omega
  simp [polyRadialExtend, hx]

variable (hm : ∀ j, 0 < m j)
include hm

/-- **Linear independence of the products `R_{v_ν} P_ι`**: for linearly independent radial
factors `v_ν` and linearly independent `P_ι ∈ M⁺_{(k)}`, the `R_{v_ν} P_ι` are linearly
independent; the block Fischer decomposition is unique. -/
theorem linearIndependent_polyRadialCombination {k : Fin N → ℕ} {c : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] {v : ι → Nat.antidiagonalTuple N c → ℝ} (hv : LinearIndependent ℝ v)
    {P : κ → CliffordPolynomial (polyDim m)}
    (hPK : ∀ b, P b ∈ blockMonogenicSubmodule (polyBlock m) k) (hP : LinearIndependent ℝ P) :
    LinearIndependent ℝ fun q : ι × κ =>
      polyRadialCombination m c (polyRadialExtend (v q.1)) (P q.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : polyDegreePartMap m k c
      (∑ q : ι × κ, g q • fun x => v q.1 x • (⟨P q.2, hPK q.2⟩ :
        blockMonogenicSubmodule (polyBlock m) k)) = 0 := by
    rw [map_sum]
    simp only [map_smul]
    simp only [← polyRadialCombination_extend_eq_polyDegreePartMap]
    exact hg
  have h0 := polyDegreePartMap_injective hm k c (hsum.trans (map_zero _).symm)
  have hx : ∀ x, ∑ b : κ, (∑ a : ι, g (a, b) * v a x) • P b = 0 := by
    intro x
    have := congrArg Subtype.val (congrFun h0 x)
    simp only [Finset.sum_apply, Pi.smul_apply, Submodule.coe_sum, Submodule.coe_smul,
      smul_smul, Pi.zero_apply, ZeroMemClass.coe_zero, Fintype.sum_prod_type] at this
    rw [Finset.sum_comm] at this
    simpa only [Finset.sum_smul] using this
  have hab : ∀ b x, ∑ a : ι, g (a, b) * v a x = 0 := fun b x =>
    (Fintype.linearIndependent_iff.1 hP) _ (hx x) b
  rintro ⟨a, b⟩
  have hv0 : ∑ a : ι, g (a, b) • v a = 0 := by
    funext x
    simpa [Finset.sum_apply, smul_eq_mul] using hab b x
  exact (Fintype.linearIndependent_iff.1 hv) _ hv0 a

omit hm in
/-- `R_v P` is linear in the radial factor `v`. -/
theorem polyRadialCombination_extend_sum {k : Fin N → ℕ} {c : ℕ} {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (v : ι → Nat.antidiagonalTuple N c → ℝ)
    (P : blockMonogenicSubmodule (polyBlock m) k) :
    polyRadialCombination m c (polyRadialExtend (∑ i, a i • v i)) P =
      ∑ i, a i • polyRadialCombination m c (polyRadialExtend (v i)) P := by
  simp only [polyRadialCombination_extend_eq_polyDegreePartMap]
  rw [show (fun x => (∑ i, a i • v i) x • P) = ∑ i, a i • (fun x => v i x • P) from by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, smul_smul],
    map_sum]
  simp only [map_smul]

/-- **Spanning by the products `R_{v_ν} P_ι`**: for bases `(v_ν)` of the radial factors of
codegree `c` and `(P_ι)` of `M⁺_{(k)}`, every element of `W_{|k|+c,(k)}` is a combination of the
`R_{v_ν} P_ι`; its coefficient vectors in each `P_ι` are radial factors, since `∂ₓ` acts on them
through the matrix `D` and the block Fischer decomposition is unique. -/
theorem mem_span_polyRadialCombination {k : Fin N → ℕ} {c : ℕ} {ι κ : Type*} [Fintype ι]
    [Fintype κ] (bR : Module.Basis ι ℝ (polyRadialFactors m k c))
    (bK : Module.Basis κ ℝ (blockMonogenicSubmodule (polyBlock m) k))
    {w : CliffordPolynomial (polyDim m)} (hw : w ∈ polyMonogenicSplitPiece m (∑ j, k j + c) k) :
    w ∈ Submodule.span ℝ (Set.range fun q : ι × κ =>
      polyRadialCombination m c (polyRadialExtend (bR q.1).1) (bK q.2)) := by
  classical
  rw [polyMonogenicSplitPiece_eq_inf_ker] at hw
  obtain ⟨f, hf⟩ := polyDegreePart_le_range k c hw.1
  set α : κ → Nat.antidiagonalTuple N c → ℝ := fun b x => bK.repr (f x) b with hα
  have hf' : f = ∑ b, fun x => α b x • bK b := by
    funext x
    simp only [Finset.sum_apply, hα]
    exact (bK.sum_repr (f x)).symm
  have hw' : w = ∑ b, polyRadialCombination m c (polyRadialExtend (α b)) (bK b) := by
    rw [← hf, hf', map_sum]
    simp only [polyRadialCombination_extend_eq_polyDegreePartMap]
  have hαR : ∀ b, α b ∈ polyRadialFactors m k c := by
    cases c with
    | zero => intro b; rw [polyRadialFactors_zero]; trivial
    | succ c =>
      have hD : polynomialDiracLinearMap w = 0 := hw.2
      rw [hw', map_sum, Finset.sum_congr rfl fun b _ => by
        rw [polynomialDiracLinearMap_apply, polynomialDirac_polyRadialCombination (bK b).2,
          polyRadialCombination_eq_polyDegreePartMap], ← map_sum] at hD
      have h0 := polyDegreePartMap_injective hm k c (hD.trans (map_zero _).symm)
      intro b y hy
      have hy' : y ∈ Nat.antidiagonalTuple N c := by simpa using hy
      have := congrArg bK.repr (congrFun h0 ⟨y, hy'⟩)
      simp only [Finset.sum_apply, Pi.zero_apply, map_zero] at this
      have h2 := congrArg (fun r => r b) this
      simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
        Finsupp.smul_apply, Finset.sum_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finsupp.coe_zero, Pi.zero_apply] at h2
      exact h2
  have hαsum : ∀ b, α b = ∑ ν, bR.repr ⟨α b, hαR b⟩ ν • (bR ν).1 := fun b => by
    have := congrArg Subtype.val (bR.sum_repr ⟨α b, hαR b⟩)
    rw [Submodule.coe_sum] at this
    simp only [Submodule.coe_smul] at this
    exact this.symm
  rw [hw']
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [hαsum b, polyRadialCombination_extend_sum]
  exact Submodule.sum_mem _ fun ν _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(ν, b), rfl⟩)

/-- **The basis of `W_{|k|+c,(k)}` by radial factors** [DSS92, II.4, (4.1)–(4.2), p. 256, and
Lemma 4.3, pp. 256–258, for `N` blocks]: for bases `(v_ν)` of the radial factors of codegree `c`
(`polyRadialFactors`) and `(P_ι)` of `M⁺_{(k)}`, the products
`R_{v_ν} P_ι = ∑_{|x|=c} (v_ν)_x r^{2i(x)} x^{σ(x)} P_ι` form a basis of `W_{|k|+c,(k)}`. -/
def polyRadialFactorBasis (k : Fin N → ℕ) (c : ℕ) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (bR : Module.Basis ι ℝ (polyRadialFactors m k c))
    (bK : Module.Basis κ ℝ (blockMonogenicSubmodule (polyBlock m) k)) :
    Module.Basis (ι × κ) ℝ (polyMonogenicSplitPiece m (∑ j, k j + c) k) :=
  Module.Basis.mk (v := fun q =>
      ⟨polyRadialCombination m c (polyRadialExtend (bR q.1).1) (bK q.2),
        polyRadialCombination_mem_polyMonogenicSplitPiece (bR q.1).2 (bK q.2)⟩)
    (LinearIndependent.of_comp (Submodule.subtype _)
      (linearIndependent_polyRadialCombination hm
        (v := fun ν => (bR ν).1) (linearIndependent_coe_basis bR)
        (P := fun b => (bK b).1) (fun b => (bK b).2) (linearIndependent_coe_basis bK)))
    (by
      rintro ⟨w, hw⟩ -
      obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
        (mem_span_polyRadialCombination hm bR bK hw)
      refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨g, Subtype.ext ?_⟩
      rw [Submodule.coe_sum]
      simpa only [Submodule.coe_smul] using hg)

/-- The basis vector `(ν, ι)` of `polyRadialFactorBasis` is `R_{v_ν} P_ι`. -/
theorem polyRadialFactorBasis_apply (k : Fin N → ℕ) (c : ℕ) {ι κ : Type*} [Fintype ι]
    [Fintype κ] (bR : Module.Basis ι ℝ (polyRadialFactors m k c))
    (bK : Module.Basis κ ℝ (blockMonogenicSubmodule (polyBlock m) k)) (q : ι × κ) :
    (polyRadialFactorBasis hm k c bR bK q : CliffordPolynomial (polyDim m)) =
      polyRadialCombination m c (polyRadialExtend (bR q.1).1) (bK q.2) := by
  rw [polyRadialFactorBasis, Module.Basis.mk_apply]

omit hm in
/-- **The number of radial factors**:
`dim R_c · dim M⁺_{(k)} = ((N − 1) multichoose c) dim M⁺_{(k)}` for the blocks `ℝ^{a_j+1}`;
so `dim R_c = (N − 1) multichoose c` whenever `M⁺_{(k)} ≠ 0`, the number of monomials of degree
`c` in `N − 1` variables. -/
theorem finrank_polyRadialFactors_mul {N : ℕ} (hN : 0 < N) (a k : Fin N → ℕ) (c : ℕ) :
    Module.finrank ℝ (polyRadialFactors (fun j => a j + 1) k c) *
        Module.finrank ℝ (polySepMonogenicSubmodule (fun j => a j + 1) k) =
      (N - 1).multichoose c *
        Module.finrank ℝ (polySepMonogenicSubmodule (fun j => a j + 1) k) := by
  have hm : ∀ j, 0 < (fun j => a j + 1) j := fun j => Nat.succ_pos _
  have := finiteDimensional_blockMonogenicSubmodule hm hN k
  have : Module.Free ℝ (blockMonogenicSubmodule (polyBlock fun j => a j + 1) k) :=
    Module.Free.of_divisionRing ℝ (blockMonogenicSubmodule (polyBlock fun j => a j + 1) k)
  have hb := Module.finrank_eq_card_basis (polyRadialFactorBasis hm k c
    (Module.finBasis ℝ (polyRadialFactors (fun j => a j + 1) k c))
    (Module.finBasis ℝ (blockMonogenicSubmodule (polyBlock fun j => a j + 1) k)))
  rw [finrank_polyMonogenicSplitPiece hN a (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    blockMonogenicSubmodule_polyBlock] at hb
  exact hb.symm

end Basis

end CliffordAnalysis

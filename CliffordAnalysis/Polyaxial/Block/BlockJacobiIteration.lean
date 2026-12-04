/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockJacobiRadialFactor

/-!
# Iterating the two-block Jacobi factors along `ℝ^m = ℝ^{m₀} × ℝ^{m − m₀}`

[DSS92, II.4, (4.1)–(4.2), p. 256, Lemmas 4.3–4.4, pp. 256–260]: the radial factors of `N + 1`
blocks may be built from those of fewer blocks by splitting off the first block and applying the
two-block Jacobi factor of `Spherical/Polyaxial/SeparatelyMonogenicBasis.lean` to the first block and the
rest. This file proves the iteration step at the level of the spaces `W_{s,(k)}`.

* `blockPosition_mem_polyaxialDegreeSpace`, `polynomialPosition_mem_polyaxialDegreeSpace` —
  `x_j` and `x` preserve the spherical degree `(k)` (they commute with `Π_{(k)}`).
* `polyPositionSign`, `polyRadialIndex_update_succ_even`, `polyRadialIndex_update_succ_odd`,
  `blockPosition_polyaxialFischerPiece_polyRadialIndex` — `x_j` takes the piece of degrees `x`
  to `±` the piece of degrees `x + e_j`, for any `P`.
* `polySplitFirst`, `polySplitSecond`, `polySplit_disjoint`, `polySplit_union`,
  `polySplitFirst_eq` — the splitting `ℝ^{m₀} × ℝ^{m − m₀}` of the coordinates;
  `blockPosition_polySplitFirst_mem`, `blockPosition_polySplitSecond_mem`,
  `jacobiFactor_polySplit_mem` — `x_S`, `x_T` and the two-block Jacobi factor preserve the
  spherical degree `(k)`.
* `blockDirac_polySplitFirst_polyRadialCombination`,
  `blockEuler_polySplitFirst_polyRadialCombination`,
  `polyRadialCombination_mem_separatelyMonogenic` — for a radial factor `v` of codegree `t`
  supported on the degrees with `x₀ = 0` and `P ∈ M⁺_{(k)}`, `R_v P` is separately monogenic of
  degree `(k₀, |k'| + t)` for the first block and the rest.
* `jacobiFactor_polyRadialCombination_mem` — **the iteration lemma**: the two-block Jacobi factor
  `S_{s,k₀,|k'|+t}` of such an `R_v P` lies in `W_{s,(k)}`, `s = k₀ + |k'| + t + c`.

## Deviations from the source

The source iterates the two-block splitting implicitly ("by recurrence", p. 254). The step is
proved here for the spaces. `blockPosition_polyaxialFischerPiece_polyRadialIndex` is the
ingredient for writing the iterated factor `S(R_v P)` as a radial combination `R_w P`; that
expansion and the membership of `w` in `polyRadialFactors` are `Polyaxial/Block/BlockRadialCompat.lean`,
and the resulting basis of the radial factors of `N` blocks
(`∑_{t ≤ c} (N − 2) multichoose t = (N − 1) multichoose c` members) is
`Polyaxial/Block/BlockIteratedRadialBasis.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

open ClassicalAnalysis

namespace CliffordAnalysis

section Closure

variable {N : ℕ} {m : Fin N → ℕ} (hm : ∀ j, 0 < m j)
include hm

/-- `x_j` preserves the polynomials of spherical degree `(k)`: it commutes with `Π_{(k)}`. -/
theorem blockPosition_mem_polyaxialDegreeSpace {k : Fin N → ℕ} (j : Fin N)
    {f : CliffordPolynomial (polyDim m)} (hf : f ∈ polyaxialDegreeSpace (polyBlock m) k) :
    blockPosition (polyBlock m j) f ∈ polyaxialDegreeSpace (polyBlock m) k := by
  have hP : polyaxialProjection (polyBlock m) k f = f := by
    rw [polyaxialProjection_of_mem_degreeSpace (polyBlock_disjoint m) (polyBlock_nonempty hm)
      k k hf]
    simp
  rw [← hP, ← polyaxialProjection_blockPosition (polyBlock_disjoint m) (polyBlock_nonempty hm)]
  exact polyaxialProjection_mem (polyBlock_disjoint m) (polyBlock_nonempty hm) k _

/-- `x = ∑ⱼ x_j` preserves the polynomials of spherical degree `(k)`. -/
theorem polynomialPosition_mem_polyaxialDegreeSpace {k : Fin N → ℕ}
    {f : CliffordPolynomial (polyDim m)} (hf : f ∈ polyaxialDegreeSpace (polyBlock m) k) :
    polynomialPosition f ∈ polyaxialDegreeSpace (polyBlock m) k := by
  rw [polynomialPosition_eq_sum_blockPosition (polyBlock m) (polyBlock_disjoint m)
    polyBlock_cover]
  exact Submodule.sum_mem _ fun j _ => blockPosition_mem_polyaxialDegreeSpace hm j hf

end Closure

section Position

variable {n N : ℕ}

/-- The sign of `x_j` on the piece of degrees `x`: `(−1)^{σ_1 + ⋯ + σ_{j−1}}` for `x_j` even and
its negative for `x_j` odd ([DSS92, II.2.3.4, p. 239]). -/
def polyPositionSign (x : Fin N → ℕ) (j : Fin N) : ℝ :=
  if x j % 2 = 0 then (-1 : ℝ) ^ blockSignExponent (polyRadialIndex x).2 j
  else -((-1 : ℝ) ^ blockSignExponent (polyRadialIndex x).2 j)

/-- Raising an even degree `x_j`: `σ_j` rises, `i` stays. -/
theorem polyRadialIndex_update_succ_even (x : Fin N → ℕ) (j : Fin N) (hx : x j % 2 = 0) :
    polyRadialIndex (Function.update x j (x j + 1)) =
      ((polyRadialIndex x).1, Function.update (polyRadialIndex x).2 j true) := by
  refine Prod.ext (Finsupp.ext fun t => ?_) (funext fun t => ?_)
  · by_cases ht : t = j
    · subst ht
      simp only [polyRadialIndex, Finsupp.coe_equivFunOnFinite_symm, Function.update_self]
      omega
    · simp [polyRadialIndex, Function.update_of_ne ht]
  · by_cases ht : t = j
    · subst ht
      simp only [polyRadialIndex, Function.update_self, decide_eq_true_iff]
      omega
    · simp [polyRadialIndex, Function.update_of_ne ht]

/-- Raising an odd degree `x_j`: `i_j` rises by one, `σ_j` drops. -/
theorem polyRadialIndex_update_succ_odd (x : Fin N → ℕ) (j : Fin N) (hx : x j % 2 = 1) :
    polyRadialIndex (Function.update x j (x j + 1)) =
      ((polyRadialIndex x).1 + Finsupp.single j 1,
        Function.update (polyRadialIndex x).2 j false) := by
  refine Prod.ext (Finsupp.ext fun t => ?_) (funext fun t => ?_)
  · by_cases ht : t = j
    · subst ht
      simp only [polyRadialIndex, Finsupp.coe_equivFunOnFinite_symm, Function.update_self,
        Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
      omega
    · simp [polyRadialIndex, Function.update_of_ne ht, Ne.symm ht]
  · by_cases ht : t = j
    · subst ht
      simp only [polyRadialIndex, Function.update_self, decide_eq_false_iff_not]
      omega
    · simp [polyRadialIndex, Function.update_of_ne ht]

/-- **`x_j` on a piece, in degrees**: `x_j (r^{2i(x)} x^{σ(x)} P) = ε(x, j) r^{2i(x+e_j)}
x^{σ(x+e_j)} P`, the piece of degrees `x + e_j`, for any `P` ([DSS92, II.2.3.4, p. 239]). -/
theorem blockPosition_polyaxialFischerPiece_polyRadialIndex (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (x : Fin N → ℕ) (j : Fin N)
    (P : CliffordPolynomial n) :
    blockPosition (M j) (polyaxialFischerPiece M (polyRadialIndex x).1 (polyRadialIndex x).2 P) =
      polyPositionSign x j • polyaxialFischerPiece M
        (polyRadialIndex (Function.update x j (x j + 1))).1
        (polyRadialIndex (Function.update x j (x j + 1))).2 P := by
  rw [polyaxialFischerPiece_apply, ← polynomialScalarMul_blockPosition]
  rcases Nat.mod_two_eq_zero_or_one (x j) with hx | hx
  · have hσ : (polyRadialIndex x).2 j = false := by simp [polyRadialIndex, hx]
    rw [blockPosition_blockPositionMonomial_of_false M hdisj hσ, LinearMap.map_smul_of_tower,
      polyRadialIndex_update_succ_even x j hx, polyaxialFischerPiece_apply]
    simp only [polyPositionSign, hx, ↓reduceIte]
  · have hσ : (polyRadialIndex x).2 j = true := by simp [polyRadialIndex, hx]
    rw [blockPosition_blockPositionMonomial_of_true M hdisj hσ, LinearMap.map_smul_of_tower,
      polyRadialIndex_update_succ_odd x j hx, polyaxialFischerPiece_apply,
      ← polynomialScalarMul_mul]
    have hrad : blockRadial M (MvPolynomial.monomial (polyRadialIndex x).1 1) *
        blockRadiusSq (M j) = blockRadial M (MvPolynomial.monomial
          ((polyRadialIndex x).1 + Finsupp.single j 1) 1) := by
      rw [blockRadial_monomial, blockRadial_monomial]
      simp only [Finsupp.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single j (fun t _ ht => by simp [Ne.symm ht])
        (by simp)]
      simp
    rw [hrad]
    simp only [polyPositionSign, hx, one_ne_zero, ↓reduceIte]

end Position

section TwoSplit

variable {N : ℕ}

/-- The first block `ℝ^{m₀}` of `ℝ^m = ℝ^{m₀} × ℝ^{m − m₀}`, as coordinates of `ℝ^m`. -/
abbrev polySplitFirst (m : Fin (N + 1) → ℕ) : Finset (Fin (polyDim m)) :=
  firstBlock (m 0) (polyDim fun j => m j.succ)

/-- The rest `ℝ^{m − m₀}` of `ℝ^m = ℝ^{m₀} × ℝ^{m − m₀}`, as coordinates of `ℝ^m`. -/
abbrev polySplitSecond (m : Fin (N + 1) → ℕ) : Finset (Fin (polyDim m)) :=
  secondBlock (m 0) (polyDim fun j => m j.succ)

theorem polySplit_disjoint (m : Fin (N + 1) → ℕ) :
    Disjoint (polySplitFirst m) (polySplitSecond m) :=
  firstBlock_disjoint_secondBlock

theorem polySplit_union (m : Fin (N + 1) → ℕ) :
    polySplitFirst m ∪ polySplitSecond m = Finset.univ :=
  firstBlock_union_secondBlock

theorem polySplitFirst_eq (m : Fin (N + 1) → ℕ) : polySplitFirst m = polyBlock m 0 := rfl

variable {m : Fin (N + 1) → ℕ} (hm : ∀ j, 0 < m j)
include hm

/-- `x_S` for the first block preserves the polynomials of spherical degree `(k)`. -/
theorem blockPosition_polySplitFirst_mem {k : Fin (N + 1) → ℕ}
    {f : CliffordPolynomial (polyDim m)} (hf : f ∈ polyaxialDegreeSpace (polyBlock m) k) :
    blockPosition (polySplitFirst m) f ∈ polyaxialDegreeSpace (polyBlock m) k :=
  blockPosition_mem_polyaxialDegreeSpace hm 0 hf

/-- `x_T` for the rest preserves the polynomials of spherical degree `(k)`. -/
theorem blockPosition_polySplitSecond_mem {k : Fin (N + 1) → ℕ}
    {f : CliffordPolynomial (polyDim m)} (hf : f ∈ polyaxialDegreeSpace (polyBlock m) k) :
    blockPosition (polySplitSecond m) f ∈ polyaxialDegreeSpace (polyBlock m) k := by
  have h : blockPosition (polySplitSecond m) f =
      polynomialPosition f - blockPosition (polySplitFirst m) f := by
    rw [← blockPosition_univ, ← polySplit_union, blockPosition, blockPosition,
      blockPosition, LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.sum_apply,
      Finset.sum_union (polySplit_disjoint m)]
    abel
  rw [h]
  exact Submodule.sub_mem _ (polynomialPosition_mem_polyaxialDegreeSpace hm hf)
    (blockPosition_polySplitFirst_mem hm hf)

/-- **The two-block Jacobi factor preserves the spherical degree `(k)`**: `S_{s,k₀,l}` for the
splitting `ℝ^{m₀} × ℝ^{m − m₀}` is built from `x_S`, `x_T`, `r_S²`, `r_T²`. -/
theorem jacobiFactor_polySplit_mem {k : Fin (N + 1) → ℕ} (s k₀ l : ℕ)
    {f : CliffordPolynomial (polyDim m)} (hf : f ∈ polyaxialDegreeSpace (polyBlock m) k) :
    jacobiFactor (polySplitFirst m) (polySplitSecond m) s k₀ l f ∈
      polyaxialDegreeSpace (polyBlock m) k := by
  set D := polyaxialDegreeSpace (polyBlock m) k
  have hS : ∀ g ∈ D, blockPosition (polySplitFirst m) g ∈ D := fun g hg =>
    blockPosition_polySplitFirst_mem hm hg
  have hT : ∀ g ∈ D, blockPosition (polySplitSecond m) g ∈ D := fun g hg =>
    blockPosition_polySplitSecond_mem hm hg
  have hRS : ∀ i, ∀ g ∈ D, (blockRadiusSqMap (polySplitFirst m) ^ i) g ∈ D := by
    intro i
    induction i with
    | zero => intro g hg; simpa using hg
    | succ i ih =>
      intro g hg
      rw [pow_succ, mul_apply_eq_comp, blockRadiusSqMap_apply]
      exact ih _ (Submodule.neg_mem _ (hS _ (hS _ hg)))
  have hRT : ∀ j, ∀ g ∈ D, (blockRadiusSqMap (polySplitSecond m) ^ j) g ∈ D := by
    intro j
    induction j with
    | zero => intro g hg; simpa using hg
    | succ j ih =>
      intro g hg
      rw [pow_succ, mul_apply_eq_comp, blockRadiusSqMap_apply]
      exact ih _ (Submodule.neg_mem _ (hT _ (hT _ hg)))
  have hJ : ∀ (M : ℕ) (α β : ℝ), jacobiHomogeneousMul (polySplitFirst m) (polySplitSecond m)
      M α β f ∈ D := fun M α β =>
    Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (hRS _ _ (hRT _ _ hf))
  unfold jacobiFactor
  split_ifs
  · exact hf
  · exact Submodule.sub_mem _ (hJ _ _ _) (hS _ (hT _ (hJ _ _ _)))
  · exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hT _ (hJ _ _ _)))
      (Submodule.smul_mem _ _ (hS _ (hJ _ _ _)))

omit hm in
/-- `∂_{x₀}` kills `R_v P` when `v` lives on the degrees with `x₀ = 0`. -/
theorem blockDirac_polySplitFirst_polyRadialCombination {k : Fin (N + 1) → ℕ} {t : ℕ}
    {v : Nat.antidiagonalTuple (N + 1) t → ℝ} (hv0 : ∀ x : Nat.antidiagonalTuple (N + 1) t,
      x.1 0 ≠ 0 → v x = 0) (P : blockMonogenicSubmodule (polyBlock m) k) :
    blockDirac (polySplitFirst m) (polyRadialCombination m t (polyRadialExtend v) P) = 0 := by
  rw [polySplitFirst_eq, polyRadialCombination, map_sum]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [map_smul, blockDirac_polyaxialFischerPiece_polyRadialIndex (polyBlock m)
    (polyBlock_disjoint m) k (fun j => (P.2 j).1) (fun j => (P.2 j).2)]
  by_cases h0 : x 0 = 0
  · simp [polyDiracCoeff, h0]
  · simp [polyRadialExtend, hx, hv0 ⟨x, hx⟩ h0]

omit hm in
/-- `E_{x₀}` is `k₀` on `R_v P` when `v` lives on the degrees with `x₀ = 0`. -/
theorem blockEuler_polySplitFirst_polyRadialCombination {k : Fin (N + 1) → ℕ} {t : ℕ}
    {v : Nat.antidiagonalTuple (N + 1) t → ℝ} (hv0 : ∀ x : Nat.antidiagonalTuple (N + 1) t,
      x.1 0 ≠ 0 → v x = 0) (P : blockMonogenicSubmodule (polyBlock m) k) :
    blockEuler (polySplitFirst m) (polyRadialCombination m t (polyRadialExtend v) P) =
      (k 0 : ℝ) • polyRadialCombination m t (polyRadialExtend v) P := by
  rw [polySplitFirst_eq, polyRadialCombination, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [map_smul, blockEuler_polyaxialFischerPiece (polyBlock_disjoint m) k (fun j => (P.2 j).2)]
  by_cases h0 : x 0 = 0
  · have hd := polyRadialIndex_degree x 0
    rw [h0] at hd
    rw [show 2 * (polyRadialIndex x).1 0 + ((polyRadialIndex x).2 0).toNat + k 0 = k 0 by omega,
      smul_comm]
  · simp [polyRadialExtend, hx, hv0 ⟨x, hx⟩ h0]

omit hm in
/-- **`R_v P` is separately monogenic for the splitting `ℝ^{m₀} × ℝ^{m − m₀}`** when `v` is a
radial factor living on the degrees with `x₀ = 0`: monogenic and of degree `k₀` in `x₀`, and
monogenic and of degree `|k'| + t` in the rest. -/
theorem polyRadialCombination_mem_separatelyMonogenic {k : Fin (N + 1) → ℕ} {t : ℕ}
    {v : Nat.antidiagonalTuple (N + 1) t → ℝ} (hv : v ∈ polyRadialFactors m k t)
    (hv0 : ∀ x : Nat.antidiagonalTuple (N + 1) t, x.1 0 ≠ 0 → v x = 0)
    (P : blockMonogenicSubmodule (polyBlock m) k) :
    polyRadialCombination m t (polyRadialExtend v) P ∈ separatelyMonogenicSubmodule
      (polySplitFirst m) (polySplitSecond m) (k 0) (∑ j : Fin N, k j.succ + t) := by
  have hW := polyRadialCombination_mem_polyMonogenicSplitPiece hv P
  obtain ⟨hhom, hmono⟩ := (mem_homogeneousMonogenicSubmodule _).1 hW.1
  have hD0 := blockDirac_polySplitFirst_polyRadialCombination hv0 P
  have hE0 := blockEuler_polySplitFirst_polyRadialCombination hv0 P
  have hDt := polynomialDirac_eq_blockDirac_add (polySplit_disjoint m) (polySplit_union m)
    (polyRadialCombination m t (polyRadialExtend v) P)
  have hEt := polynomialEuler_eq_blockEuler_add (polySplit_disjoint m) (polySplit_union m)
    (polyRadialCombination m t (polyRadialExtend v) P)
  rw [polynomialEuler_eq_nsmul_of_mem_homogeneous hhom, hE0, Fin.sum_univ_succ] at hEt
  rw [show polynomialDirac _ = 0 from hmono, hD0, zero_add] at hDt
  rw [mem_separatelyMonogenicSubmodule]
  refine ⟨hD0, hDt.symm, hE0, ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℝ] at hEt
  have : blockEuler (polySplitSecond m) (polyRadialCombination m t (polyRadialExtend v) P) =
      ((k 0 + ∑ j : Fin N, k j.succ + t : ℕ) : ℝ) •
          polyRadialCombination m t (polyRadialExtend v) P -
        (k 0 : ℝ) • polyRadialCombination m t (polyRadialExtend v) P := by
    rw [hEt]; abel
  rw [this]
  push_cast
  module

/-- **The iteration lemma** [DSS92, II.4, (4.1)–(4.2), p. 256, iterated along
`ℝ^m = ℝ^{m₀} × ℝ^{m − m₀}`]: for a radial factor `v` of codegree `t` living on the degrees with
`x₀ = 0` and `P ∈ M⁺_{(k)}`, the two-block Jacobi factor `S_{s,k₀,|k'|+t}` of `R_v P` for the
splitting into the first block and the rest lies in `W_{s,(k)}`, `s = k₀ + |k'| + t + c`. -/
theorem jacobiFactor_polyRadialCombination_mem {k : Fin (N + 1) → ℕ} {t : ℕ}
    {v : Nat.antidiagonalTuple (N + 1) t → ℝ} (hv : v ∈ polyRadialFactors m k t)
    (hv0 : ∀ x : Nat.antidiagonalTuple (N + 1) t, x.1 0 ≠ 0 → v x = 0)
    (P : blockMonogenicSubmodule (polyBlock m) k) (c : ℕ) :
    jacobiFactor (polySplitFirst m) (polySplitSecond m) (k 0 + (∑ j : Fin N, k j.succ + t) + c)
        (k 0) (∑ j : Fin N, k j.succ + t) (polyRadialCombination m t (polyRadialExtend v) P) ∈
      polyMonogenicSplitPiece m (k 0 + (∑ j : Fin N, k j.succ + t) + c) k :=
  ⟨jacobiFactor_mem (polySplit_disjoint m) (polySplit_union m)
      (polyRadialCombination_mem_separatelyMonogenic hv hv0 P) (Nat.le_add_right _ _),
    jacobiFactor_polySplit_mem hm _ _ _
      (polyRadialCombination_mem_polyMonogenicSplitPiece hv P).2⟩

end TwoSplit

end CliffordAnalysis

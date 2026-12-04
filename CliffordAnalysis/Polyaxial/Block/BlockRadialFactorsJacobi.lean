/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockRadialFactors
public import CliffordAnalysis.Polyaxial.Block.BlockSplittingJacobi

/-!
# The number of radial factors, and the Jacobi factors as radial combinations

[DSS92, II.4, (4.1), p. 256, Lemmas 4.3–4.4, pp. 256–260]: `finrank_polySepMonogenicSubmodule_pos`
(`M⁺_{(k)} ≠ 0` when every block of dimension one has degree `0`), `finrank_polyRadialFactors`
(`dim R_c = (N − 1) multichoose c`), `restrict_mem_polyRadialFactors` (a monogenic radial
combination `R_u P`, `P ≠ 0`, has a radial factor as coefficients), and, for two blocks, the
pieces `x_S^{e₁} x_T^{e₂} r_S^{2i} r_T^{2j} f` as pieces of degrees `(2i + e₁, 2j + e₂)`
(`sepPiece_eq_polyaxialFischerPiece` and its four instances).

## Deviations from the source

The proviso on blocks of dimension one is needed: such a block has no nonzero monogenics of
positive degree. Not here: the Jacobi factor `S_{s,k,l}` written as a radial combination `R_v`
with `v` a nonzero radial factor.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

open ClassicalAnalysis

namespace CliffordAnalysis

section Count

variable {N : ℕ}

/-- **`M⁺_{(k)} ≠ 0`** when every block of dimension one has degree `0`: `dim M⁺_{(k)} =
∏ⱼ 2^{a_j+1} C(a_j + k_j − 1, k_j) > 0`. -/
theorem finrank_polySepMonogenicSubmodule_pos (a k : Fin N → ℕ)
    (h : ∀ j, 0 < a j ∨ k j = 0) :
    0 < Module.finrank ℝ (polySepMonogenicSubmodule (fun j => a j + 1) k) := by
  rw [finrank_polySepMonogenicSubmodule]
  refine Finset.prod_pos fun j _ => ?_
  rw [finrank_homogeneousMonogenic_closedForm (Nat.succ_pos _)]
  refine Nat.mul_pos (by positivity) (Nat.choose_pos ?_)
  rcases h j with h | h <;> omega

/-- **The number of radial factors** [DSS92, II.4, (4.1), p. 256, for `N` blocks]: the radial
factors of codegree `c` for `M⁺_{(k)}` form a space of dimension `(N − 1) multichoose c`, the
number of monomials of degree `c` in `N − 1` variables, when every block of dimension one has
degree `0`. -/
theorem finrank_polyRadialFactors (hN : 0 < N) (a k : Fin N → ℕ) (c : ℕ)
    (h : ∀ j, 0 < a j ∨ k j = 0) :
    Module.finrank ℝ (polyRadialFactors (fun j => a j + 1) k c) = (N - 1).multichoose c :=
  Nat.eq_of_mul_eq_mul_right (finrank_polySepMonogenicSubmodule_pos a k h)
    (finrank_polyRadialFactors_mul hN a k c)

end Count

section Monogenic

variable {N : ℕ} {m : Fin N → ℕ}

/-- Two coefficient functions agreeing on the degrees `|x| = c + 1` have the same image under
`D` on the degrees `|y| = c`. -/
theorem polyRadialDirac_congr (k : Fin N → ℕ) {c : ℕ} {u w : (Fin N → ℕ) → ℝ}
    (h : ∀ x ∈ Nat.antidiagonalTuple N (c + 1), u x = w x) {y : Fin N → ℕ}
    (hy : y ∈ Nat.antidiagonalTuple N c) : polyRadialDirac m k u y = polyRadialDirac m k w y := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h]
  rw [Nat.mem_antidiagonalTuple] at hy ⊢
  have := sum_update_add y j (y j + 1)
  omega

/-- The radial combination only sees the coefficients on the degrees `|x| = c`. -/
theorem polyRadialCombination_extend_restrict (c : ℕ) (u : (Fin N → ℕ) → ℝ)
    (P : CliffordPolynomial (polyDim m)) :
    polyRadialCombination m c (polyRadialExtend fun x : Nat.antidiagonalTuple N c => u x.1) P =
      polyRadialCombination m c u P := by
  refine Finset.sum_congr rfl fun x hx => ?_
  simp [polyRadialExtend, hx]

/-- **A monogenic radial combination has a radial factor as coefficients**: if `P ∈ M⁺_{(k)}`,
`P ≠ 0`, and `∂ₓ(R_u P) = 0`, then the coefficients of `u` on `|x| = c` are a radial factor;
`∂ₓ(R_u P) = R_{Du} P` and the block Fischer decomposition is unique. -/
theorem restrict_mem_polyRadialFactors (hm : ∀ j, 0 < m j) {k : Fin N → ℕ} {c : ℕ}
    {u : (Fin N → ℕ) → ℝ} {P : CliffordPolynomial (polyDim m)}
    (hP : P ∈ blockMonogenicSubmodule (polyBlock m) k) (hP0 : P ≠ 0)
    (hD : polynomialDirac (polyRadialCombination m c u P) = 0) :
    (fun x : Nat.antidiagonalTuple N c => u x.1) ∈ polyRadialFactors m k c := by
  cases c with
  | zero => rw [polyRadialFactors_zero]; trivial
  | succ c =>
    rw [polynomialDirac_polyRadialCombination hP,
      polyRadialCombination_eq_polyDegreePartMap (P := ⟨P, hP⟩)] at hD
    have h0 := polyDegreePartMap_injective hm k c (hD.trans (map_zero _).symm)
    intro y hy
    have hy' : y ∈ Nat.antidiagonalTuple N c := by simpa using hy
    have h1 := congrArg Subtype.val (congrFun h0 ⟨y, hy'⟩)
    simp only [Submodule.coe_smul, Pi.zero_apply, ZeroMemClass.coe_zero] at h1
    rw [polyRadialDirac_congr k (u := polyRadialExtend _) (w := u)
      (fun x hx => by simp [polyRadialExtend, hx]) hy']
    exact (smul_eq_zero.1 h1).resolve_right hP0

end Monogenic


section Jacobi

variable {N : ℕ} {m : Fin N → ℕ}

/-- The coefficient vector `δ_y` of the single degree `y`. -/
def polyRadialDelta (y : Fin N → ℕ) : (Fin N → ℕ) → ℝ := fun x => if x = y then 1 else 0

/-- `R_{∑ w_q δ_{y_q}} P = ∑ w_q (piece of degrees y_q) P` for degrees `|y_q| = c`. -/
theorem polyRadialCombination_sum_delta (c : ℕ) {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (y : ι → Fin N → ℕ) (hy : ∀ q ∈ s, y q ∈ Nat.antidiagonalTuple N c)
    (P : CliffordPolynomial (polyDim m)) :
    polyRadialCombination m c (∑ q ∈ s, w q • polyRadialDelta (y q)) P =
      ∑ q ∈ s, w q • polyaxialFischerPiece (polyBlock m) (polyRadialIndex (y q)).1
        (polyRadialIndex (y q)).2 P := by
  classical
  simp only [polyRadialCombination, Finset.sum_apply, Pi.smul_apply, polyRadialDelta,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq', hy q hq, ↓reduceIte]

/-- The degrees of the piece `x_S^{e₁} x_T^{e₂} r_S^{2i} r_T^{2j}`. -/
theorem polyRadialIndex_two (i j : ℕ) (e₁ e₂ : Bool) :
    polyRadialIndex (![2 * i + e₁.toNat, 2 * j + e₂.toNat] : Fin 2 → ℕ) =
      (Finsupp.single 0 i + Finsupp.single 1 j, ![e₁, e₂]) := by
  refine Prod.ext (Finsupp.ext fun t => ?_) (funext fun t => ?_)
  · fin_cases t <;> cases e₁ <;> cases e₂ <;> simp [polyRadialIndex] <;> omega
  · fin_cases t <;> cases e₁ <;> cases e₂ <;> simp [polyRadialIndex]

/-- `x_S^{e₁} x_T^{e₂} r_S^{2i} r_T^{2j} f` is the piece of degrees `(2i + e₁, 2j + e₂)`. -/
theorem sepPiece_eq_polyaxialFischerPiece (a b i j : ℕ) (e₁ e₂ : Bool)
    (f : CliffordPolynomial ((a + 1) + (b + 1))) :
    sepPiece (a + 1) (b + 1) i j e₁ e₂ f =
      polyaxialFischerPiece (polyBlock fun j => ![a, b] j + 1)
        (polyRadialIndex (![2 * i + e₁.toNat, 2 * j + e₂.toNat] : Fin 2 → ℕ)).1
        (polyRadialIndex (![2 * i + e₁.toNat, 2 * j + e₂.toNat] : Fin 2 → ℕ)).2 f := by
  rw [polyRadialIndex_two, polyBlock_two_eq_twoBlocks]
  rfl

/-- `R_{u + w} P = R_u P + R_w P`. -/
theorem polyRadialCombination_add (c : ℕ) (u w : (Fin N → ℕ) → ℝ)
    (P : CliffordPolynomial (polyDim m)) :
    polyRadialCombination m c (u + w) P =
      polyRadialCombination m c u P + polyRadialCombination m c w P := by
  simp only [polyRadialCombination, Pi.add_apply, add_smul, Finset.sum_add_distrib]

variable (a b : ℕ)

/-- `r_S^{2i} r_T^{2j} f` is the piece of degrees `(2i, 2j)`. -/
theorem radialMonomial_eq_piece (i j : ℕ) (f : CliffordPolynomial ((a + 1) + (b + 1))) :
    radialMonomial (firstBlock (a + 1) (b + 1)) (secondBlock (a + 1) (b + 1)) i j f =
      polyaxialFischerPiece (polyBlock fun j => ![a, b] j + 1)
        (polyRadialIndex (![2 * i, 2 * j] : Fin 2 → ℕ)).1
        (polyRadialIndex (![2 * i, 2 * j] : Fin 2 → ℕ)).2 f := by
  simpa [sepPiece_ff] using sepPiece_eq_polyaxialFischerPiece a b i j false false f

/-- `x_S x_T r_S^{2i} r_T^{2j} f` is the piece of degrees `(2i + 1, 2j + 1)`. -/
theorem blockPosition_blockPosition_radialMonomial_eq_piece (i j : ℕ)
    (f : CliffordPolynomial ((a + 1) + (b + 1))) :
    blockPosition (firstBlock (a + 1) (b + 1)) (blockPosition (secondBlock (a + 1) (b + 1))
      (radialMonomial (firstBlock (a + 1) (b + 1)) (secondBlock (a + 1) (b + 1)) i j f)) =
      polyaxialFischerPiece (polyBlock fun j => ![a, b] j + 1)
        (polyRadialIndex (![2 * i + 1, 2 * j + 1] : Fin 2 → ℕ)).1
        (polyRadialIndex (![2 * i + 1, 2 * j + 1] : Fin 2 → ℕ)).2 f := by
  simpa [sepPiece_tt] using sepPiece_eq_polyaxialFischerPiece a b i j true true f

/-- `x_T r_S^{2i} r_T^{2j} f` is the piece of degrees `(2i, 2j + 1)`. -/
theorem blockPosition_second_radialMonomial_eq_piece (i j : ℕ)
    (f : CliffordPolynomial ((a + 1) + (b + 1))) :
    blockPosition (secondBlock (a + 1) (b + 1))
      (radialMonomial (firstBlock (a + 1) (b + 1)) (secondBlock (a + 1) (b + 1)) i j f) =
      polyaxialFischerPiece (polyBlock fun j => ![a, b] j + 1)
        (polyRadialIndex (![2 * i, 2 * j + 1] : Fin 2 → ℕ)).1
        (polyRadialIndex (![2 * i, 2 * j + 1] : Fin 2 → ℕ)).2 f := by
  simpa [sepPiece_ft] using sepPiece_eq_polyaxialFischerPiece a b i j false true f

/-- `x_S r_S^{2i} r_T^{2j} f` is the piece of degrees `(2i + 1, 2j)`. -/
theorem blockPosition_first_radialMonomial_eq_piece (i j : ℕ)
    (f : CliffordPolynomial ((a + 1) + (b + 1))) :
    blockPosition (firstBlock (a + 1) (b + 1))
      (radialMonomial (firstBlock (a + 1) (b + 1)) (secondBlock (a + 1) (b + 1)) i j f) =
      polyaxialFischerPiece (polyBlock fun j => ![a, b] j + 1)
        (polyRadialIndex (![2 * i + 1, 2 * j] : Fin 2 → ℕ)).1
        (polyRadialIndex (![2 * i + 1, 2 * j] : Fin 2 → ℕ)).2 f := by
  simpa [sepPiece_tf] using sepPiece_eq_polyaxialFischerPiece a b i j true false f

end Jacobi

end CliffordAnalysis

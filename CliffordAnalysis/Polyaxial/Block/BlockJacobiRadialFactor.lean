/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockRadialFactorsJacobi

/-!
# Two blocks: the Jacobi factors as radial factors

[DSS92, II.4, Lemma 4.4, p. 260 (corrected in `Polynomial/SeparatelyMonogenicJacobi.lean`), and
(4.1), p. 256]: the factor `S_{s,k,l}` of Theorem 4.5 multiplies `f ∈ M⁺_{(k,l)}` by a radial
polynomial in `x₁`, `x₂`. `Polyaxial/Block/BlockRadialFactors.lean` describes the radial factors of
`N` blocks as the kernel of the coefficient matrix `D` of `∂ₓ` (`polyRadialFactors`). This file
writes `S_{s,k,l}` as `R_v` for an explicit coefficient vector `v` and shows that `v` is a
nonzero element of that kernel.

* `polyRadialCombination_sub`, `polyRadialCombination_smul` — `R_v` is linear in `v`.
* `jacobiRadialVec N α β d`, `polyRadialCombination_jacobiRadialVec` — the coefficients
  `(N + α choose i)(N + β choose j)(−1)^j` of the homogeneous Jacobi operator, placed at the
  degrees `d(i, j)`.
* `jacobiEvenVec`, `jacobiOddVec`, `jacobiFactorEven_eq_polyRadialCombination`,
  `jacobiFactorOdd_eq_polyRadialCombination` — Lemma 4.4 (i) and (ii) as radial combinations.
* `jacobiRadialFactorVec`, `jacobiFactor_eq_polyRadialCombination` — `S_{k+l+c,k,l} = R_v`.
* `jacobiRadialFactor_mem` — **the Jacobi coefficients are a nonzero radial factor**: their
  restriction to the degrees `|x| = c` lies in `polyRadialFactors`, is nonzero, and
  `S_{k+l+c,k,l} = R_v`.

## Deviations from the source

The blocks are `ℝ^{a+1}`, `ℝ^{b+1}`, and the nonvanishing needs every block of dimension one in
degree `0`, as `M⁺_{(k,l)} ≠ 0` does. Membership in the kernel of `D` is derived from the
monogenicity of `S_{s,k,l} f` for one nonzero `f` (`restrict_mem_polyRadialFactors`), not checked
on the Jacobi coefficients directly.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

open ClassicalAnalysis

namespace CliffordAnalysis

section Linear

variable {N : ℕ} {m : Fin N → ℕ}

/-- `R_{u − w} P = R_u P − R_w P`. -/
theorem polyRadialCombination_sub (c : ℕ) (u w : (Fin N → ℕ) → ℝ)
    (P : CliffordPolynomial (polyDim m)) :
    polyRadialCombination m c (u - w) P =
      polyRadialCombination m c u P - polyRadialCombination m c w P := by
  simp only [polyRadialCombination, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by module

/-- `R_{t u} P = t R_u P`. -/
theorem polyRadialCombination_smul (c : ℕ) (t : ℝ) (u : (Fin N → ℕ) → ℝ)
    (P : CliffordPolynomial (polyDim m)) :
    polyRadialCombination m c (t • u) P = t • polyRadialCombination m c u P := by
  simp only [polyRadialCombination, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

end Linear

section Jacobi

variable (a b : ℕ)

/-- The coefficient vector of the homogeneous Jacobi operator
`∑_{i+j=N} (N + α choose i)(N + β choose j)(−1)^j r_S^{2i} r_T^{2j}`, placed at the degrees
`d(i, j)`. -/
def jacobiRadialVec (N : ℕ) (α β : ℝ) (d : ℕ × ℕ → Fin 2 → ℕ) : (Fin 2 → ℕ) → ℝ :=
  ∑ q ∈ antidiagonal N, (realChoose (N + α) q.1 * realChoose (N + β) q.2 * (-1) ^ q.2) •
    polyRadialDelta (d q)

/-- **The homogeneous Jacobi operator as a radial combination**: if `op` takes
`r_S^{2i} r_T^{2j} f` to the piece of degrees `d(i, j)`, `|d(i, j)| = c`, then
`R_{v} f = op (∑_{i+j=N} (N + α choose i)(N + β choose j)(−1)^j r_S^{2i} r_T^{2j} f)`. -/
theorem polyRadialCombination_jacobiRadialVec {N c : ℕ} (α β : ℝ) (d : ℕ × ℕ → Fin 2 → ℕ)
    (hd : ∀ q ∈ antidiagonal N, d q ∈ Nat.antidiagonalTuple 2 c)
    (op : CliffordPolynomial ((a + 1) + (b + 1)) →ₗ[ℝ] CliffordPolynomial ((a + 1) + (b + 1)))
    (f : CliffordPolynomial ((a + 1) + (b + 1)))
    (hop : ∀ q ∈ antidiagonal N,
      op (radialMonomial (firstBlock (a + 1) (b + 1)) (secondBlock (a + 1) (b + 1)) q.1 q.2 f) =
        polyaxialFischerPiece (polyBlock fun j => ![a, b] j + 1) (polyRadialIndex (d q)).1
          (polyRadialIndex (d q)).2 f) :
    polyRadialCombination (fun j => ![a, b] j + 1) c (jacobiRadialVec N α β d) f =
      op (jacobiHomogeneousMul (firstBlock (a + 1) (b + 1)) (secondBlock (a + 1) (b + 1)) N
        α β f) := by
  rw [jacobiRadialVec]
  refine (polyRadialCombination_sum_delta (m := fun j => ![a, b] j + 1) c (antidiagonal N) _ d
    hd f).trans ?_
  rw [jacobiHomogeneousMul, map_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [map_smul, hop q hq]
  rfl

/-- The radial coefficient vector of `S_{s,k,l}` in even codegree `2N + 2`. -/
def jacobiEvenVec (k l N : ℕ) : (Fin 2 → ℕ) → ℝ :=
  jacobiRadialVec (N + 1) ((l : ℝ) + (secondBlock (a + 1) (b + 1)).card / 2 - 1)
      ((k : ℝ) + (firstBlock (a + 1) (b + 1)).card / 2 - 1) (fun q => ![2 * q.1, 2 * q.2]) -
    jacobiRadialVec N ((l : ℝ) + (secondBlock (a + 1) (b + 1)).card / 2)
      ((k : ℝ) + (firstBlock (a + 1) (b + 1)).card / 2) (fun q => ![2 * q.1 + 1, 2 * q.2 + 1])

/-- The radial coefficient vector of `S_{s,k,l}` in odd codegree `2N + 1`. -/
def jacobiOddVec (k l N : ℕ) : (Fin 2 → ℕ) → ℝ :=
  ((l : ℝ) - k - (firstBlock (a + 1) (b + 1)).card + 1 - (k + l + 2 * N + 1 : ℕ)) •
      jacobiRadialVec N ((l : ℝ) + (secondBlock (a + 1) (b + 1)).card / 2)
        ((k : ℝ) + (firstBlock (a + 1) (b + 1)).card / 2 - 1) (fun q => ![2 * q.1, 2 * q.2 + 1]) -
    ((k : ℝ) - l - (secondBlock (a + 1) (b + 1)).card + 1 - (k + l + 2 * N + 1 : ℕ)) •
      jacobiRadialVec N ((l : ℝ) + (secondBlock (a + 1) (b + 1)).card / 2 - 1)
        ((k : ℝ) + (firstBlock (a + 1) (b + 1)).card / 2) (fun q => ![2 * q.1 + 1, 2 * q.2])

/-- **Lemma 4.4 (i) as a radial combination**: `S_{k+l+2N+2,k,l} f = R_v f`. -/
theorem jacobiFactorEven_eq_polyRadialCombination (k l N : ℕ)
    (f : CliffordPolynomial ((a + 1) + (b + 1))) :
    jacobiFactorEven (firstBlock (a + 1) (b + 1)) (secondBlock (a + 1) (b + 1)) k l N f =
      polyRadialCombination (fun j => ![a, b] j + 1) (2 * N + 2) (jacobiEvenVec a b k l N) f := by
  have h1 := polyRadialCombination_jacobiRadialVec a b (N := N + 1) (c := 2 * N + 2)
    ((l : ℝ) + (secondBlock (a + 1) (b + 1)).card / 2 - 1)
    ((k : ℝ) + (firstBlock (a + 1) (b + 1)).card / 2 - 1) (fun q => ![2 * q.1, 2 * q.2])
    (fun q hq => by
      rw [Nat.mem_antidiagonalTuple, Fin.sum_univ_two]
      have := Finset.mem_antidiagonal.1 hq
      simp; omega)
    LinearMap.id f (fun q _ => radialMonomial_eq_piece a b q.1 q.2 f)
  have h2 := polyRadialCombination_jacobiRadialVec a b (N := N) (c := 2 * N + 2)
    ((l : ℝ) + (secondBlock (a + 1) (b + 1)).card / 2)
    ((k : ℝ) + (firstBlock (a + 1) (b + 1)).card / 2) (fun q => ![2 * q.1 + 1, 2 * q.2 + 1])
    (fun q hq => by
      rw [Nat.mem_antidiagonalTuple, Fin.sum_univ_two]
      have := Finset.mem_antidiagonal.1 hq
      simp; omega)
    ((blockPosition (firstBlock (a + 1) (b + 1))).comp
      (blockPosition (secondBlock (a + 1) (b + 1)))) f
    (fun q _ => blockPosition_blockPosition_radialMonomial_eq_piece a b q.1 q.2 f)
  rw [jacobiFactorEven]
  exact ((polyRadialCombination_sub (m := fun j => ![a, b] j + 1) (2 * N + 2) _ _ f).trans
    (congrArg₂ (· - ·) h1 h2)).symm

/-- **Lemma 4.4 (ii), corrected, as a radial combination**: `S_{k+l+2N+1,k,l} f = R_v f`. -/
theorem jacobiFactorOdd_eq_polyRadialCombination (k l N : ℕ)
    (f : CliffordPolynomial ((a + 1) + (b + 1))) :
    jacobiFactorOdd (firstBlock (a + 1) (b + 1)) (secondBlock (a + 1) (b + 1)) k l N f =
      polyRadialCombination (fun j => ![a, b] j + 1) (2 * N + 1) (jacobiOddVec a b k l N) f := by
  have h1 := polyRadialCombination_jacobiRadialVec a b (N := N) (c := 2 * N + 1)
    ((l : ℝ) + (secondBlock (a + 1) (b + 1)).card / 2)
    ((k : ℝ) + (firstBlock (a + 1) (b + 1)).card / 2 - 1) (fun q => ![2 * q.1, 2 * q.2 + 1])
    (fun q hq => by
      rw [Nat.mem_antidiagonalTuple, Fin.sum_univ_two]
      have := Finset.mem_antidiagonal.1 hq
      simp; omega)
    (blockPosition (secondBlock (a + 1) (b + 1))) f
    (fun q _ => blockPosition_second_radialMonomial_eq_piece a b q.1 q.2 f)
  have h2 := polyRadialCombination_jacobiRadialVec a b (N := N) (c := 2 * N + 1)
    ((l : ℝ) + (secondBlock (a + 1) (b + 1)).card / 2 - 1)
    ((k : ℝ) + (firstBlock (a + 1) (b + 1)).card / 2) (fun q => ![2 * q.1 + 1, 2 * q.2])
    (fun q hq => by
      rw [Nat.mem_antidiagonalTuple, Fin.sum_univ_two]
      have := Finset.mem_antidiagonal.1 hq
      simp; omega)
    (blockPosition (firstBlock (a + 1) (b + 1))) f
    (fun q _ => blockPosition_first_radialMonomial_eq_piece a b q.1 q.2 f)
  rw [jacobiFactorOdd, jacobiOddVec]
  refine ((polyRadialCombination_sub (m := fun j => ![a, b] j + 1) (2 * N + 1) _ _ f).trans
    (congrArg₂ (· - ·) ((polyRadialCombination_smul (m := fun j => ![a, b] j + 1) _ _ _ f).trans
      (congrArg _ h1)) ((polyRadialCombination_smul (m := fun j => ![a, b] j + 1) _ _ _ f).trans
      (congrArg _ h2)))).symm

/-- **The radial coefficient vector of `S_{k+l+c,k,l}`**: `δ_0` in codegree `0`, `jacobiEvenVec`
in even and `jacobiOddVec` in odd codegree. -/
def jacobiRadialFactorVec (k l c : ℕ) : (Fin 2 → ℕ) → ℝ :=
  if c = 0 then polyRadialDelta 0
  else if Even c then jacobiEvenVec a b k l (c / 2 - 1) else jacobiOddVec a b k l (c / 2)

/-- `R_{δ_0} f = f` in codegree `0`. -/
theorem polyRadialCombination_delta_zero {N : ℕ} {m : Fin N → ℕ}
    (f : CliffordPolynomial (polyDim m)) :
    polyRadialCombination m 0 (polyRadialDelta 0) f = f := by
  have h0 : polyRadialIndex (0 : Fin N → ℕ) = (0, fun _ => false) := by
    refine Prod.ext (Finsupp.ext fun t => ?_) (funext fun t => ?_) <;> simp [polyRadialIndex]
  simp [polyRadialCombination, Nat.antidiagonalTuple_zero_right, polyRadialDelta, h0,
    polyaxialFischerPiece_zero, blockPositionMonomial_false]

/-- **The Jacobi factor is a radial combination** [DSS92, II.4, Lemma 4.4, p. 260, corrected,
and (4.1), p. 256]: `S_{k+l+c,k,l} f = R_v f` for every `f`, `v = jacobiRadialFactorVec`. -/
theorem jacobiFactor_eq_polyRadialCombination (k l c : ℕ)
    (f : CliffordPolynomial ((a + 1) + (b + 1))) :
    jacobiFactor (firstBlock (a + 1) (b + 1)) (secondBlock (a + 1) (b + 1)) (k + l + c) k l f =
      polyRadialCombination (fun j => ![a, b] j + 1) c (jacobiRadialFactorVec a b k l c) f := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' c
  · cases n with
    | zero =>
      simp only [jacobiRadialFactorVec, mul_zero, ↓reduceIte, add_zero]
      rw [show jacobiFactor (firstBlock (a + 1) (b + 1)) (secondBlock (a + 1) (b + 1)) (k + l) k l f
        = f by simp [jacobiFactor]]
      exact (polyRadialCombination_delta_zero (m := fun j => ![a, b] j + 1) f).symm
    | succ N =>
      have hd : k + l + 2 * (N + 1) ≠ k + l := by omega
      have hc : 2 * (N + 1) ≠ 0 := by omega
      simp only [jacobiFactor, hd, ↓reduceIte, Nat.add_sub_cancel_left, even_two_mul,
        jacobiRadialFactorVec, hc]
      rw [show 2 * (N + 1) / 2 - 1 = N by omega, show 2 * (N + 1) = 2 * N + 2 by ring]
      exact jacobiFactorEven_eq_polyRadialCombination a b k l N f
  · have hd : k + l + (2 * n + 1) ≠ k + l := by omega
    have ho : ¬Even (2 * n + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one n)
    have hc : 2 * n + 1 ≠ 0 := by omega
    simp only [jacobiFactor, hd, ↓reduceIte, Nat.add_sub_cancel_left, ho, jacobiRadialFactorVec,
      hc]
    rw [show (2 * n + 1) / 2 = n by omega]
    exact jacobiFactorOdd_eq_polyRadialCombination a b k l n f

/-- **The Jacobi coefficients are a nonzero radial factor** [DSS92, II.4, Lemma 4.4, p. 260,
corrected; (4.1), p. 256]: for `ℝ^{a+1} × ℝ^{b+1}`, with every block of dimension one in
degree `0`, the coefficients `v` of `S_{k+l+c,k,l}` on the degrees `|x| = c` lie in the kernel of
the coefficient matrix `D` of `∂ₓ` (`polyRadialFactors`), `v ≠ 0`, and `S_{k+l+c,k,l} = R_v`. -/
theorem jacobiRadialFactor_mem (k l c : ℕ) (ha : 0 < a ∨ k = 0) (hb : 0 < b ∨ l = 0) :
    (fun x : Nat.antidiagonalTuple 2 c => jacobiRadialFactorVec a b k l c x.1) ∈
        polyRadialFactors (fun j => ![a, b] j + 1) ![k, l] c ∧
      (fun x : Nat.antidiagonalTuple 2 c => jacobiRadialFactorVec a b k l c x.1) ≠ 0 ∧
      ∀ f, jacobiFactor (firstBlock (a + 1) (b + 1)) (secondBlock (a + 1) (b + 1)) (k + l + c)
        k l f = polyRadialCombination (fun j => ![a, b] j + 1) c
          (polyRadialExtend fun x : Nat.antidiagonalTuple 2 c =>
            jacobiRadialFactorVec a b k l c x.1) f := by
  have hm : ∀ j, 0 < (fun j => ![a, b] j + 1) j := fun j => Nat.succ_pos _
  have hpos : 0 < Module.finrank ℝ (separatelyMonogenicSubmodule (firstBlock (a + 1) (b + 1))
      (secondBlock (a + 1) (b + 1)) k l) := by
    rw [finrank_separatelyMonogenicSubmodule_eq_mul (Nat.succ_pos a) (Nat.succ_pos b),
      finrank_homogeneousMonogenic_closedForm (Nat.succ_pos a),
      finrank_homogeneousMonogenic_closedForm (Nat.succ_pos b)]
    refine Nat.mul_pos (Nat.mul_pos (by positivity) (Nat.choose_pos ?_))
      (Nat.mul_pos (by positivity) (Nat.choose_pos ?_)) <;> omega
  obtain ⟨f₀, hf₀, hf₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := separatelyMonogenicSubmodule (firstBlock (a + 1) (b + 1)) (secondBlock (a + 1) (b + 1))
      k l) (fun h => by
    rw [h, finrank_bot] at hpos
    exact lt_irrefl _ hpos)
  have hfun : ∀ f, jacobiFactor (firstBlock (a + 1) (b + 1)) (secondBlock (a + 1) (b + 1))
      (k + l + c) k l f = polyRadialCombination (fun j => ![a, b] j + 1) c
        (polyRadialExtend fun x : Nat.antidiagonalTuple 2 c =>
          jacobiRadialFactorVec a b k l c x.1) f := fun f => by
    exact (jacobiFactor_eq_polyRadialCombination a b k l c f).trans
      (polyRadialCombination_extend_restrict (m := fun j => ![a, b] j + 1) c _ f).symm
  have hK : f₀ ∈ blockMonogenicSubmodule (polyBlock fun j => ![a, b] j + 1) ![k, l] := by
    rw [polyBlock_two_eq_twoBlocks]
    exact mem_blockMonogenicSubmodule_of_mem hf₀
  refine ⟨?_, fun hv => ?_, hfun⟩
  · refine restrict_mem_polyRadialFactors hm hK hf₀0 ?_
    have h := ((mem_homogeneousMonogenicSubmodule _).1 (jacobiFactor_mem
      firstBlock_disjoint_secondBlock firstBlock_union_secondBlock hf₀
      (Nat.le_add_right (k + l) c))).2
    exact (congrArg polynomialDirac
      (jacobiFactor_eq_polyRadialCombination a b k l c f₀)).symm.trans (h : polynomialDirac _ = 0)
  · have hz : polyRadialCombination (fun j => ![a, b] j + 1) c
        (polyRadialExtend fun x : Nat.antidiagonalTuple 2 c =>
          jacobiRadialFactorVec a b k l c x.1) f₀ = 0 := by
      rw [hv]
      simp [polyRadialCombination, polyRadialExtend]
    have h := (hfun f₀).trans hz
    exact hf₀0 (eq_zero_of_jacobiFactor_eq_zero (Nat.succ_pos a) (Nat.succ_pos b) hf₀
      (Nat.le_add_right (k + l) c) h)

end Jacobi

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.PolynomialFunction
public import CliffordAnalysis.GeneralizedTaylor.PolynomialBasis

/-!
# The closing expansion of Theorem 5.2.4 for a monogenic polynomial

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`, a monogenic polynomial `G` read as a function `f` on
`ℝ^{a+b}`, and a basis `(P_{k,α})` of `W_k`: the generalized Taylor function `f_k` is
`f_k = ∑_α f_{k,α}`, where `f_{k,α}` is a monogenic polynomial of `T_k` whose generalized Taylor
coefficient is `T_k(f_{k,α})(x, y) = T_{k,α}(f)(y) P_{k,α}(x)` — the closing expansion of
[DSS92, II.5.2, Theorem 5.2.4, p. 270] for a polynomial `f`, a finite sum.

* `generalizedTaylorFunction_cliffordPolynomialRealize_eq` — `f_j` is the polynomial `Π(j) G`.
* `generalizedTaylorCoefficient_cliffordPolynomialRealize_eq` — `T_k(f)` is the part of `x`-degree
  `k` of `Π(k) G`.
* `polynomialMonogenic_blockProjection` — `Π(k)` keeps monogenic polynomials.
* `generalizedTaylorBasisCoeff_cliffordPolynomialRealize` — `T_{k,α}(f)(y)` is the polynomial
  `B_α(y)` of the expansion of the coefficient along the basis.
* `exists_generalizedTaylorFunction_eq_sum_basis` — **`f_k = ∑_α f_{k,α}`**, with
  `T_k(f_{k,α})(x, y) = T_{k,α}(f)(y) P_{k,α}(x)`.

## Deviations from the source

A monogenic polynomial `f` only, so the sums are finite and convergence does not arise; for a
monogenic function on a ball the expansion needs the generalized CK extension of the analytic
coefficients `T_{k,α}(f)` and its convergence, not done here. A real basis of the real span `W_k`
of the slices and real coefficients, as in `GeneralizedTaylor/Basis.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric MvPolynomial

open ClassicalAnalysis

namespace CliffordAnalysis

variable {a b : ℕ}

/-- **The generalized Taylor functions of a monogenic polynomial**, `0 < a`, `0 < b`: `G_j` is the
polynomial `Π(j) G`. -/
theorem generalizedTaylorFunction_cliffordPolynomialRealize_eq (ha : 0 < a) (hb : 0 < b)
    {G : CliffordPolynomial (a + b)} (hm : PolynomialMonogenic G) (j : ℕ) :
    generalizedTaylorFunction (cliffordPolynomialRealize (a + b) G) j =
      cliffordPolynomialRealize (a + b) (blockProjection (twoBlocks a b) 0 j G) := by
  have hn : 2 ≤ a + b := by omega
  obtain ⟨N, hN⟩ := exists_sum_cliffordHomogeneousComponent G
  have hz : ∀ d, N < d → cliffordHomogeneousComponent d G = 0 := by
    intro d hd
    have h := congrArg (cliffordHomogeneousComponent d) (hN N le_rfl)
    rw [map_sum, Finset.sum_eq_zero fun e he => by
      rw [cliffordHomogeneousComponent_of_mem (cliffordHomogeneousComponent_mem e G)]
      simp only [show d ≠ e by simp at he; omega, ↓reduceIte]] at h
    exact h.symm
  funext x
  simp only [generalizedTaylorFunction, taylorPolynomial_cliffordPolynomialRealize hn hm]
  have hz' : ∀ d ∉ Finset.range (N + 1), cliffordCoordinatesL2 (cliffordPolynomialRealize (a + b)
      (blockProjection (twoBlocks a b) 0 j (cliffordHomogeneousComponent d G)))
      ((euclideanSpaceEquiv (a + b)).symm x) = 0 := by
    intro d hd
    rw [hz d (by simpa using hd)]
    simp [cliffordCoordinatesL2, cliffordCoordinates]
  rw [tsum_eq_sum hz']
  conv_rhs => rw [← hN N le_rfl]
  simp [cliffordCoordinatesL2, cliffordCoordinates, map_sum, Finset.sum_apply]

/-- **The generalized Taylor coefficient of a monogenic polynomial**, `0 < a`, `0 < b`: `T_k(G)`
is the part of `x`-degree `k` of `Π(k) G`, in coordinates. -/
theorem generalizedTaylorCoefficient_cliffordPolynomialRealize_eq (ha : 0 < a) (hb : 0 < b)
    {G : CliffordPolynomial (a + b)} (hm : PolynomialMonogenic G) (k : ℕ)
    (z : EuclideanPoint (a + b)) :
    generalizedTaylorCoefficient (cliffordPolynomialRealize (a + b) G) k z =
      cliffordCoordinates (cliffordPolynomialRealize (a + b)
        (blockComponent (firstBlock a b) k (blockProjection (twoBlocks a b) 0 k G))) z := by
  funext s
  rw [generalizedTaylorCoefficient, generalizedTaylorFunction_cliffordPolynomialRealize_eq ha hb hm,
    iteratedDeriv_blockScale]
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp

/-- **`Π(k)` keeps monogenic polynomials**, `0 < a`, `0 < b`. -/
theorem polynomialMonogenic_blockProjection (ha : 0 < a) (hb : 0 < b) (k : ℕ)
    {G : CliffordPolynomial (a + b)} (hm : PolynomialMonogenic G) :
    PolynomialMonogenic (blockProjection (twoBlocks a b) 0 k G) := by
  obtain ⟨N, hN⟩ := exists_sum_cliffordHomogeneousComponent G
  rw [← hN N le_rfl, map_sum, PolynomialMonogenic, ← polynomialDiracLinearMap_apply, map_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [polynomialDiracLinearMap_apply]
  exact polynomialMonogenic_blockProjection_twoBlocks ha hb k
    ((mem_homogeneousMonogenicSubmodule _).2 ⟨cliffordHomogeneousComponent_mem d G,
      PolynomialMonogenic.cliffordHomogeneousComponent hm d⟩)

/-- The coordinates of `B(y) Q` at `(x, y)`, for `Q` with slice `P` at `y`. -/
theorem cliffordCoordinates_scalarMul_of_blockSlice {Q : CliffordPolynomial (a + b)}
    {y : EuclideanPoint b} {P : EuclideanPoint a → EuclideanCliffordCoordinates (a + b)}
    (hQ : blockSlice y Q = P) (B : MvPolynomial (Fin b) ℝ) (x : EuclideanPoint a) :
    cliffordCoordinates (cliffordPolynomialRealize (a + b)
      (polynomialScalarMul (rename (Fin.natAdd a) B) Q)) (Fin.append x y) = eval y B • P x := by
  funext s
  rw [cliffordCoordinates_apply, cliffordPolynomialRealize_polynomialScalarMul, map_smul,
    Pi.smul_apply, Pi.smul_apply, eval_rename]
  have hQs := congrFun (congrFun hQ x) s
  rw [blockSlice_apply, cliffordCoordinates_apply] at hQs
  rw [hQs]
  have hy : (Fin.append x y ∘ Fin.natAdd a) = y := funext fun j => Fin.append_right x y j
  rw [hy]

/-- The coordinates of `∑_α B_α(y) Q_α` at `(x, y)`, for `Q_α` with slices `P_{k,α}`. -/
theorem cliffordCoordinates_sum_scalarMul_basis {ι : Type*} [Fintype ι] {k : ℕ}
    (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k)) {Q : ι → CliffordPolynomial (a + b)}
    (hQ : ∀ α y, blockSlice y (Q α) = (β α : EuclideanPoint a → _))
    (B : ι → MvPolynomial (Fin b) ℝ) (x : EuclideanPoint a) (y : EuclideanPoint b) :
    cliffordCoordinates (cliffordPolynomialRealize (a + b)
      (∑ α, polynomialScalarMul (rename (Fin.natAdd a) (B α)) (Q α))) (Fin.append x y) =
        ∑ α, eval y (B α) • (β α : EuclideanPoint a → EuclideanCliffordCoordinates (a + b)) x := by
  rw [← Finset.sum_congr rfl fun α _ =>
    cliffordCoordinates_scalarMul_of_blockSlice (hQ α y) (B α) x]
  funext s
  simp [cliffordCoordinates_apply, map_sum, Finset.sum_apply]

/-- **`T_{k,α}(f)` of a monogenic polynomial is a polynomial** ([DSS92, II.5.2, Theorem 5.2.4,
p. 270]), `0 < a`, `0 < b`: if the part of `x`-degree `k` of `Π(k) G` is `∑_α B_α(y) Q_α`, `Q_α`
with slices `P_{k,α}`, then `T_{k,α}(G)(y) = B_α(y)`. -/
theorem generalizedTaylorBasisCoeff_cliffordPolynomialRealize (ha : 0 < a) (hb : 0 < b)
    {ι : Type*} [Fintype ι] {k : ℕ} (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k))
    {Q : ι → CliffordPolynomial (a + b)}
    (hQ : ∀ α y, blockSlice y (Q α) = (β α : EuclideanPoint a → _))
    {G : CliffordPolynomial (a + b)} (hm : PolynomialMonogenic G) {B : ι → MvPolynomial (Fin b) ℝ}
    (hB : blockComponent (firstBlock a b) k (blockProjection (twoBlocks a b) 0 k G) =
      ∑ α, polynomialScalarMul (rename (Fin.natAdd a) (B α)) (Q α)) (y : EuclideanPoint b) :
    generalizedTaylorBasisCoeff β (cliffordPolynomialRealize (a + b) G) y =
      fun α => eval y (B α) := by
  have hf : CliffordContDiffOn 2 (cliffordPolynomialRealize (a + b) G) Set.univ :=
    ((cliffordPolynomialRealize_smooth _).cliffordContDiff 2).contDiffOn
  have hD : Set.EqOn (smoothDirac (cliffordPolynomialRealize (a + b) G)) 0 Set.univ :=
    fun z _ => by
      rw [smoothDirac_cliffordPolynomialRealize, show polynomialDirac G = 0 from hm, map_zero]
  set v := (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y)
  have hy : v ∈ ball (0 : EuclideanSpace ℝ (Fin (a + b))) (‖v‖ + 1) := by
    rw [mem_ball_zero_iff]; linarith
  refine (generalizedTaylorBasisCoeff_unique ha hb isOpen_univ hf hD (R := ‖v‖ + 1)
    (by simp) k β hy fun x => ?_).symm
  rw [generalizedTaylorCoefficient_cliffordPolynomialRealize_eq ha hb hm, hB,
    cliffordCoordinates_sum_scalarMul_basis β hQ]

/-- **The closing expansion of Theorem 5.2.4 for a monogenic polynomial** ([DSS92, II.5.2,
Theorem 5.2.4, p. 270], `f_k = ∑_α f_{k,α}`), `0 < a`, `0 < b`: for a monogenic polynomial `G`,
read as a function `f`, and a basis `(P_{k,α})` of `W_k`, there are monogenic polynomials
`f_{k,α}` with `Π(k) f_{k,α} = f_{k,α}` (so in `T_k`) and generalized Taylor coefficient
`T_k(f_{k,α})(x, y) = T_{k,α}(f)(y) P_{k,α}(x)`, and `f_k = ∑_α f_{k,α}`. -/
theorem exists_generalizedTaylorFunction_eq_sum_basis (ha : 0 < a) (hb : 0 < b) {ι : Type*}
    [Fintype ι] {k : ℕ} (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k))
    {G : CliffordPolynomial (a + b)} (hm : PolynomialMonogenic G) :
    ∃ Gα : ι → CliffordPolynomial (a + b),
      (∀ α, PolynomialMonogenic (Gα α) ∧ blockProjection (twoBlocks a b) 0 k (Gα α) = Gα α ∧
        ∀ x y, generalizedTaylorCoefficient (cliffordPolynomialRealize (a + b) (Gα α)) k
          (Fin.append x y) =
            generalizedTaylorBasisCoeff β (cliffordPolynomialRealize (a + b) G) y α •
              (β α : EuclideanPoint a → EuclideanCliffordCoordinates (a + b)) x) ∧
      generalizedTaylorFunction (cliffordPolynomialRealize (a + b) G) k =
        ∑ α, cliffordPolynomialRealize (a + b) (Gα α) := by
  obtain ⟨Q, hQ⟩ := exists_generalizedTaylorBasisPolynomial β
  have hPm := polynomialMonogenic_blockProjection ha hb k hm
  have hPP : blockProjection (twoBlocks a b) 0 k (blockProjection (twoBlocks a b) 0 k G) =
      blockProjection (twoBlocks a b) 0 k G := by
    rw [blockProjection_twoBlocks_blockProjection ha hb k k G]
    simp only [↓reduceIte]
  obtain ⟨B, Gα, hGα, hsum⟩ := exists_eq_sum_generalizedTaylorPolynomial_basis ha hb β
    (fun α => (hQ α).1) (fun α => (hQ α).2) hPm hPP
  have hB : blockComponent (firstBlock a b) k (blockProjection (twoBlocks a b) 0 k G) =
      ∑ α, polynomialScalarMul (rename (Fin.natAdd a) (B α)) (Q α) := by
    rw [hsum, map_sum]
    exact Finset.sum_congr rfl fun α _ => (hGα α).2.2
  refine ⟨Gα, fun α => ⟨(hGα α).1, (hGα α).2.1, fun x y => ?_⟩, ?_⟩
  · rw [generalizedTaylorCoefficient_cliffordPolynomialRealize ha hb (hGα α).1 (hGα α).2.1,
      (hGα α).2.2, generalizedTaylorBasisCoeff_cliffordPolynomialRealize ha hb β
        (fun α => (hQ α).2) hm hB]
    exact cliffordCoordinates_scalarMul_of_blockSlice ((hQ α).2 y) (B α) x
  · rw [generalizedTaylorFunction_cliffordPolynomialRealize_eq ha hb hm, hsum, map_sum]

end CliffordAnalysis

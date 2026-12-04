/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.Linear
public import CliffordAnalysis.GeneralizedTaylor.BasisExtension

/-!
# Finite sums of functions of `T_k`

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`: finite sums of monogenic functions are monogenic,
their Taylor polynomials at `0` and their generalized Taylor coefficients `T_k` are the sums of
those of the terms, so a finite sum of functions of `T_k` lies in `T_k` — the finite-sum form of
the linearity of [DSS92, II.5.1, Definition 5.1.2, p. 267, and Definition 5.1.4, p. 268], used for
the sum `f = ∑_α f_{k,α}` of the proof of Theorem 5.1.3 (ii), p. 268. The two-term versions are
`GeneralizedTaylor/Linear.lean`.

* `monogenic_zero`, `monogenic_finsetSum` — `0` and finite sums of monogenic functions are
  monogenic.
* `taylorPolynomial_zero`, `taylorPolynomial_finsetSum` — the Taylor polynomials at `0` of `0`
  vanish and those of `∑ᵢ gᵢ` are `∑ᵢ (gᵢ)_d`, `n ≥ 2`.
* `taylorPolynomial_finsetSum_mem` — a finite sum of functions with Taylor polynomials in `T_k`
  has its Taylor polynomials in `T_k`.
* `generalizedTaylorCoefficient_zero`, `generalizedTaylorCoefficient_finsetSum` —
  **`T_k(∑ᵢ gᵢ) = ∑ᵢ T_k(gᵢ)`** at the points `(x, y)` with `(0, y) ∈ B(0, R)`.
* `cliffordCoordinatesL2_generalizedTaylorFunction_of_taylorPolynomial_mem` — a function monogenic
  near `B(0, R)` with Taylor polynomials in `T_k` has `g_k = g` on `B(0, R)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

section Sums

variable {n : ℕ} {ι : Type*}

/-- The zero function is monogenic. -/
theorem monogenic_zero (Ω : Set (EuclideanPoint n)) :
    CliffordContDiffOn 2 (fun _ : EuclideanPoint n => (0 : EuclideanCliffordAlgebra n)) Ω ∧
      Set.EqOn (smoothDirac fun _ : EuclideanPoint n => (0 : EuclideanCliffordAlgebra n)) 0 Ω := by
  refine ⟨?_, fun x _ => ?_⟩
  · have hc : cliffordCoordinates (fun _ : EuclideanPoint n => (0 : EuclideanCliffordAlgebra n)) =
        fun _ => 0 := by
      funext y; simp [cliffordCoordinates]
    unfold CliffordContDiffOn
    rw [hc]
    exact contDiffOn_const
  · have h := congrFun (smoothDirac_zero (n := n)) x
    exact h

/-- **A finite sum of monogenic functions is monogenic.** -/
theorem monogenic_finsetSum {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (s : Finset ι)
    {g : ι → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : ∀ i ∈ s, CliffordContDiffOn 2 (g i) Ω ∧ Set.EqOn (smoothDirac (g i)) 0 Ω) :
    CliffordContDiffOn 2 (fun y => ∑ i ∈ s, g i y) Ω ∧
      Set.EqOn (smoothDirac fun y => ∑ i ∈ s, g i y) 0 Ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using monogenic_zero Ω
  | insert i s hi ih =>
      have h := monogenic_add hΩ (hg i (Finset.mem_insert_self i s)).1
        (hg i (Finset.mem_insert_self i s)).2
        (ih fun j hj => hg j (Finset.mem_insert_of_mem hj)).1
        (ih fun j hj => hg j (Finset.mem_insert_of_mem hj)).2
      simpa only [Finset.sum_insert hi] using h

/-- The Taylor polynomials of the zero function vanish, `n ≥ 2`. -/
theorem taylorPolynomial_zero (hn : 2 ≤ n) (d : ℕ) :
    taylorPolynomial (fun _ : EuclideanPoint n => (0 : EuclideanCliffordAlgebra n)) 0 d = 0 := by
  have h := taylorPolynomial_smul hn isOpen_univ (monogenic_zero Set.univ).1
    (monogenic_zero Set.univ).2 (Set.mem_univ _) 0 d
  simpa using h

/-- **The Taylor polynomials of a finite sum** are the sums of the Taylor polynomials, `n ≥ 2`. -/
theorem taylorPolynomial_finsetSum (hn : 2 ≤ n) {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (h0 : euclideanSpaceEquiv n 0 ∈ Ω) (s : Finset ι)
    {g : ι → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : ∀ i ∈ s, CliffordContDiffOn 2 (g i) Ω ∧ Set.EqOn (smoothDirac (g i)) 0 Ω) (d : ℕ) :
    taylorPolynomial (fun y => ∑ i ∈ s, g i y) 0 d = ∑ i ∈ s, taylorPolynomial (g i) 0 d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using taylorPolynomial_zero hn d
  | insert i s hi ih =>
      have hs := monogenic_finsetSum hΩ s fun j hj => hg j (Finset.mem_insert_of_mem hj)
      have h := taylorPolynomial_add hn hΩ (hg i (Finset.mem_insert_self i s)).1
        (hg i (Finset.mem_insert_self i s)).2 hs.1 hs.2 h0 d
      simp only [Finset.sum_insert hi]
      rw [h, ih fun j hj => hg j (Finset.mem_insert_of_mem hj)]

end Sums

variable {a b : ℕ} {ι : Type*}

section Class

variable (ha : 0 < a) (hb : 0 < b)
include ha hb

/-- **A finite sum of functions of `T_k`** has its Taylor polynomials in `T_k`. -/
theorem taylorPolynomial_finsetSum_mem {k : ℕ} {Ω : Set (EuclideanPoint (a + b))}
    (hΩ : IsOpen Ω) (h0 : euclideanSpaceEquiv (a + b) 0 ∈ Ω) (s : Finset ι)
    {g : ι → EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    (hg : ∀ i ∈ s, CliffordContDiffOn 2 (g i) Ω ∧ Set.EqOn (smoothDirac (g i)) 0 Ω)
    (hgT : ∀ i ∈ s, ∀ d, taylorPolynomial (g i) 0 d ∈ generalizedTaylorPolynomialSpace a b k d)
    (d : ℕ) :
    taylorPolynomial (fun y => ∑ i ∈ s, g i y) 0 d ∈ generalizedTaylorPolynomialSpace a b k d := by
  rw [taylorPolynomial_finsetSum (by omega) hΩ h0 s hg d]
  exact Submodule.sum_mem _ fun i hi => hgT i hi d

/-- The generalized Taylor coefficients of the zero function vanish. -/
theorem generalizedTaylorCoefficient_zero (k : ℕ) (z : EuclideanPoint (a + b)) :
    generalizedTaylorCoefficient (fun _ : EuclideanPoint (a + b) =>
      (0 : EuclideanCliffordAlgebra (a + b))) k z = 0 :=
  generalizedTaylorCoefficient_eq_zero_of_generalizedTaylorFunction_eq_zero
    (generalizedTaylorFunction_eq_zero_of_taylorPolynomial_mem ha hb (k := k + 1)
      (Nat.ne_of_lt (Nat.lt_succ_self k)) fun d => by
        rw [taylorPolynomial_zero (by omega)]; exact zero_mem _) z

/-- **The generalized Taylor coefficients of a finite sum** ([DSS92, II.5.1, Definition 5.1.4,
p. 268]): `T_k(∑ᵢ gᵢ) = ∑ᵢ T_k(gᵢ)` at the points `(x, y)` with `(0, y) ∈ B(0, R)`. -/
theorem generalizedTaylorCoefficient_finsetSum {Ω : Set (EuclideanPoint (a + b))}
    (hΩ : IsOpen Ω) {R : ℝ}
    (hB : ball (0 : EuclideanSpace ℝ (Fin (a + b))) R ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
    (s : Finset ι) {g : ι → EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    (hg : ∀ i ∈ s, CliffordContDiffOn 2 (g i) Ω ∧ Set.EqOn (smoothDirac (g i)) 0 Ω) (k : ℕ)
    {z : EuclideanPoint (a + b)}
    (hz : (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) 0 z) ∈ ball 0 R) :
    generalizedTaylorCoefficient (fun y => ∑ i ∈ s, g i y) k z =
      ∑ i ∈ s, generalizedTaylorCoefficient (g i) k z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using generalizedTaylorCoefficient_zero ha hb k z
  | insert i s hi ih =>
      have hs := monogenic_finsetSum hΩ s fun j hj => hg j (Finset.mem_insert_of_mem hj)
      have h := generalizedTaylorCoefficient_add ha hb hΩ (hg i (Finset.mem_insert_self i s)).1
        (hg i (Finset.mem_insert_self i s)).2 hs.1 hs.2 hB k hz
      simp only [Finset.sum_insert hi]
      rw [h, ih fun j hj => hg j (Finset.mem_insert_of_mem hj)]

/-- **A function of `T_k` is its own generalized Taylor function of order `k`**: if `g` is monogenic
near `B(0, R)` and its Taylor polynomials at `0` lie in `T_k`, then `g_k = g` on `B(0, R)`, in
coordinates ([DSS92, II.5.2, Theorem 5.2.2 (i), p. 269]). -/
theorem cliffordCoordinatesL2_generalizedTaylorFunction_of_taylorPolynomial_mem {k : ℕ}
    {g : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hg : CliffordContDiffOn 2 g Ω)
    (hD : Set.EqOn (smoothDirac g) 0 Ω) {R : ℝ}
    (hB : ball (0 : EuclideanSpace ℝ (Fin (a + b))) R ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
    (hgT : ∀ d, taylorPolynomial g 0 d ∈ generalizedTaylorPolynomialSpace a b k d)
    {v : EuclideanSpace ℝ (Fin (a + b))} (hv : v ∈ ball 0 R) :
    cliffordCoordinatesL2 (generalizedTaylorFunction g k) v = cliffordCoordinatesL2 g v := by
  refine (hasSum_single k fun j hj => ?_).unique
    (hasSum_generalizedTaylorFunction ha hb hΩ hg hD hB hv)
  rw [generalizedTaylorFunction_eq_zero_of_taylorPolynomial_mem ha hb hj hgT]
  simp [cliffordCoordinatesL2, cliffordCoordinates]

end Class

end CliffordAnalysis

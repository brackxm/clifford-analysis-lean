/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.Existence
public import CliffordAnalysis.GeneralizedTaylor.Decomposition

/-!
# The generalized Taylor series of a monogenic polynomial

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`: a monogenic polynomial `G` with `Π(k) G = G`, read as
a function on `ℝ^{a+b}`, is its own generalized Taylor function of order `k`, its generalized
Taylor functions of the other orders vanish, and its generalized Taylor coefficient of order `k` is
its part of `x`-degree `k`. So the generalized CK extension of a polynomial `g` monogenic and
homogeneous of degree `k` in `x` is a monogenic function of the class `T_k` with generalized
Taylor coefficient `T_k = g` — the existence half of [DSS92, II.5.1, Theorem 5.1.3 (ii), p. 268]
for a polynomial coefficient, in the function setting of `GeneralizedTaylor/Coefficient.lean`;
the uniqueness half is `eq_of_generalizedTaylorCoefficient_eq`.

* `taylorPolynomial_cliffordPolynomialRealize` — the Taylor polynomials at `0` of a monogenic
  polynomial `G` are its homogeneous parts `G_d`
  (`monogenic_and_taylor_of_tendstoLocallyUniformlyOn` for the finite series `∑_d G_d`).
* `blockProjection_cliffordHomogeneousComponent`, `blockProjection_twoBlocks_blockProjection` —
  `Π(k)` commutes with the homogeneous parts, and `Π(j) Π(k) = δ_{jk} Π(k)`.
* `generalizedTaylorFunction_cliffordPolynomialRealize` — for `G` monogenic with `Π(k) G = G`,
  `G_j = G` for `j = k` and `0` otherwise.
* `generalizedTaylorCoefficient_cliffordPolynomialRealize` — `T_k(G)` is the part of `x`-degree `k`
  of `G`.
* `generalizedTaylorCoefficient_eq_zero_of_generalizedTaylorFunction_eq_zero` — `f_j = 0` gives
  `T_j(f) = 0`.
* `exists_generalizedTaylorFunction_of_coefficient` — **existence**: for `g` monogenic and
  homogeneous of degree `k` in `x`, the function `f = GCK(g)` is monogenic on `ℝ^{a+b}`, `f_k = f`,
  `f_j = 0` for `j ≠ k`, and `T_k(f) = g`.

## Deviations from the source

The coefficient `A` is a polynomial `g`, monogenic and homogeneous of degree `k` in `x` with any
dependence on `y`, rather than an analytic `M⁺(p, k; C)`-valued function on the axis; the class
`T_k` through the generalized Taylor functions (`f_k = f`, `f_j = 0`), not as the image of `Π(k)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

section Taylor

variable {n : ℕ}

/-- **The Taylor polynomials of a monogenic polynomial are its homogeneous parts**, `n ≥ 2`:
`D^d G(0)(x, …, x)/d! = G_d(x)`. -/
theorem taylorPolynomial_cliffordPolynomialRealize (hn : 2 ≤ n) {G : CliffordPolynomial n}
    (hG : PolynomialMonogenic G) (d : ℕ) :
    taylorPolynomial (cliffordPolynomialRealize n G) 0 d = cliffordHomogeneousComponent d G := by
  have hP : ∀ k, cliffordHomogeneousComponent k G ∈ homogeneousMonogenicSubmodule n k := fun k =>
    (mem_homogeneousMonogenicSubmodule _).2
      ⟨cliffordHomogeneousComponent_mem k G, PolynomialMonogenic.cliffordHomogeneousComponent hG k⟩
  obtain ⟨N, hN⟩ := exists_sum_cliffordHomogeneousComponent G
  have hsum : ∀ M, N + 1 ≤ M → ∀ x, ∑ k ∈ Finset.range M, cliffordCoordinatesL2
      (cliffordPolynomialRealize n (cliffordHomogeneousComponent k G)) x =
        cliffordCoordinatesL2 (cliffordPolynomialRealize n G) x := by
    intro M hM x
    obtain ⟨D, rfl⟩ : ∃ D, M = D + 1 := ⟨M - 1, by omega⟩
    conv_rhs => rw [← hN D (by omega)]
    simp [cliffordCoordinatesL2, cliffordCoordinates, map_sum, Finset.sum_apply]
  have hconv : TendstoLocallyUniformlyOn (fun M x => ∑ k ∈ Finset.range M,
      cliffordCoordinatesL2 (cliffordPolynomialRealize n (cliffordHomogeneousComponent k G)) x)
      (cliffordCoordinatesL2 (cliffordPolynomialRealize n G)) atTop
      (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn fun u hu => ?_
    filter_upwards [eventually_ge_atTop (N + 1)] with M hM x _
    rw [hsum M hM x]
    exact refl_mem_uniformity hu
  have h := (monogenic_and_taylor_of_tendstoLocallyUniformlyOn hn hP one_pos hconv).2 d
  refine cliffordPolynomialRealize_injective n ?_
  rw [cliffordPolynomialRealize_taylorPolynomial, h]

end Taylor

variable {a b : ℕ}

/-- `Π(k)` commutes with the homogeneous parts, `0 < a`, `0 < b`. -/
theorem blockProjection_cliffordHomogeneousComponent (ha : 0 < a) (hb : 0 < b) (k d : ℕ)
    (G : CliffordPolynomial (a + b)) :
    blockProjection (twoBlocks a b) 0 k (cliffordHomogeneousComponent d G) =
      cliffordHomogeneousComponent d (blockProjection (twoBlocks a b) 0 k G) := by
  obtain ⟨N, hN⟩ := exists_sum_cliffordHomogeneousComponent G
  conv_rhs => rw [← hN (N + d) (by omega)]
  rw [map_sum, map_sum, Finset.sum_eq_single d]
  · rw [cliffordHomogeneousComponent_of_mem
      (blockProjection_mem_homogeneous ha hb k (cliffordHomogeneousComponent_mem d G))]
    simp only [↓reduceIte]
  · intro e _ he
    rw [cliffordHomogeneousComponent_of_mem
      (blockProjection_mem_homogeneous ha hb k (cliffordHomogeneousComponent_mem e G))]
    simp only [Ne.symm he, ↓reduceIte]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

/-- **`Π(j) Π(k) = δ_{jk} Π(k)`** for the block `x`, `0 < a`, `0 < b`. -/
theorem blockProjection_twoBlocks_blockProjection (ha : 0 < a) (hb : 0 < b) (j k : ℕ)
    (H : CliffordPolynomial (a + b)) :
    blockProjection (twoBlocks a b) 0 j (blockProjection (twoBlocks a b) 0 k H) =
      if j = k then blockProjection (twoBlocks a b) 0 k H else 0 := by
  split_ifs with h
  · subst h
    exact polyaxialProjection_idem (singleBlock_disjoint _) (fun _ => twoBlocks_nonempty ha hb 0)
      _ H
  · exact polyaxialProjection_polyaxialProjection_of_ne (singleBlock_disjoint _)
      (fun _ => twoBlocks_nonempty ha hb 0) (fun h' => h (congrFun h' 0)) H

/-- **The generalized Taylor functions of a polynomial of `T_k`**, `0 < a`, `0 < b`: for `G`
monogenic with `Π(k) G = G`, `G_j = G` for `j = k` and `0` otherwise ([DSS92, II.5.2, Definition
5.2.1, p. 269]). -/
theorem generalizedTaylorFunction_cliffordPolynomialRealize (ha : 0 < a) (hb : 0 < b) {k : ℕ}
    {G : CliffordPolynomial (a + b)} (hm : PolynomialMonogenic G)
    (hG : blockProjection (twoBlocks a b) 0 k G = G) (j : ℕ) :
    generalizedTaylorFunction (cliffordPolynomialRealize (a + b) G) j =
      if j = k then cliffordPolynomialRealize (a + b) G else 0 := by
  have hn : 2 ≤ a + b := by omega
  have hT : ∀ d, blockProjection (twoBlocks a b) 0 j
      (taylorPolynomial (cliffordPolynomialRealize (a + b) G) 0 d) =
        if j = k then cliffordHomogeneousComponent d G else 0 := fun d => by
    rw [taylorPolynomial_cliffordPolynomialRealize hn hm]
    have h := blockProjection_twoBlocks_blockProjection ha hb j k (cliffordHomogeneousComponent d G)
    rw [blockProjection_cliffordHomogeneousComponent ha hb k d G, hG] at h
    exact h
  obtain ⟨N, hN⟩ := exists_sum_cliffordHomogeneousComponent G
  funext x
  simp only [generalizedTaylorFunction, hT]
  split_ifs with hjk
  · have hz : ∀ d ∉ Finset.range (N + 1), cliffordCoordinatesL2
        (cliffordPolynomialRealize (a + b) (cliffordHomogeneousComponent d G))
        ((euclideanSpaceEquiv (a + b)).symm x) = 0 := by
      intro d hd
      have hd' : N < d := by simpa using hd
      have h0 : cliffordHomogeneousComponent d G = 0 := by
        have h := congrArg (cliffordHomogeneousComponent d) (hN N le_rfl)
        rw [map_sum, Finset.sum_eq_zero fun e he => by
          rw [cliffordHomogeneousComponent_of_mem (cliffordHomogeneousComponent_mem e G)]
          simp only [show d ≠ e by simp at he; omega, ↓reduceIte]] at h
        exact h.symm
      simp [h0, cliffordCoordinatesL2, cliffordCoordinates]
    rw [tsum_eq_sum hz]
    conv_rhs => rw [← hN N le_rfl]
    simp [cliffordCoordinatesL2, cliffordCoordinates, map_sum, Finset.sum_apply]
  · simp [cliffordCoordinatesL2, cliffordCoordinates]

/-- **The generalized Taylor coefficient of a polynomial of `T_k`** ([DSS92, II.5.1, Definition
5.1.4, p. 268]), `0 < a`, `0 < b`: for `G` monogenic with `Π(k) G = G`, `T_k(G)` is the part of
`x`-degree `k` of `G`, in coordinates. -/
theorem generalizedTaylorCoefficient_cliffordPolynomialRealize (ha : 0 < a) (hb : 0 < b) {k : ℕ}
    {G : CliffordPolynomial (a + b)} (hm : PolynomialMonogenic G)
    (hG : blockProjection (twoBlocks a b) 0 k G = G) (z : EuclideanPoint (a + b)) :
    generalizedTaylorCoefficient (cliffordPolynomialRealize (a + b) G) k z =
      cliffordCoordinates
        (cliffordPolynomialRealize (a + b) (blockComponent (firstBlock a b) k G)) z := by
  funext s
  rw [generalizedTaylorCoefficient, generalizedTaylorFunction_cliffordPolynomialRealize ha hb hm hG]
  simp only [↓reduceIte]
  rw [iteratedDeriv_blockScale]
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp

/-- A function with `f_j = 0` has `T_j(f) = 0`; so a function of `T_k` (`f_j = 0` for `j ≠ k`) has
no generalized Taylor coefficient but `T_k(f)`, and two such with the same `T_k` coincide by
`eq_of_generalizedTaylorCoefficient_eq`. -/
theorem generalizedTaylorCoefficient_eq_zero_of_generalizedTaylorFunction_eq_zero {j : ℕ}
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    (hf : generalizedTaylorFunction f j = 0) (z : EuclideanPoint (a + b)) :
    generalizedTaylorCoefficient f j z = 0 := by
  funext s
  simp [generalizedTaylorCoefficient, hf, cliffordCoordinates]

/-- **Existence of a function of `T_k` with a given polynomial coefficient** ([DSS92, II.5.1,
Theorem 5.1.3 (ii), p. 268], for a polynomial coefficient), `0 < a`, `0 < b`: for `g` monogenic and
homogeneous of degree `k` in `x`, there is a monogenic polynomial `G` (the generalized CK extension
of `g`) whose function `f` on `ℝ^{a+b}` is monogenic, has `f_k = f` and `f_j = 0` for `j ≠ k`, and
generalized Taylor coefficient `T_k(f) = g`. -/
theorem exists_generalizedTaylorFunction_of_coefficient (ha : 0 < a) (hb : 0 < b) {k : ℕ}
    {g : CliffordPolynomial (a + b)} (hD : blockDirac (firstBlock a b) g = 0)
    (hE : blockEuler (firstBlock a b) g = (k : ℝ) • g) :
    ∃ G : CliffordPolynomial (a + b),
      (CliffordContDiffOn 2 (cliffordPolynomialRealize (a + b) G) Set.univ ∧
        Set.EqOn (smoothDirac (cliffordPolynomialRealize (a + b) G)) 0 Set.univ) ∧
      (∀ j, generalizedTaylorFunction (cliffordPolynomialRealize (a + b) G) j =
        if j = k then cliffordPolynomialRealize (a + b) G else 0) ∧
      ∀ z, generalizedTaylorCoefficient (cliffordPolynomialRealize (a + b) G) k z =
        cliffordCoordinates (cliffordPolynomialRealize (a + b) g) z := by
  obtain ⟨G, hm, hG, hc⟩ := exists_generalizedTaylorPolynomial ha hb hD hE
  refine ⟨G, ⟨((cliffordPolynomialRealize_smooth _).cliffordContDiff 2).contDiffOn, fun z _ => ?_⟩,
    generalizedTaylorFunction_cliffordPolynomialRealize ha hb hm hG, fun z => ?_⟩
  · rw [smoothDirac_cliffordPolynomialRealize, show polynomialDirac G = 0 from hm, map_zero]
  · rw [generalizedTaylorCoefficient_cliffordPolynomialRealize ha hb hm hG, hc]

end CliffordAnalysis

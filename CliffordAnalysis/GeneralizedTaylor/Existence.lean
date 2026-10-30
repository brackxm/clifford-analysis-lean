/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.Uniqueness

/-!
# Existence of the polynomial in `T_k` with a given generalized Taylor coefficient

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`, and `Π(k)` the projection onto spherical degree `k`
in `x` alone: for every polynomial `g` monogenic and homogeneous of degree `k` in `x`, there is a
unique polynomial `G`, monogenic in all variables, with `Π(k) G = G` and part of `x`-degree `k`
equal to `g` — the generalized CK extension `GCK(g) = ∑_l c_l x^l ∂_y^l g` — the existence and
uniqueness of [DSS92, II.5.1, Theorem 5.1.3 (ii), p. 268] for polynomials, the source's
`T_k(f) = A` read as the part of `x`-degree `k`. Degree by degree, the part of `x`-degree `k` is a
linear bijection from the polynomials of `T_k` homogeneous of degree `d ≥ k` onto those monogenic
and homogeneous of degree `k` in `x` and of degree `d − k` in `y`.

* `blockProjection_blockPosition_iterate` — `Π(k)(x^l H) = x^l H` for `H` monogenic of degree `k`
  in `x`: `x^l H = ± r^{2⌊l/2⌋} x^{l mod 2} H` is a piece of the Fischer decomposition of the
  block `x`.
* `blockProjection_generalizedCKExtension` — `Π(k) GCK(g) = GCK(g)`: its terms are
  `c_l x^l ∂_y^l g`, and `∂_y^l g` is monogenic of degree `k` in `x`.
* `exists_blockDirac_iterate_eq_zero` — every polynomial is killed by a power of `∂_y`.
* `exists_generalizedTaylorPolynomial` — **existence**: `G = GCK(g)` is monogenic, `Π(k) G = G`,
  and its part of `x`-degree `k` is `g`.
* `eq_of_blockComponent_eq` — **uniqueness**: two monogenic `G`, `G'` kept by `Π(k)` with the same
  part of `x`-degree `k` coincide (`eq_zero_of_blockComponent_le_eq_zero`).
* `existsUnique_generalizedTaylorPolynomial` — both, as `∃!`.
* `generalizedTaylorPolynomialSpace`, `generalizedTaylorLeadingSpace`,
  `generalizedTaylorLeadingEquiv` — **the linear bijection** `G ↦ G_k` from
  `{G homogeneous of degree d, monogenic, Π(k) G = G}` onto
  `{P : ∂ₓ P = 0, Eₓ P = k P, E_y P = (d − k) P}`, `k ≤ d`, with inverse `GCK`
  (`generalizedTaylorLeadingEquiv_symm_apply`).
* `existsUnique_generalizedTaylorPolynomial_scalarMul` — the case `g = P(x, y) A(y)`, `A` a real
  polynomial in `y` alone: scalar polynomials free of `x` commute with `∂ₓ` and `Eₓ`
  (`blockDirac_scalarMul_of_pderiv_eq_zero`, `blockEuler_scalarMul_of_pderiv_eq_zero`,
  `pderiv_rename_natAdd_eq_zero`).

## Deviations from the source

Polynomials only (an analytic coefficient `P(x)A(y)` is
`GeneralizedTaylor/AnalyticCoefficient.lean`), so the source's analytic `A` with values in
`M⁺(p, k; C)` is a polynomial `g`
monogenic and homogeneous of degree `k` in `x` with any dependence on `y`, and `T_k` is read as
the monogenic polynomials kept by `Π(k)`; the coefficient `T_k(G)` is the part of `x`-degree `k`,
not the limit `r^k lim ρ^{−k} G(ρξ, y)`. Uniqueness through
`eq_zero_of_blockComponent_le_eq_zero` rather than the source's induction on the `A_l`; existence
through `generalizedCKExtension` (`Polynomial/GeneralizedCK.lean`), not through a basis of
`M⁺(p, k; C)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

variable {a b : ℕ}

/-- **`Π(k)` keeps `x^l H` for `H` monogenic of degree `k` in `x`**, `0 < a`, `0 < b`:
`x^l H = (−1)^{⌊l/2⌋} r^{2⌊l/2⌋} x^{l mod 2} H` is a piece of the Fischer decomposition of the
block `x` ([DSS92, II.2.2, Remarks 2.2.2 (2), p. 235]). -/
theorem blockProjection_blockPosition_iterate (ha : 0 < a) (hb : 0 < b) (k l : ℕ)
    {H : CliffordPolynomial (a + b)}
    (hH : H ∈ blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k) :
    blockProjection (twoBlocks a b) 0 k ((blockPosition (firstBlock a b))^[l] H) =
      (blockPosition (firstBlock a b))^[l] H := by
  have h := blockPositionProd_finRange_eq (fun _ : Fin 1 => twoBlocks a b 0) (fun _ => l) H
  have h1 : blockPositionProd (fun _ : Fin 1 => twoBlocks a b 0) (fun _ => l) (List.finRange 1) H =
      (blockPosition (firstBlock a b))^[l] H := by
    simp only [List.finRange_succ, List.finRange_zero, List.map_nil, blockPositionProd]
    rfl
  rw [h1] at h
  rw [h, map_smul, blockProjection, polyaxialProjection_piece (singleBlock_disjoint _)
    (fun _ => twoBlocks_nonempty ha hb 0) _ _ _ _ hH]
  simp only [↓reduceIte]

/-- **`Π(k)` keeps the generalized CK extension**, `0 < a`, `0 < b`: for `g` with `∂ₓ g = 0` and
`Eₓ g = k g`, `Π(k) GCK(g) = GCK(g)`, the terms `c_l x^l ∂_y^l g` having `∂_y^l g` monogenic of
degree `k` in `x` ([DSS92, II.5.1, Theorem 5.1.3 (ii), p. 268]: `GCK(g) ∈ T_k`). -/
theorem blockProjection_generalizedCKExtension (ha : 0 < a) (hb : 0 < b) {k N : ℕ}
    {g : CliffordPolynomial (a + b)} (hD : blockDirac (firstBlock a b) g = 0)
    (hE : blockEuler (firstBlock a b) g = (k : ℝ) • g) :
    blockProjection (twoBlocks a b) 0 k (generalizedCKExtension (firstBlock a b) (secondBlock a b)
        k N g) =
      generalizedCKExtension (firstBlock a b) (secondBlock a b) k N g := by
  have hd := (firstBlock_disjoint_secondBlock (a := a) (b := b))
  rw [generalizedCKExtension, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, blockProjection_blockPosition_iterate ha hb k l fun _ =>
    ⟨blockDirac_blockDirac_iterate_eq_zero hd hD l, blockEuler_blockDirac_iterate hd hE l⟩]

/-- **Every polynomial is killed by a power of `∂_y`**: `∂_y^{D+1} g = 0` with `D` its degree in
`y`. -/
theorem exists_blockDirac_iterate_eq_zero (T : Finset (Fin (a + b)))
    (g : CliffordPolynomial (a + b)) : ∃ N, (blockDirac T)^[N + 1] g = 0 := by
  obtain ⟨D, hD⟩ := exists_blockComponent_eq_zero T g
  refine ⟨D, ?_⟩
  rw [← sum_blockComponent hD, ← Module.End.pow_apply, map_sum]
  refine Finset.sum_eq_zero fun e he => ?_
  rw [Module.End.pow_apply]
  exact blockDirac_iterate_eq_zero (blockEuler_blockComponent T e g)
    (by exact_mod_cast Finset.mem_range_succ_iff.1 he)

/-- **Existence of the polynomial of `T_k` with a given coefficient** ([DSS92, II.5.1, Theorem 5.1.3
(ii), p. 268], for polynomials), `0 < a`, `0 < b`: for `g` monogenic and homogeneous of degree `k`
in `x`, its generalized CK extension `G` is monogenic, `Π(k) G = G`, and the part of `x`-degree `k`
of `G` is `g`. -/
theorem exists_generalizedTaylorPolynomial (ha : 0 < a) (hb : 0 < b) {k : ℕ}
    {g : CliffordPolynomial (a + b)} (hD : blockDirac (firstBlock a b) g = 0)
    (hE : blockEuler (firstBlock a b) g = (k : ℝ) • g) :
    ∃ G : CliffordPolynomial (a + b), PolynomialMonogenic G ∧
      blockProjection (twoBlocks a b) 0 k G = G ∧ blockComponent (firstBlock a b) k G = g := by
  have hd := (firstBlock_disjoint_secondBlock (a := a) (b := b))
  obtain ⟨N, hN⟩ := exists_blockDirac_iterate_eq_zero (secondBlock a b) g
  exact ⟨generalizedCKExtension (firstBlock a b) (secondBlock a b) k N g,
    polynomialDirac_generalizedCKExtension hd firstBlock_union_secondBlock
        (twoBlocks_nonempty ha hb 0) hD hE
      hN, blockProjection_generalizedCKExtension ha hb hD hE,
          blockComponent_generalizedCKExtension_self hd hE⟩

theorem polynomialMonogenic_sub {n : ℕ} {G G' : CliffordPolynomial n} (hG : PolynomialMonogenic G)
    (hG' : PolynomialMonogenic G') : PolynomialMonogenic (G - G') := by
  rw [PolynomialMonogenic, ← polynomialDiracLinearMap_apply, map_sub,
    polynomialDiracLinearMap_apply,
    polynomialDiracLinearMap_apply, hG, hG', sub_zero]

/-- **Uniqueness** ([DSS92, II.5.1, Theorem 5.1.3 (ii), p. 268], for polynomials), `0 < a`, `0 < b`:
two monogenic polynomials kept by `Π(k)` with the same part of `x`-degree `k` coincide. -/
theorem eq_of_blockComponent_eq (ha : 0 < a) (hb : 0 < b) {k : ℕ}
    {G G' : CliffordPolynomial (a + b)}
    (hm : PolynomialMonogenic G) (hm' : PolynomialMonogenic G')
    (hG : blockProjection (twoBlocks a b) 0 k G = G)
    (hG' : blockProjection (twoBlocks a b) 0 k G' = G')
    (h : blockComponent (firstBlock a b) k G = blockComponent (firstBlock a b) k G') : G = G' := by
  refine sub_eq_zero.1 (eq_zero_of_blockComponent_le_eq_zero ha hb (k := k)
    (by rw [map_sub, hG, hG']) (polynomialMonogenic_sub hm hm') fun e he => ?_)
  rw [map_sub, sub_eq_zero]
  rcases he.lt_or_eq with he | rfl
  · have h1 := blockComponent_blockProjection_eq_zero ha hb he G
    have h2 := blockComponent_blockProjection_eq_zero ha hb he G'
    rw [hG] at h1
    rw [hG'] at h2
    rw [h1, h2]
  · exact h

/-- **Theorem 5.1.3 (ii) for polynomials** ([DSS92, II.5.1, Theorem 5.1.3 (ii), p. 268]),
`0 < a`, `0 < b`: for `g` monogenic and homogeneous of degree `k` in `x` there is a unique monogenic
polynomial `G` with `Π(k) G = G` and part of `x`-degree `k` equal to `g`. -/
theorem existsUnique_generalizedTaylorPolynomial (ha : 0 < a) (hb : 0 < b) {k : ℕ}
    {g : CliffordPolynomial (a + b)} (hD : blockDirac (firstBlock a b) g = 0)
    (hE : blockEuler (firstBlock a b) g = (k : ℝ) • g) :
    ∃! G : CliffordPolynomial (a + b), PolynomialMonogenic G ∧
      blockProjection (twoBlocks a b) 0 k G = G ∧ blockComponent (firstBlock a b) k G = g := by
  obtain ⟨G, hG⟩ := exists_generalizedTaylorPolynomial ha hb hD hE
  exact ⟨G, hG, fun G' hG' => eq_of_blockComponent_eq ha hb hG'.1 hG.1 hG'.2.1 hG.2.1
    (hG'.2.2.trans hG.2.2.symm)⟩

/-! ## The linear bijection, degree by degree -/

/-- The polynomials of `T_k` homogeneous of degree `d`: monogenic, homogeneous of degree `d`, and
kept by `Π(k)`. -/
def generalizedTaylorPolynomialSpace (a b k d : ℕ) : Submodule ℝ (CliffordPolynomial (a + b)) where
  carrier := {G | G ∈ homogeneousCliffordSubmodule (a + b) d ∧ PolynomialMonogenic G ∧
    blockProjection (twoBlocks a b) 0 k G = G}
  add_mem' {G G'} (hG : _ ∧ _ ∧ _) (hG' : _ ∧ _ ∧ _) := ⟨add_mem hG.1 hG'.1, by
    rw [PolynomialMonogenic, ← polynomialDiracLinearMap_apply, map_add,
      polynomialDiracLinearMap_apply, polynomialDiracLinearMap_apply, hG.2.1, hG'.2.1, add_zero],
    by rw [map_add, hG.2.2, hG'.2.2]⟩
  zero_mem' := ⟨zero_mem _, by
    rw [PolynomialMonogenic, ← polynomialDiracLinearMap_apply, map_zero], map_zero _⟩
  smul_mem' c G (hG : _ ∧ _ ∧ _) := ⟨Submodule.smul_of_tower_mem _ c hG.1, by
    rw [PolynomialMonogenic, ← polynomialDiracLinearMap_apply, map_smul,
      polynomialDiracLinearMap_apply, hG.2.1, smul_zero], by rw [map_smul, hG.2.2]⟩

theorem mem_generalizedTaylorPolynomialSpace {k d : ℕ} {G : CliffordPolynomial (a + b)} :
    G ∈ generalizedTaylorPolynomialSpace a b k d ↔
      G ∈ homogeneousCliffordSubmodule (a + b) d ∧ PolynomialMonogenic G ∧
        blockProjection (twoBlocks a b) 0 k G = G := Iff.rfl

/-- The possible coefficients of degree `d`: the polynomials monogenic and homogeneous of degree `k`
in `x` and homogeneous of degree `d − k` in `y`. -/
def generalizedTaylorLeadingSpace (a b k d : ℕ) : Submodule ℝ (CliffordPolynomial (a + b)) where
  carrier := {P | blockDirac (firstBlock a b) P = 0 ∧ blockEuler (firstBlock a b) P = (k : ℝ) • P ∧
    blockEuler (secondBlock a b) P = ((d - k : ℕ) : ℝ) • P}
  add_mem' {P Q} (hP : _ ∧ _ ∧ _) (hQ : _ ∧ _ ∧ _) := ⟨by rw [map_add, hP.1, hQ.1, add_zero],
    by rw [map_add, hP.2.1, hQ.2.1, smul_add], by rw [map_add, hP.2.2, hQ.2.2, smul_add]⟩
  zero_mem' := ⟨map_zero _, by rw [map_zero, smul_zero], by rw [map_zero, smul_zero]⟩
  smul_mem' c P (hP : _ ∧ _ ∧ _) := ⟨by rw [map_smul, hP.1, smul_zero],
    by rw [map_smul, hP.2.1, smul_comm],
    by rw [map_smul, hP.2.2, smul_comm]⟩

theorem mem_generalizedTaylorLeadingSpace {k d : ℕ} {P : CliffordPolynomial (a + b)} :
    P ∈ generalizedTaylorLeadingSpace a b k d ↔
      blockDirac (firstBlock a b) P = 0 ∧ blockEuler (firstBlock a b) P = (k : ℝ) • P ∧
        blockEuler (secondBlock a b) P = ((d - k : ℕ) : ℝ) • P := Iff.rfl

/-- The part of `x`-degree `k` of a polynomial of `T_k` homogeneous of degree `d ≥ k` is monogenic
and homogeneous of degree `k` in `x` and homogeneous of degree `d − k` in `y`. -/
theorem blockComponent_mem_generalizedTaylorLeadingSpace (ha : 0 < a) (hb : 0 < b) {k d : ℕ}
    (hkd : k ≤ d) {G : CliffordPolynomial (a + b)}
    (hG : G ∈ generalizedTaylorPolynomialSpace a b k d) :
    blockComponent (firstBlock a b) k G ∈ generalizedTaylorLeadingSpace a b k d := by
  obtain ⟨h1, -, h3⟩ := mem_generalizedTaylorPolynomialSpace.1 hG
  have hmem := blockComponent_blockProjection_self_mem ha hb k G
  rw [h3] at hmem
  exact mem_generalizedTaylorLeadingSpace.2
    ⟨(hmem 0).1, (hmem 0).2, blockEuler_secondBlock_blockComponent hkd h1⟩

/-- The generalized CK extension of a coefficient of degree `d` is a polynomial of `T_k`
homogeneous of degree `d`. -/
theorem generalizedCKExtension_mem_generalizedTaylorPolynomialSpace (ha : 0 < a) (hb : 0 < b)
    {k d : ℕ}
    (hkd : k ≤ d) {P : CliffordPolynomial (a + b)}
    (hP : P ∈ generalizedTaylorLeadingSpace a b k d) :
    generalizedCKExtension (firstBlock a b) (secondBlock a b) k (d - k) P ∈
      generalizedTaylorPolynomialSpace a b k d := by
  have hd := (firstBlock_disjoint_secondBlock (a := a) (b := b))
  obtain ⟨hD, hE, hET⟩ := mem_generalizedTaylorLeadingSpace.1 hP
  have hET' : blockEuler (secondBlock a b) P = ((d : ℝ) - k) • P := by
    rw [hET, Nat.cast_sub hkd]
  refine mem_generalizedTaylorPolynomialSpace.2 ⟨mem_homogeneous_of_polynomialEuler_eq ?_,
    polynomialDirac_generalizedCKExtension hd firstBlock_union_secondBlock
        (twoBlocks_nonempty ha hb 0) hD hE
      (blockDirac_iterate_eq_zero hET le_rfl), blockProjection_generalizedCKExtension ha hb hD hE⟩
  rw [polynomialEuler_eq_blockEuler_add hd firstBlock_union_secondBlock]
  exact blockEuler_add_generalizedCKExtension hd hE hET'

/-- The part of `x`-degree `k`, from the polynomials of `T_k` homogeneous of degree `d ≥ k` to the
coefficients of degree `d`. -/
def generalizedTaylorLeadingMap (ha : 0 < a) (hb : 0 < b) {k d : ℕ} (hkd : k ≤ d) :
    generalizedTaylorPolynomialSpace a b k d →ₗ[ℝ] generalizedTaylorLeadingSpace a b k d :=
  LinearMap.codRestrict _ ((blockComponent (firstBlock a b) k).comp
    (generalizedTaylorPolynomialSpace a b k d).subtype)
    fun G => blockComponent_mem_generalizedTaylorLeadingSpace ha hb hkd G.2

theorem generalizedTaylorLeadingMap_apply (ha : 0 < a) (hb : 0 < b) {k d : ℕ} (hkd : k ≤ d)
    (G : generalizedTaylorPolynomialSpace a b k d) :
    (generalizedTaylorLeadingMap ha hb hkd G : CliffordPolynomial (a + b)) =
      blockComponent (firstBlock a b) k G := rfl

/-- **The part of `x`-degree `k` is a bijection** ([DSS92, II.5.1, Theorem 5.1.3 (ii), p. 268], for
polynomials, degree by degree), `0 < a`, `0 < b`, `k ≤ d`: from the polynomials of `T_k` homogeneous
of degree `d` onto those monogenic and homogeneous of degree `k` in `x` and of degree `d − k` in
`y`. -/
theorem generalizedTaylorLeadingMap_bijective (ha : 0 < a) (hb : 0 < b) {k d : ℕ} (hkd : k ≤ d) :
    Function.Bijective (generalizedTaylorLeadingMap ha hb hkd) := by
  refine ⟨fun G G' h => Subtype.ext ?_, fun P => ?_⟩
  · obtain ⟨-, hm, hG⟩ := mem_generalizedTaylorPolynomialSpace.1 G.2
    obtain ⟨-, hm', hG'⟩ := mem_generalizedTaylorPolynomialSpace.1 G'.2
    exact eq_of_blockComponent_eq ha hb hm hm' hG hG' (congrArg Subtype.val h)
  · refine ⟨⟨_, generalizedCKExtension_mem_generalizedTaylorPolynomialSpace ha hb hkd P.2⟩,
      Subtype.ext ?_⟩
    rw [generalizedTaylorLeadingMap_apply]
    exact blockComponent_generalizedCKExtension_self
        (firstBlock_disjoint_secondBlock (a := a) (b := b))
      (mem_generalizedTaylorLeadingSpace.1 P.2).2.1

/-- **The linear equivalence** `G ↦ G_k` between the polynomials of `T_k` homogeneous of degree `d`
and the coefficients of degree `d` ([DSS92, II.5.1, Theorem 5.1.3 (ii), p. 268], for polynomials),
`0 < a`, `0 < b`, `k ≤ d`. -/
def generalizedTaylorLeadingEquiv (ha : 0 < a) (hb : 0 < b) {k d : ℕ} (hkd : k ≤ d) :
    generalizedTaylorPolynomialSpace a b k d ≃ₗ[ℝ] generalizedTaylorLeadingSpace a b k d :=
  LinearEquiv.ofBijective _ (generalizedTaylorLeadingMap_bijective ha hb hkd)

theorem generalizedTaylorLeadingEquiv_apply (ha : 0 < a) (hb : 0 < b) {k d : ℕ} (hkd : k ≤ d)
    (G : generalizedTaylorPolynomialSpace a b k d) :
    (generalizedTaylorLeadingEquiv ha hb hkd G : CliffordPolynomial (a + b)) =
      blockComponent (firstBlock a b) k G := rfl

/-- **The inverse is the generalized CK extension**: `GCK(P) = ∑_{l ≤ d−k} c_l x^l ∂_y^l P`. -/
theorem generalizedTaylorLeadingEquiv_symm_apply (ha : 0 < a) (hb : 0 < b) {k d : ℕ} (hkd : k ≤ d)
    (P : generalizedTaylorLeadingSpace a b k d) :
    ((generalizedTaylorLeadingEquiv ha hb hkd).symm P : CliffordPolynomial (a + b)) =
      generalizedCKExtension (firstBlock a b) (secondBlock a b) k (d - k) P := by
  have h : (generalizedTaylorLeadingEquiv ha hb hkd).symm P =
      ⟨_, generalizedCKExtension_mem_generalizedTaylorPolynomialSpace ha hb hkd P.2⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (blockComponent_generalizedCKExtension_self
      (firstBlock_disjoint_secondBlock (a := a) (b := b))
      (mem_generalizedTaylorLeadingSpace.1 P.2).2.1).symm
  rw [h]

/-! ## Products `P(x) A(y)` -/

/-- A scalar polynomial free of the variables of `S` commutes with `E_S`. -/
theorem blockEuler_scalarMul_of_pderiv_eq_zero {n : ℕ} (S : Finset (Fin n))
    {g : MvPolynomial (Fin n) ℝ} (hg : ∀ i ∈ S, MvPolynomial.pderiv i g = 0)
    (F : CliffordPolynomial n) :
    blockEuler S (polynomialScalarMul g F) = polynomialScalarMul g (blockEuler S F) := by
  rw [blockEuler_apply, blockEuler_apply, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [polynomialPartialDerivative_scalarMul, hg i hi, polynomialScalarMul_zero, zero_add,
    polynomialScalarMul_coordinateMultiplication]

/-- A scalar polynomial free of the variables of `S` commutes with `∂_{x_S}`. -/
theorem blockDirac_scalarMul_of_pderiv_eq_zero {n : ℕ} (S : Finset (Fin n))
    {g : MvPolynomial (Fin n) ℝ} (hg : ∀ i ∈ S, MvPolynomial.pderiv i g = 0)
    (F : CliffordPolynomial n) :
    blockDirac S (polynomialScalarMul g F) = polynomialScalarMul g (blockDirac S F) := by
  rw [blockDirac_scalarMul, Finset.sum_eq_zero fun i hi => by
    rw [hg i hi, polynomialScalarMul_zero, smul_zero], add_zero]

/-- A polynomial `A(y)` in the variables of the second block is free of those of the first. -/
theorem pderiv_rename_natAdd_eq_zero (B : MvPolynomial (Fin b) ℝ) {i : Fin (a + b)}
    (hi : i ∈ firstBlock a b) :
    MvPolynomial.pderiv i (MvPolynomial.rename (Fin.natAdd a) B) = 0 := by
  induction B using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.rename_C, MvPolynomial.pderiv_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p j hp =>
      have hne : i ≠ Fin.natAdd a j := fun h => natAdd_not_mem_firstBlock j (h ▸ hi)
      rw [map_mul, MvPolynomial.rename_X, Derivation.leibniz, hp,
        MvPolynomial.pderiv_X_of_ne hne.symm, smul_zero, smul_zero, add_zero]

/-- **Theorem 5.1.3 (ii) for `P(x) A(y)`** ([DSS92, II.5.1, Theorem 5.1.3 (ii), p. 268], for
polynomials), `0 < a`, `0 < b`: for `P` monogenic and homogeneous of degree `k` in `x` and a real
polynomial `A(y)`, there is a unique monogenic polynomial `G` with `Π(k) G = G` and part of
`x`-degree `k` equal to `P(x, y) A(y)`, its generalized CK extension. -/
theorem existsUnique_generalizedTaylorPolynomial_scalarMul (ha : 0 < a) (hb : 0 < b) {k : ℕ}
    {P : CliffordPolynomial (a + b)}
    (hP : P ∈ blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k)
    (B : MvPolynomial (Fin b) ℝ) :
    ∃! G : CliffordPolynomial (a + b), PolynomialMonogenic G ∧
      blockProjection (twoBlocks a b) 0 k G = G ∧
        blockComponent (firstBlock a b) k G =
          polynomialScalarMul (MvPolynomial.rename (Fin.natAdd a) B) P := by
  have hA : ∀ i ∈ firstBlock a b,
      MvPolynomial.pderiv i (MvPolynomial.rename (Fin.natAdd a) B) = 0 :=
    fun i hi => pderiv_rename_natAdd_eq_zero B hi
  have hD : blockDirac (firstBlock a b) P = 0 := (hP 0).1
  have hE : blockEuler (firstBlock a b) P = (k : ℝ) • P := (hP 0).2
  refine existsUnique_generalizedTaylorPolynomial ha hb ?_ ?_
  · rw [blockDirac_scalarMul_of_pderiv_eq_zero _ hA, hD, map_zero]
  · rw [blockEuler_scalarMul_of_pderiv_eq_zero _ hA, hE, LinearMap.map_smul_of_tower]

end CliffordAnalysis

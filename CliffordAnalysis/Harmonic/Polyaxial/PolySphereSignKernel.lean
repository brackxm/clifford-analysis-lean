/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.PolySphereMonogenicKernel

/-!
# The integral representation of `P^σ_{(k)}` and `Π_{(k)}` on a product of spheres

[DSS92, II.2.2, (2.2)–(2.3), p. 232] defines `P^σ_{(k)} f(ω) = ω^σ P⁰_{(k)}(ω̄^σ f)(ω)`,
`ω^σ = ω_1^{σ_1} ⋯ ω_n^{σ_n}`, and `Π_{(k)} = ∑_σ P^σ_{(k)}`; II.2.3.2, (2.4)–(2.5), p. 236,
are the same formulas at fixed radii. With the integral form of `P⁰_{(k)}`
(`Harmonic/Polyaxial/PolySphereMonogenicKernel.lean`, kernel `K_{(k)}`), this file proves on restrictions
of polynomials

  `(Π^σ_{(k)} f)(ω) = ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(η) dΣ(η)`,
  `(Π_{(k)} f)(ω) = ∑_σ ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(η) dΣ(η)`,

and that these are the orthogonal projections onto `M^σ_{(k)}` and `M_{(k)}` in `L₂(S; V)`.

* `polySphereVec`, `polySphereSign` — `ω_j = ∑_{i ∈ M_j} ω_i e_i` and `ω^σ` in `Cl_{0,m}`;
  `polySphereRestrict_blockPositionMonomial`: `(x^σ G)|_S = ω^σ G|_S`.
* `polySphereVec_mul_self`, `polySphereSign_mul_cliffordConj` — `ω_j² = −1` and
  `ω^σ ω̄^σ = 1` on `S`.
* `exists_cliffordConj_polySphereSign_mul_blockPositionMonomial` — `ω̄^σ ω^τ G(ω) =
  ±ω^{τ+σ} G(ω)` on `S` (`τ + σ` mod 2), from the sign rule (2.8) of [DSS92, II.2.3.4, p. 238]
  (`blockPosition_blockPositionMonomial_of_false`, `…_of_true`).
* `cliffordCoordIntegral_polySphereMonogenicKernel_mul_cliffordConj_polySphereSign` — for
  `P ∈ M⁺_{(l)}`, `∫_S K_{(k)}(ω, η) η̄^σ η^τ P(η) dΣ(η) = [τ = σ, (l) = (k)] ω̄^σ ω^τ P(ω)`.
* `polySphereSign_mul_cliffordCoordIntegral_polySphereMonogenicKernel` — **(2.2)**:
  `ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(η) dΣ(η) = (Π^σ_{(k)} f)(ω)` (`polyaxialSignProjection`).
* `sum_polySphereSign_mul_cliffordCoordIntegral_polySphereMonogenicKernel` — **(2.3)**:
  `∑_σ ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(η) dΣ(η) = (Π_{(k)} f)(ω)`, whose class is the orthogonal
  projection of `f|_S` onto `M_{(k)}`.
* `exists_polySphereSign_mul_cliffordCoordIntegral_eq_starProjection` — the integral is
  `ω^σ P(ω)`, `P ∈ M⁺_{(k)}`, and the class of `(x^σ P)|_S` is the orthogonal projection of
  `f|_S` onto `M^σ_{(k)}`.

## Deviations from the source

As in `Harmonic/Polyaxial/PolySphereMonogenicKernel.lean`: `V = Cl_{0,m}`, the kernels `K_k` include the
factor `σ(S^{m_j−1})⁻¹`, `2k_j + m_j − 2 ≠ 0`, and the representation is proved on restrictions
of polynomials, not on all of `L₂(S; V)`. The conjugate `ω̄^σ` is the Clifford conjugate of
`ω^σ`, as the bar of the source. (2.4)–(2.5) are the same formulas at radii `r_j`, where `f` is
replaced by `f(r_1·, …, r_n·)`; they are not restated.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

/-- Realizing `c • G`, `c ∈ Cl_{0,n}`, multiplies the values by `c` on the left. -/
theorem cliffordPolynomialRealize_cliffordSmul {n : ℕ} (c : EuclideanCliffordAlgebra n)
    (G : CliffordPolynomial n) (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (c • G) x = c * cliffordPolynomialRealize n G x := by
  induction G using TensorProduct.inductionOn with
  | tmul a p =>
      rw [TensorProduct.smul_tmul']
      change cliffordPolynomialRealize n (CliffordPolynomial.tmul _ _) x =
        c * cliffordPolynomialRealize n (CliffordPolynomial.tmul _ _) x
      rw [cliffordPolynomialRealize_tmul, cliffordPolynomialRealize_tmul, smul_eq_mul,
        mul_smul_comm]
  | add F G hF hG => simp only [smul_add, map_add, Pi.add_apply, hF, hG, mul_add]

/-- A product `a_1 ⋯ a_r` of elements with `a ā = 1` has the same property. -/
theorem list_prod_mul_cliffordConj {n : ℕ} :
    ∀ L : List (EuclideanCliffordAlgebra n), (∀ a ∈ L, a * cliffordConj a = 1) →
      L.prod * cliffordConj L.prod = 1
  | [], _ => by simp [cliffordConj_one]
  | a :: L, h => by
      rw [List.prod_cons, cliffordConj_mul, mul_assoc, ← mul_assoc L.prod,
        list_prod_mul_cliffordConj L fun b hb => h b (List.mem_cons_of_mem _ hb), one_mul,
        h a List.mem_cons_self]

/-- The conjugate of a product is the reversed product of the conjugates. -/
theorem cliffordConj_list_prod_eq_reverse {n : ℕ} :
    ∀ L : List (EuclideanCliffordAlgebra n),
      cliffordConj L.prod = (L.map cliffordConj).reverse.prod
  | [] => by simp [cliffordConj_one]
  | a :: L => by
      rw [List.prod_cons, cliffordConj_mul, cliffordConj_list_prod_eq_reverse L, List.map_cons,
        List.reverse_cons, List.prod_append, List.prod_singleton]

variable {N : ℕ} {m : Fin N → ℕ}

variable (m) in
/-- **`ω_j` in `Cl_{0,m}`**: the vector variable `x_j = ∑_{i ∈ M_j} e_i x_i` of the block `j` at
`ω ∈ S`. -/
def polySphereVec (j : Fin N) (ω : PolySphere m) : EuclideanCliffordAlgebra (polyDim m) :=
  ∑ i ∈ polyBlock m j, polySpherePoint m ω i • euclideanCliffordGenerator i

variable (m) in
/-- **`ω^σ = ω_1^{σ_1} ⋯ ω_N^{σ_N}`** ([DSS92, II.2.2, p. 231]) at `ω ∈ S`. -/
def polySphereSign (σ : Fin N → Bool) (ω : PolySphere m) : EuclideanCliffordAlgebra (polyDim m) :=
  (List.ofFn fun j => if σ j then polySphereVec m j ω else 1).prod

/-- On `S`, `x_j G` restricts to `ω_j G(ω)`. -/
theorem polySphereRestrict_blockPosition (j : Fin N) (G : CliffordPolynomial (polyDim m))
    (ω : PolySphere m) :
    polySphereRestrict (blockPosition (polyBlock m j) G) ω =
      polySphereVec m j ω * polySphereRestrict G ω := by
  simp only [polySphereRestrict, blockPosition_apply, map_sum, Finset.sum_apply, polySphereVec,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cliffordPolynomialRealize_cliffordSmul,
    cliffordPolynomialRealize_polynomialCoordinateMultiplication, mul_smul_comm, smul_mul_assoc]

/-- On `S`, `x^σ G` restricts to `ω^σ G(ω)`. -/
theorem polySphereRestrict_blockPositionMonomial (σ : Fin N → Bool)
    (G : CliffordPolynomial (polyDim m)) (ω : PolySphere m) :
    polySphereRestrict (blockPositionMonomial (polyBlock m) σ G) ω =
      polySphereSign m σ ω * polySphereRestrict G ω := by
  have h : ∀ L : List (Fin N), polySphereRestrict
      (blockPositionProd (polyBlock m) (fun j => (σ j).toNat) L G) ω =
      (L.map fun j => if σ j then polySphereVec m j ω else 1).prod * polySphereRestrict G ω := by
    intro L
    induction L with
    | nil => simp [blockPositionProd]
    | cons j L ih =>
        rw [blockPositionProd, List.map_cons, List.prod_cons, mul_assoc, ← ih]
        cases σ j
        · simp
        · simp [polySphereRestrict_blockPosition]
  rw [blockPositionMonomial, h, polySphereSign, List.ofFn_eq_map]

/-- `1` restricts to `1`. -/
theorem polySphereRestrict_one (ω : PolySphere m) :
    polySphereRestrict (1 : CliffordPolynomial (polyDim m)) ω = 1 := by
  change cliffordPolynomialRealize _ (CliffordPolynomial.tmul 1 1) _ = 1
  rw [cliffordPolynomialRealize_tmul, map_one, one_smul]

/-- **`ω_j² = −1`** on `S`. -/
theorem polySphereVec_mul_self (j : Fin N) (ω : PolySphere m) :
    polySphereVec m j ω * polySphereVec m j ω = -1 := by
  have h := congrArg (fun G => polySphereRestrict G ω)
    (blockPosition_blockPosition_self_eq_scalarMul (polyBlock m j) 1)
  simp only [polySphereRestrict_blockPosition, polySphereRestrict_one, mul_one] at h
  rw [h, polySphereRestrict, map_neg, Pi.neg_apply, cliffordPolynomialRealize_polynomialScalarMul,
    eval_polySpherePoint_blockRadiusSq, one_smul]
  exact congrArg _ (polySphereRestrict_one ω)

/-- `ω̄_j = −ω_j`. -/
theorem cliffordConj_polySphereVec (j : Fin N) (ω : PolySphere m) :
    cliffordConj (polySphereVec m j ω) = -polySphereVec m j ω := by
  simp only [polySphereVec, map_sum, map_smul, cliffordConj_generator, smul_neg,
    Finset.sum_neg_distrib]

/-- **`ω^σ ω̄^σ = 1`** on `S`. -/
theorem polySphereSign_mul_cliffordConj (σ : Fin N → Bool) (ω : PolySphere m) :
    polySphereSign m σ ω * cliffordConj (polySphereSign m σ ω) = 1 := by
  refine list_prod_mul_cliffordConj _ fun a ha => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
  split_ifs
  · rw [cliffordConj_polySphereVec, mul_neg, polySphereVec_mul_self, neg_neg]
  · rw [cliffordConj_one, one_mul]

/-- **`ω_j` on `ω^τ G(ω)`** ([DSS92, II.2.3.4, (2.8), p. 238]): on `S`,
`ω_j ω^τ G(ω) = ±ω^{τ'} G(ω)`, `τ'` the flip of `τ` at `j`, with a sign independent of `ω`. -/
theorem exists_polySphereVec_mul_blockPositionMonomial (j : Fin N) (τ : Fin N → Bool)
    (G : CliffordPolynomial (polyDim m)) :
    ∃ ε : ℝ, ∀ ω, polySphereVec m j ω *
        polySphereRestrict (blockPositionMonomial (polyBlock m) τ G) ω =
      ε • polySphereRestrict (blockPositionMonomial (polyBlock m) (Function.update τ j (!τ j)) G)
        ω := by
  have hdisj : ∀ j j', j ≠ j' → Disjoint (polyBlock m j) (polyBlock m j') :=
    fun j j' h => polyBlock_disjoint m j j' h
  cases hτ : τ j
  · refine ⟨(-1 : ℝ) ^ blockSignExponent τ j, fun ω => ?_⟩
    rw [← polySphereRestrict_blockPosition,
      blockPosition_blockPositionMonomial_of_false (polyBlock m) hdisj hτ, polySphereRestrict,
      map_smul, Pi.smul_apply]
    rfl
  · refine ⟨-(-1 : ℝ) ^ blockSignExponent τ j, fun ω => ?_⟩
    rw [← polySphereRestrict_blockPosition,
      blockPosition_blockPositionMonomial_of_true (polyBlock m) hdisj hτ, polySphereRestrict,
      map_smul, Pi.smul_apply, cliffordPolynomialRealize_polynomialScalarMul,
      eval_polySpherePoint_blockRadiusSq, one_smul]
    rfl

/-- **`ω̄^σ ω^τ G(ω) = ±ω^{τ + σ} G(ω)`** on `S`, `τ + σ` taken mod 2 (`xor`), with a sign
independent of `ω`. -/
theorem exists_cliffordConj_polySphereSign_mul_blockPositionMonomial (σ τ : Fin N → Bool)
    (G : CliffordPolynomial (polyDim m)) :
    ∃ ε : ℝ, ∀ ω, cliffordConj (polySphereSign m σ ω) *
        polySphereRestrict (blockPositionMonomial (polyBlock m) τ G) ω =
      ε • polySphereRestrict (blockPositionMonomial (polyBlock m) (fun i => xor (τ i) (σ i)) G)
        ω := by
  have key : ∀ L : List (Fin N), L.Nodup → ∀ τ : Fin N → Bool, ∃ ε : ℝ, ∀ ω,
      (L.map fun j => cliffordConj (if σ j then polySphereVec m j ω else 1)).reverse.prod *
          polySphereRestrict (blockPositionMonomial (polyBlock m) τ G) ω =
        ε • polySphereRestrict (blockPositionMonomial (polyBlock m)
          (fun i => xor (τ i) (σ i && decide (i ∈ L))) G) ω := by
    intro L
    induction L with
    | nil => exact fun _ τ => ⟨1, fun ω => by simp⟩
    | cons j L ih =>
        intro hL τ
        obtain ⟨hjL, hL⟩ := List.nodup_cons.1 hL
        simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
          mul_assoc]
        cases hσ : σ j
        · obtain ⟨ε, hε⟩ := ih hL τ
          refine ⟨ε, fun ω => ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte, cliffordConj_one, one_mul, hε]
          congr 3
          funext i
          by_cases hi : i = j
          · subst hi
            simp [hσ]
          · simp [hi]
        · obtain ⟨ε₁, hε₁⟩ := exists_polySphereVec_mul_blockPositionMonomial j τ G
          obtain ⟨ε₂, hε₂⟩ := ih hL (Function.update τ j (!τ j))
          refine ⟨-ε₁ * ε₂, fun ω => ?_⟩
          simp only [↓reduceIte, cliffordConj_polySphereVec, neg_mul, hε₁, mul_neg,
            mul_smul_comm, hε₂, smul_smul, neg_smul]
          congr 4
          funext i
          by_cases hi : i = j
          · subst hi
            simp [hσ, hjL]
          · simp [hi]
  obtain ⟨ε, hε⟩ := key (List.finRange N) (List.nodup_finRange N) τ
  refine ⟨ε, fun ω => ?_⟩
  rw [polySphereSign, cliffordConj_list_prod_eq_reverse, List.ofFn_eq_map, List.map_map]
  simp only [Function.comp_def]
  simpa using hε ω

/-! ## Continuity -/

/-- `ω ↦ ω_j` has continuous coordinates. -/
theorem continuous_coord_polySphereVec (j : Fin N) :
    Continuous fun ω => euclideanCliffordCoordinateEquiv (polyDim m) (polySphereVec m j ω) := by
  simp only [polySphereVec, map_sum, map_smul]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (continuous_polySpherePoint m)).smul continuous_const

/-- `ω ↦ ω^σ` has continuous coordinates. -/
theorem continuous_coord_polySphereSign (σ : Fin N → Bool) :
    Continuous fun ω => euclideanCliffordCoordinateEquiv (polyDim m) (polySphereSign m σ ω) :=
  continuous_coord_ofFn_prod _ fun j => by
    by_cases h : σ j
    · simpa only [h, ↓reduceIte] using continuous_coord_polySphereVec j
    · simpa only [h, Bool.false_eq_true, ↓reduceIte] using continuous_const

/-- Conjugation preserves continuity of the coordinates. -/
theorem continuous_coord_cliffordConj {M : ℕ} {X : Type*} [TopologicalSpace X]
    {F : X → EuclideanCliffordAlgebra M}
    (hF : Continuous fun x => euclideanCliffordCoordinateEquiv M (F x)) :
    Continuous fun x => euclideanCliffordCoordinateEquiv M (cliffordConj (F x)) := by
  simp only [← cliffordConjCoordinates_apply]
  exact (cliffordConjCoordinates M).continuous.comp hF

/-! ## The kernel form of `P^σ_{(k)}` -/

/-- **`K_{(k)}` against `ω̄^σ ω^τ P`**, `P ∈ M⁺_{(l)}`: `ω̄^σ ω^τ P(ω) = ±ω^{τ + σ} P(ω)`, which
`K_{(k)}` reproduces if `τ = σ` and `(l) = (k)` and annihilates otherwise:
`∫_S K_{(k)}(ω, η) η̄^σ η^τ P(η) dΣ(η) = [τ = σ, (l) = (k)] ω̄^σ ω^τ P(ω)`. -/
theorem cliffordCoordIntegral_polySphereMonogenicKernel_mul_cliffordConj_polySphereSign
    {k l : Fin N → ℕ} (hc : ∀ j, (2 * k j + m j - 2 : ℝ) ≠ 0) {P : CliffordPolynomial (polyDim m)}
    (hP : P ∈ blockMonogenicSubmodule (polyBlock m) l) (σ τ : Fin N → Bool) (ω : PolySphere m) :
    cliffordCoordIntegral (polySphereMeasure m) (fun η => polySphereMonogenicKernel m k ω η *
        (cliffordConj (polySphereSign m σ η) *
          polySphereRestrict (blockPositionMonomial (polyBlock m) τ P) η)) =
      (if τ = σ ∧ l = k then (1 : ℝ) else 0) • (cliffordConj (polySphereSign m σ ω) *
        polySphereRestrict (blockPositionMonomial (polyBlock m) τ P) ω) := by
  obtain ⟨ε, hε⟩ := exists_cliffordConj_polySphereSign_mul_blockPositionMonomial σ τ P
  simp_rw [hε, mul_smul_comm]
  rw [cliffordCoordIntegral_smul,
    cliffordCoordIntegral_polySphereMonogenicKernel_mul_blockPositionMonomial hc hP, smul_comm]
  have hiff : ((fun i => xor (τ i) (σ i)) = (fun _ => false) ∧ l = k) ↔ (τ = σ ∧ l = k) := by
    refine and_congr_left' ⟨fun h => funext fun i => ?_, fun h => funext fun i => by simp [h]⟩
    simpa using congrFun h i
  simp only [hiff]

/-- **The integral form of `P^σ_{(k)}` on polynomials** ([DSS92, II.2.2, (2.2), p. 232]),
`m_j ≥ 1`, `2k_j + m_j − 2 ≠ 0`: `ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(η) dΣ(η) = (Π^σ_{(k)} f)(ω)`,
`P^σ_{(k)} f = ω^σ P⁰_{(k)}(ω̄^σ f)`, `Π^σ_{(k)}` the projection of the block Fischer
decomposition onto its pieces `r^{2i} x^σ P`, `P ∈ M⁺_{(k)}` (`polyaxialSignProjection`). -/
theorem polySphereSign_mul_cliffordCoordIntegral_polySphereMonogenicKernel (hm : ∀ j, 0 < m j)
    {k : Fin N → ℕ} (hc : ∀ j, (2 * k j + m j - 2 : ℝ) ≠ 0) (σ : Fin N → Bool)
    (f : CliffordPolynomial (polyDim m)) (ω : PolySphere m) :
    polySphereSign m σ ω * cliffordCoordIntegral (polySphereMeasure m) (fun η =>
        polySphereMonogenicKernel m k ω η *
          (cliffordConj (polySphereSign m σ η) * polySphereRestrict f η)) =
      polySphereRestrict (polyaxialSignProjection (polyBlock m) σ k f) ω := by
  induction f using polyaxialFischer_induction (polyBlock_disjoint m) (polyBlock_nonempty hm) with
  | piece i s l P hP =>
      rw [polySphereRestrict_polyaxialFischerPiece,
        cliffordCoordIntegral_polySphereMonogenicKernel_mul_cliffordConj_polySphereSign hc hP σ s ω,
        polyaxialSignProjection_piece (polyBlock_disjoint m) (polyBlock_nonempty hm) σ k l i s hP,
        mul_smul_comm, ← mul_assoc, polySphereSign_mul_cliffordConj, one_mul]
      by_cases h : s = σ ∧ l = k
      · obtain ⟨rfl, rfl⟩ := h
        simp only [and_self, ↓reduceIte, one_smul, polySphereRestrict_polyaxialFischerPiece]
      · have h' : ¬ (s, l) = (σ, k) := fun h'' => h ⟨(Prod.mk.inj h'').1, (Prod.mk.inj h'').2⟩
        simp only [h, h', ↓reduceIte, zero_smul]
        simp [polySphereRestrict]
  | zero => simp [polySphereRestrict, cliffordCoordIntegral]
  | add f g hf hg =>
      have hint : ∀ F : CliffordPolynomial (polyDim m), Integrable (fun η =>
          euclideanCliffordCoordinateEquiv (polyDim m) (polySphereMonogenicKernel m k ω η *
            (cliffordConj (polySphereSign m σ η) * polySphereRestrict F η)))
          (polySphereMeasure m) := fun F =>
        (continuous_coord_mul (continuous_coord_polySphereMonogenicKernel k ω)
          (continuous_coord_mul (continuous_coord_cliffordConj (continuous_coord_polySphereSign σ))
            (continuous_coord_polySphereRestrict F))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hfun : (fun η => polySphereMonogenicKernel m k ω η *
          (cliffordConj (polySphereSign m σ η) * polySphereRestrict (f + g) η)) =
          fun η => polySphereMonogenicKernel m k ω η *
              (cliffordConj (polySphereSign m σ η) * polySphereRestrict f η) +
            polySphereMonogenicKernel m k ω η *
              (cliffordConj (polySphereSign m σ η) * polySphereRestrict g η) := by
        funext η
        simp only [polySphereRestrict, map_add, Pi.add_apply, mul_add]
      rw [hfun, cliffordCoordIntegral_add (hint f) (hint g), mul_add, hf, hg, map_add]
      simp only [polySphereRestrict, map_add, Pi.add_apply]

/-- **`Π_{(k)} = ∑_σ P^σ_{(k)}` in integral form** ([DSS92, II.2.2, (2.3), p. 232, and II.2.3.2,
(2.4)–(2.5), p. 236], on `S`), `m_j ≥ 1`, `2k_j + m_j − 2 ≠ 0`: for every polynomial `f`,
`(Π_{(k)} f)(ω) = ∑_σ ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(η) dΣ(η)`, and the class of `(Π_{(k)} f)|_S` is
the orthogonal projection of the class of `f|_S` onto `M_{(k)}` in `L₂(S; V)`. -/
theorem sum_polySphereSign_mul_cliffordCoordIntegral_polySphereMonogenicKernel
    (hm : ∀ j, 0 < m j) {k : Fin N → ℕ} (hc : ∀ j, (2 * k j + m j - 2 : ℝ) ≠ 0)
    (f : CliffordPolynomial (polyDim m)) :
    (∀ ω, ∑ σ, polySphereSign m σ ω * cliffordCoordIntegral (polySphereMeasure m) (fun η =>
        polySphereMonogenicKernel m k ω η *
          (cliffordConj (polySphereSign m σ η) * polySphereRestrict f η)) =
      polySphereRestrict (polyaxialProjection (polyBlock m) k f) ω) ∧
    (polySphereMonogenicL2 m k).starProjection (polySphereRestrictL2 m f) =
      polySphereRestrictL2 m (polyaxialProjection (polyBlock m) k f) := by
  refine ⟨fun ω => ?_, starProjection_polySphereRestrictL2 hm k f⟩
  simp_rw [polySphereSign_mul_cliffordCoordIntegral_polySphereMonogenicKernel hm hc]
  rw [← sum_polyaxialSignProjection (polyBlock_disjoint m) (polyBlock_nonempty hm) k f]
  simp only [polySphereRestrict, map_sum, Finset.sum_apply]

/-- **`P^σ_{(k)} f = ω^σ P⁰_{(k)}(ω̄^σ f)` is the orthogonal projection onto `M^σ_{(k)}`**
([DSS92, II.2.2, (2.2), p. 232]), on restrictions of polynomials, `m_j ≥ 1`,
`2k_j + m_j − 2 ≠ 0`: there is `P ∈ M⁺_{(k)}` with
`ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(η) dΣ(η) = ω^σ P(ω)` for all `ω ∈ S`, and the class of
`(x^σ P)|_S` is the orthogonal projection of the class of `f|_S` onto `M^σ_{(k)}`. -/
theorem exists_polySphereSign_mul_cliffordCoordIntegral_eq_starProjection (hm : ∀ j, 0 < m j)
    {k : Fin N → ℕ} (hc : ∀ j, (2 * k j + m j - 2 : ℝ) ≠ 0) (σ : Fin N → Bool)
    (f : CliffordPolynomial (polyDim m)) :
    ∃ P ∈ blockMonogenicSubmodule (polyBlock m) k,
      (∀ ω, polySphereSign m σ ω * cliffordCoordIntegral (polySphereMeasure m) (fun η =>
          polySphereMonogenicKernel m k ω η *
            (cliffordConj (polySphereSign m σ η) * polySphereRestrict f η)) =
        polySphereSign m σ ω * polySphereRestrict P ω) ∧
      (polySpherePieceL2 m σ k).starProjection (polySphereRestrictL2 m f) =
        polySphereRestrictL2 m (blockPositionMonomial (polyBlock m) σ P) := by
  obtain ⟨P, hP, h⟩ := exists_polySphereRadialRestrictCoord_polyaxialSignProjection hm
    (fun _ => 1) σ k f
  have hQ : ∀ ω, polySphereRestrict (polyaxialSignProjection (polyBlock m) σ k f) ω =
      polySphereRestrict (blockPositionMonomial (polyBlock m) σ P) ω := fun ω => by
    have h' := congrArg (fun F => F ω) h
    simp only [polySphereRadialRestrictCoord, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousMap.coe_mk, polySphereRadialPoint_one, polySphereRestrictCoord_apply,
      polySphereRestrict_polyaxialFischerPiece] at h'
    exact (euclideanCliffordCoordinateEquiv (polyDim m)).injective h'
  refine ⟨P, hP, fun ω => ?_, ?_⟩
  · rw [polySphereSign_mul_cliffordCoordIntegral_polySphereMonogenicKernel hm hc, hQ,
      polySphereRestrict_blockPositionMonomial]
  · have h2 := starProjection_polySpherePieceL2_polySphereRadialRestrictL2 hm (fun _ => 1) σ k f
    rw [polySphereRadialRestrictL2_one] at h2
    rw [h2]
    exact polySphereRestrictL2_congr (funext hQ)

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.MetricEigenframe

/-!
# The metric dependent Clifford toolbox

[BDeSS06f, §§2.2–2.3], in the model of `CliffordAnalysis/Euclidean/MetricClifford.lean`
(`Cl_{0,m}` with `eⱼ = ι(L std_j)`, `LᵀL = G`):

* `sum_metricBasis_mul_metricDualBasis` — **`∑ⱼ eⱼeʲ = ∑ⱼ eʲeⱼ = −m`**, `½∑ⱼ{eⱼ, eʲ} = −m`,
  `∑ⱼ[eⱼ, eʲ] = 0`;
* `metricDualMonomial`, `metricDualCliffordBasis` — **the contravariant basis `e^A`**;
  `span_metricBasis`, `span_metricDualBasis` — both span the Clifford vectors;
* `metricDot`, `metricWedge` — **`α • β = ½{α, β}`, `α ∧ β = ½[α, β]`**, with
  `metricVector_mul_eq_dot_add_wedge`, `metricDot_metricVector` (`α • β = −gⱼₖαʲβᵏ`),
  `metricWedge_metricVector`, `metricDot_metricBasis`, `metricWedge_self`;
* `metricWedgeList` — **the outer product of `k` vectors**, defined recursively, and
  `metricKVectors` — the `k`-vectors, with `metricKVectors_zero`, `metricKVectors_one`;
* `metricInner_eq_sum`, `metricInner_self_pos` — `⟨x, y⟩ = gⱼₖxʲyᵏ` is a scalar product;
  `metricUnitSphere`, `exists_eq_smul_metricUnitSphere` — spherical co-ordinates `x = rω`;
* `metricVector_eq_sum_eigen`, `metricInner_eq_sum_eigen`, `metricInner_eigen`,
  `metricEigenBasis_mul_add`, `metricInner_orthoVector`, `metricVector_eq_sum_orthoFrame`,
  `metricPrimeCoord_eq_metricInner`, `metricInner_eq_dotProduct_prime` — the eigenbasis `Eⱼ`,
  the orthonormal frame `ηⱼ` and the co-ordinates `X`, `x'`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Matrix ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}

/-! ## Proposition 2.17 in the model -/

/-- **`∑ⱼ eⱼeʲ = ∑ⱼ eʲeⱼ = −m`, `½∑ⱼ{eⱼ, eʲ} = −m` and `∑ⱼ[eⱼ, eʲ] = 0`**. -/
theorem sum_metricBasis_mul_metricDualBasis (hG : G.PosDef) :
    (∑ j, metricBasis G j * metricDualBasis G j = algebraMap ℝ _ (-m) ∧
        ∑ j, metricDualBasis G j * metricBasis G j = algebraMap ℝ _ (-m)) ∧
      (1 / 2 : ℝ) • ∑ j, (metricBasis G j * metricDualBasis G j +
        metricDualBasis G j * metricBasis G j) = algebraMap ℝ _ (-m) ∧
      ∑ j, (metricBasis G j * metricDualBasis G j - metricDualBasis G j * metricBasis G j) = 0 := by
  have hsum : ∑ j, (metricBasis G j * metricDualBasis G j +
      metricDualBasis G j * metricBasis G j) =
        algebraMap ℝ (EuclideanCliffordAlgebra m) (-2 * m) := by
    simp only [metricBasis_mul_dualBasis_add hG, ite_true, mul_one]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← map_nsmul, nsmul_eq_mul]
    congr 1
    ring
  have hS' : G⁻¹.IsSymm := hG.inv.isHermitian.isSymm
  have hsym : ∑ j, metricDualBasis G j * metricBasis G j =
      ∑ j, metricBasis G j * metricDualBasis G j := by
    simp only [metricDualBasis_eq_sum hG, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
      rw [hS'.apply j k]
  have h2 : (2 : ℝ) • ∑ j, metricBasis G j * metricDualBasis G j =
      (2 : ℝ) • algebraMap ℝ (EuclideanCliffordAlgebra m) (-m) := by
    rw [two_smul, two_smul]
    conv_lhs => arg 2; rw [← hsym]
    rw [← Finset.sum_add_distrib, hsum, ← map_add]
    congr 1
    ring
  have h1 := smul_right_injective (EuclideanCliffordAlgebra m) two_ne_zero h2
  refine ⟨⟨h1, hsym.trans h1⟩, ?_, ?_⟩
  · rw [hsum, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul]
    congr 1
    ring
  · rw [Finset.sum_sub_distrib, ← hsym, sub_self]

/-! ## The contravariant basis `e^A` -/

/-- **The monomials** `e^A = e^{i₁} ⋯ e^{i_h}` of the contravariant basis. -/
def metricDualMonomial (G : Matrix (Fin m) (Fin m) ℝ) (s : Finset (Fin m)) :
    EuclideanCliffordAlgebra m :=
  orderedMonomial (metricDualBasis G) s

theorem metricVector_mem_span_metricDualBasis (hG : G.PosDef) (x : Fin m → ℝ) :
    metricVector G x ∈ Submodule.span ℝ (Set.range (metricDualBasis G)) := by
  rw [metricVector_eq_sum]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
  rw [metricBasis_eq_sum hG]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem ι_eq_metricVector (hG : G.PosDef) (v : Fin m → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) v = metricVector G ((metricFactor G)⁻¹ *ᵥ v) := by
  have hU : IsUnit (metricFactor G).det := isUnit_iff_ne_zero.2 (det_metricFactor_ne_zero hG)
  rw [metricVector, mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]

theorem top_le_span_metricDualMonomial (hG : G.PosDef) :
    ⊤ ≤ Submodule.span ℝ (Set.range (metricDualMonomial G)) :=
  top_le_span_orderedMonomial (fun j k => ⟨_, metricDualBasis_mul_add hG j k⟩) fun v => by
    rw [ι_eq_metricVector hG]
    exact metricVector_mem_span_metricDualBasis hG _

theorem linearIndependent_metricDualMonomial (hG : G.PosDef) :
    LinearIndependent ℝ (metricDualMonomial G) :=
  linearIndependent_of_top_le_span_of_card_eq_finrank (top_le_span_metricDualMonomial hG)
    (by rw [finrank_euclideanCliffordAlgebra, Fintype.card_finset, Fintype.card_fin])

/-- **The contravariant basis `e^A`** of the metric Clifford algebra. -/
def metricDualCliffordBasis (hG : G.PosDef) :
    Module.Basis (Finset (Fin m)) ℝ (EuclideanCliffordAlgebra m) :=
  Module.Basis.mk (linearIndependent_metricDualMonomial hG) (top_le_span_metricDualMonomial hG)

theorem metricDualCliffordBasis_apply (hG : G.PosDef) (s : Finset (Fin m)) :
    metricDualCliffordBasis hG s = metricDualMonomial G s :=
  Module.Basis.mk_apply _ _ _

theorem metricDualMonomial_empty : metricDualMonomial G ∅ = 1 := orderedMonomial_empty _

theorem metricMonomial_empty : metricMonomial G ∅ = 1 := orderedMonomial_empty _

/-- **The Clifford vectors**: the span of `(eⱼ)` is the space of vectors `ι(ℝᵐ)`. -/
theorem span_metricBasis (hG : G.PosDef) :
    Submodule.span ℝ (Set.range (metricBasis G)) =
      LinearMap.range (CliffordAlgebra.ι (euclideanQuadraticForm m)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨v, rfl⟩
    rw [ι_eq_metricVector hG, metricVector_eq_sum]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- **The Clifford vectors**: the span of `(eʲ)` is the space of vectors `ι(ℝᵐ)`. -/
theorem span_metricDualBasis (hG : G.PosDef) :
    Submodule.span ℝ (Set.range (metricDualBasis G)) =
      LinearMap.range (CliffordAlgebra.ι (euclideanQuadraticForm m)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨v, rfl⟩
    rw [ι_eq_metricVector hG]
    exact metricVector_mem_span_metricDualBasis hG _

/-! ## Inner and outer products -/

/-- **`⟨x, y⟩ = gⱼₖxʲyᵏ`**. -/
theorem metricInner_eq_sum (x y : Fin m → ℝ) :
    metricInner G x y = ∑ j, ∑ k, G j k * x j * y k := by
  simp only [metricInner, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem sum_smul_mul_sum_smul (a b : Fin m → ℝ) (u v : Fin m → EuclideanCliffordAlgebra m) :
    (∑ j, a j • u j) * (∑ k, b k • v k) = ∑ j, ∑ k, (a j * b k) • (u j * v k) := by
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => smul_mul_smul_comm _ _ _ _

theorem metricVector_commutator (α β : Fin m → ℝ) :
    metricVector G α * metricVector G β - metricVector G β * metricVector G α =
      ∑ j, ∑ k, (α j * β k) • (metricBasis G j * metricBasis G k -
        metricBasis G k * metricBasis G j) := by
  rw [metricVector_eq_sum, metricVector_eq_sum, sum_smul_mul_sum_smul, sum_smul_mul_sum_smul,
    Finset.sum_comm (f := fun k j => (β k * α j) • (metricBasis G k * metricBasis G j))]
  simp only [smul_sub, Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]


/-- **The inner product** `a • b = ½(ab + ba)`. -/
def metricDot (a b : EuclideanCliffordAlgebra m) : EuclideanCliffordAlgebra m :=
  (1 / 2 : ℝ) • (a * b + b * a)

/-- **The outer product** `a ∧ b = ½(ab − ba) = ½[a, b]`. -/
def metricWedge (a b : EuclideanCliffordAlgebra m) : EuclideanCliffordAlgebra m :=
  (1 / 2 : ℝ) • (a * b - b * a)

/-- **`αβ = α • β + α ∧ β`**. -/
theorem mul_eq_metricDot_add_metricWedge (a b : EuclideanCliffordAlgebra m) :
    a * b = metricDot a b + metricWedge a b := by
  rw [metricDot, metricWedge, ← smul_add]
  rw [show a * b + b * a + (a * b - b * a) = (2 : ℝ) • (a * b) by rw [two_smul]; abel, smul_smul]
  norm_num

/-- **`α • β = −gⱼₖαʲβᵏ`** for real Clifford vectors `α = αʲeⱼ`, `β = βʲeⱼ`. -/
theorem metricDot_metricVector (hG : G.PosDef) (α β : Fin m → ℝ) :
    metricDot (metricVector G α) (metricVector G β) =
      algebraMap ℝ _ (-∑ j, ∑ k, G j k * α j * β k) := by
  rw [metricDot, metricVector_mul_add hG, metricInner_eq_sum, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, smul_smul]
  congr 1
  ring

/-- **The product of two Clifford vectors**:
`αβ = −gⱼₖαʲβᵏ + ½αʲβᵏ(eⱼeₖ − eₖeⱼ)`. -/
theorem metricVector_mul_metricVector (hG : G.PosDef) (α β : Fin m → ℝ) :
    metricVector G α * metricVector G β = algebraMap ℝ _ (-∑ j, ∑ k, G j k * α j * β k) +
      (1 / 2 : ℝ) • ∑ j, ∑ k, (α j * β k) • (metricBasis G j * metricBasis G k -
        metricBasis G k * metricBasis G j) := by
  rw [mul_eq_metricDot_add_metricWedge, metricDot_metricVector hG, metricWedge,
    metricVector_commutator]

/-- **`α ∧ β = ½αʲβᵏ[eⱼ, eₖ] = ½[α, β]`**. -/
theorem metricWedge_metricVector (α β : Fin m → ℝ) :
    metricWedge (metricVector G α) (metricVector G β) =
      (1 / 2 : ℝ) • ∑ j, ∑ k, (α j * β k) • (metricBasis G j * metricBasis G k -
        metricBasis G k * metricBasis G j) := by
  rw [metricWedge, metricVector_commutator]

/-- **`eⱼ • eₖ = −gⱼₖ`**. -/
theorem metricDot_metricBasis (hG : G.PosDef) (j k : Fin m) :
    metricDot (metricBasis G j) (metricBasis G k) = algebraMap ℝ _ (-G j k) := by
  rw [metricDot, metricBasis_mul_add hG, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, smul_smul]
  congr 1
  ring

/-- **`eʲ • eᵏ = −gʲᵏ`**. -/
theorem metricDot_metricDualBasis (hG : G.PosDef) (j k : Fin m) :
    metricDot (metricDualBasis G j) (metricDualBasis G k) = algebraMap ℝ _ (-G⁻¹ j k) := by
  rw [metricDot, metricDualBasis_mul_add hG, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, smul_smul]
  congr 1
  ring

/-- **`a ∧ a = 0`**, in particular `eⱼ ∧ eⱼ = 0` and `eʲ ∧ eʲ = 0`. -/
theorem metricWedge_self (a : EuclideanCliffordAlgebra m) : metricWedge a a = 0 := by
  simp [metricWedge]

/-- **The outer product of `k` vectors**, recursively:
`e_{i₁} ∧ ⋯ ∧ e_{i_k} =
½(e_{i₁}(e_{i₂} ∧ ⋯ ∧ e_{i_k}) + (−1)^{k−1}(e_{i₂} ∧ ⋯ ∧ e_{i_k})e_{i₁})`. -/
def metricWedgeList (e : Fin m → EuclideanCliffordAlgebra m) :
    List (Fin m) → EuclideanCliffordAlgebra m
  | [] => 1
  | i :: l => (1 / 2 : ℝ) •
      (e i * metricWedgeList e l + (-1 : ℝ) ^ l.length • (metricWedgeList e l * e i))

theorem metricWedgeList_nil (e : Fin m → EuclideanCliffordAlgebra m) : metricWedgeList e [] = 1 :=
  rfl

theorem metricWedgeList_singleton (e : Fin m → EuclideanCliffordAlgebra m) (i : Fin m) :
    metricWedgeList e [i] = e i := by
  simp only [metricWedgeList, List.length_nil, pow_zero, one_smul, mul_one, one_mul]
  rw [← two_smul ℝ (e i), smul_smul]
  norm_num

/-- The outer product of two vectors is `metricWedge`. -/
theorem metricWedgeList_pair (e : Fin m → EuclideanCliffordAlgebra m) (i j : Fin m) :
    metricWedgeList e [i, j] = metricWedge (e i) (e j) := by
  rw [metricWedgeList, metricWedgeList_singleton]
  simp [metricWedge, sub_eq_add_neg]

/-- **The `k`-vectors** `ℂ_m^k`: the span of the outer products of `k` different basis vectors
`e_{i₁} ∧ ⋯ ∧ e_{i_k}`, `i₁ < ⋯ < i_k`. -/
def metricKVectors (G : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    Submodule ℝ (EuclideanCliffordAlgebra m) :=
  Submodule.span ℝ ((fun s : Finset (Fin m) => metricWedgeList (metricBasis G) (s.sort (· ≤ ·))) ''
    {s | s.card = k})

/-- **The `0`-vectors are the scalars.** -/
theorem metricKVectors_zero :
    metricKVectors G 0 = Submodule.span ℝ {(1 : EuclideanCliffordAlgebra m)} := by
  rw [metricKVectors]
  congr 1
  ext a
  simp only [Finset.card_eq_zero, Set.ofPred_eq_eq_singleton, Set.image_singleton,
    Set.mem_singleton_iff]
  simp [metricWedgeList]

/-- **The `1`-vectors are the Clifford vectors.** -/
theorem metricKVectors_one (hG : G.PosDef) :
    metricKVectors G 1 = LinearMap.range (CliffordAlgebra.ι (euclideanQuadraticForm m)) := by
  rw [← span_metricBasis hG, metricKVectors]
  congr 1
  ext a
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, Finset.card_eq_one]
  constructor
  · rintro ⟨s, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, by simp [metricWedgeList_singleton]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨{i}, ⟨i, rfl⟩, by simp [metricWedgeList_singleton]⟩

/-! ## §2.3: the embedding of `ℝᵐ` -/

/-- `⟨·, ·⟩` is symmetric. -/
theorem metricInner_symm (hG : G.PosDef) (x y : Fin m → ℝ) :
    metricInner G x y = metricInner G y x := by
  rw [metricInner_eq_sum, metricInner_eq_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
    rw [hG.isHermitian.isSymm.apply j k]; ring

/-- **`⟨·, ·⟩` is positive definite**, hence a scalar product. -/
theorem metricInner_self_pos (hG : G.PosDef) {x : Fin m → ℝ} (hx : x ≠ 0) :
    0 < metricInner G x x :=
  metricSq_pos hG hx

/-- **`‖x‖² = ⟨x, x⟩ = gⱼₖxʲxᵏ = −x • x = −x²`**. -/
theorem metricSq_eq_neg_sq (hG : G.PosDef) (x : Fin m → ℝ) :
    metricSq G x = metricInner G x x ∧
      metricDot (metricVector G x) (metricVector G x) = algebraMap ℝ _ (-metricSq G x) ∧
      metricVector G x * metricVector G x = algebraMap ℝ _ (-metricSq G x) := by
  refine ⟨rfl, ?_, metricVector_mul_self hG x⟩
  rw [metricDot, metricVector_mul_self hG, ← two_smul ℝ, smul_smul]
  norm_num

/-- **The unit sphere** `S^{m−1} = {ω : ‖ω‖² = −ω² = gⱼₖωʲωᵏ = 1}`. -/
def metricUnitSphere (G : Matrix (Fin m) (Fin m) ℝ) : Set (Fin m → ℝ) := {ω | metricSq G ω = 1}

theorem mem_metricUnitSphere_iff (hG : G.PosDef) (ω : Fin m → ℝ) :
    ω ∈ metricUnitSphere G ↔ metricVector G ω * metricVector G ω = -1 := by
  rw [metricVector_mul_self hG, metricUnitSphere, Set.mem_ofPred_eq, map_neg, neg_inj,
    ← map_one (algebraMap ℝ (EuclideanCliffordAlgebra m))]
  exact ⟨fun h => by rw [h], fun h => (algebraMap ℝ _).injective h⟩

/-- **Spherical co-ordinates** `x = rω`, `r = ‖x‖ = (gⱼₖxʲxᵏ)^{1/2}`, `ω ∈ S^{m−1}`. -/
theorem exists_eq_smul_metricUnitSphere (hG : G.PosDef) (hm : 0 < m) (x : Fin m → ℝ) :
    ∃ ω ∈ metricUnitSphere G, x = √(metricSq G x) • ω := by
  by_cases hx : x = 0
  · obtain ⟨ω, hω⟩ : ∃ ω : Fin m → ℝ, metricSq G ω = 1 := by
      have hv : (Pi.single ⟨0, hm⟩ 1 : Fin m → ℝ) ≠ 0 := by simp
      have hp := metricSq_pos hG hv
      refine ⟨(√(metricSq G (Pi.single ⟨0, hm⟩ 1)))⁻¹ • Pi.single ⟨0, hm⟩ 1, ?_⟩
      rw [metricSq_smul, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
    exact ⟨ω, hω, by simp [hx, metricSq]⟩
  · have hp := metricSq_pos hG hx
    have hs : 0 < √(metricSq G x) := Real.sqrt_pos.2 hp
    refine ⟨(√(metricSq G x))⁻¹ • x, ?_, ?_⟩
    · show metricSq G _ = 1
      rw [metricSq_smul, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
    · rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

/-! ## The eigenbasis and the orthonormal frame -/

/-- `⟨Mx, My⟩_G = ⟨x, y⟩_{MᵀGM}`. -/
theorem metricInner_mulVec_mulVec (M : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m → ℝ) :
    metricInner G (M *ᵥ x) (M *ᵥ y) = metricInner (Mᵀ * G * M) x y := by
  rw [metricInner, metricInner, mulVec_mulVec, Matrix.mul_assoc, ← mulVec_mulVec y Mᵀ (G * M),
    dotProduct_mulVec x Mᵀ, vecMul_transpose]

theorem metricInner_diagonal (d : Fin m → ℝ) (x y : Fin m → ℝ) :
    metricInner (diagonal d) x y = ∑ j, d j * x j * y j := by
  simp only [metricInner, mulVec_diagonal, dotProduct]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **`(x) = A(X)`, `(X) = Aᵀ(x)`, `x = (eⱼ)(xʲ) = (Eⱼ)(Xʲ)`**. -/
theorem metricVector_eq_sum_eigen (hG : G.PosDef) (x : Fin m → ℝ) :
    metricVector G x = ∑ j, ((metricEigenMatrix hG)ᵀ *ᵥ x) j • metricEigenBasis hG j ∧
      x = metricEigenMatrix hG *ᵥ ((metricEigenMatrix hG)ᵀ *ᵥ x) := by
  have hx : x = metricEigenMatrix hG *ᵥ ((metricEigenMatrix hG)ᵀ *ᵥ x) := by
    rw [mulVec_mulVec, metricEigenMatrix_mul_transpose, one_mulVec]
  refine ⟨?_, hx⟩
  conv_lhs => rw [hx]
  set X := (metricEigenMatrix hG)ᵀ *ᵥ x
  rw [show X = ∑ j, X j • (Pi.single j 1 : Fin m → ℝ) by ext i; simp [Pi.single_apply],
    mulVec_sum, metricVector_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulVec_smul, metricVector_smul, metricEigenBasis_eq_metricVector]
  simp [Pi.single_apply, Finset.sum_apply]

/-- **`⟨x, y⟩ = (x)ᵀG(y) = ∑ⱼ λⱼXʲYʲ`**. -/
theorem metricInner_eq_sum_eigen (hG : G.PosDef) (x y : Fin m → ℝ) :
    metricInner G x y = ∑ j, metricEigenvalue hG j * ((metricEigenMatrix hG)ᵀ *ᵥ x) j *
      ((metricEigenMatrix hG)ᵀ *ᵥ y) j := by
  conv_lhs => rw [(metricVector_eq_sum_eigen hG x).2, (metricVector_eq_sum_eigen hG y).2]
  rw [metricInner_mulVec_mulVec, transpose_mul_mul_metricEigenMatrix, metricInner_diagonal]

/-- **`⟨Eⱼ, Eₖ⟩ = 0` for `j ≠ k` and `⟨Eⱼ, Eⱼ⟩ = λⱼ`**. -/
theorem metricInner_eigen (hG : G.PosDef) (j k : Fin m) :
    metricInner G (metricEigenMatrix hG *ᵥ Pi.single j 1) (metricEigenMatrix hG *ᵥ Pi.single k 1) =
      if j = k then metricEigenvalue hG j else 0 := by
  rw [metricInner_mulVec_mulVec, transpose_mul_mul_metricEigenMatrix, metricInner_diagonal]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
  by_cases h : j = k
  · subst h; simp
  · simp [h]

/-- **`EⱼEₖ + EₖEⱼ = −2λⱼδⱼₖ`**. -/
theorem metricEigenBasis_mul_add (hG : G.PosDef) (j k : Fin m) :
    metricEigenBasis hG j * metricEigenBasis hG k + metricEigenBasis hG k * metricEigenBasis hG j =
      algebraMap ℝ _ (-2 * if j = k then metricEigenvalue hG j else 0) := by
  rw [metricEigenBasis_eq_metricVector, metricEigenBasis_eq_metricVector, metricVector_mul_add hG,
    metricInner_eigen]

theorem metricInner_smul_smul (a b : ℝ) (x y : Fin m → ℝ) :
    metricInner G (a • x) (b • y) = a * b * metricInner G x y := by
  simp only [metricInner, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- The co-ordinate vector `uⱼ = Aεⱼ/√λⱼ` of `ηⱼ`. -/
def metricOrthoVector (hG : G.PosDef) (j : Fin m) : Fin m → ℝ :=
  (√(metricEigenvalue hG j))⁻¹ • (metricEigenMatrix hG *ᵥ Pi.single j 1)

theorem metricOrthoFrame_eq_metricVector (hG : G.PosDef) (j : Fin m) :
    metricOrthoFrame hG j = metricVector G (metricOrthoVector hG j) := by
  rw [metricOrthoFrame, metricOrthoVector, metricVector_smul, metricEigenBasis_eq_metricVector]

/-- **`⟨ηⱼ, ηₖ⟩ = δⱼₖ`**: an orthonormal frame. -/
theorem metricInner_orthoVector (hG : G.PosDef) (j k : Fin m) :
    metricInner G (metricOrthoVector hG j) (metricOrthoVector hG k) = if j = k then 1 else 0 := by
  rw [metricOrthoVector, metricOrthoVector, metricInner_smul_smul, metricInner_eigen]
  by_cases h : j = k
  · subst h
    have hp := metricEigenvalue_pos hG j
    simp only [↓reduceIte]
    rw [← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · simp [h]

/-- **`x'ʲ = √λⱼ Xʲ`**: `(x') = P(X)`. -/
theorem metricPrimeCoord_apply (hG : G.PosDef) (x : Fin m → ℝ) (j : Fin m) :
    metricPrimeCoord hG x j = √(metricEigenvalue hG j) * ((metricEigenMatrix hG)ᵀ *ᵥ x) j := by
  rw [metricPrimeCoord, metricEigenFactor, ← mulVec_mulVec, metricEigenScale, mulVec_diagonal]

/-- **`(X) = P⁻¹(x')` and `(x) = AP⁻¹(x')`**. -/
theorem eigenCoord_eq_inv_prime (hG : G.PosDef) (x : Fin m → ℝ) :
    (metricEigenMatrix hG)ᵀ *ᵥ x =
        diagonal (fun j => (√(metricEigenvalue hG j))⁻¹) *ᵥ metricPrimeCoord hG x ∧
      x = metricEigenMatrix hG *ᵥ (diagonal (fun j => (√(metricEigenvalue hG j))⁻¹) *ᵥ
        metricPrimeCoord hG x) := by
  have h : (metricEigenMatrix hG)ᵀ *ᵥ x =
      diagonal (fun j => (√(metricEigenvalue hG j))⁻¹) *ᵥ metricPrimeCoord hG x := by
    ext j
    rw [mulVec_diagonal, metricPrimeCoord_apply, ← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.2 (metricEigenvalue_pos hG j)).ne', one_mul]
  refine ⟨h, ?_⟩
  rw [← h]
  exact (metricVector_eq_sum_eigen hG x).2

/-- **`x = ∑ⱼ x'ʲηⱼ`**. -/
theorem metricVector_eq_sum_orthoFrame (hG : G.PosDef) (x : Fin m → ℝ) :
    metricVector G x = ∑ j, metricPrimeCoord hG x j • metricOrthoFrame hG j := by
  rw [(metricVector_eq_sum_eigen hG x).1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [metricOrthoFrame, smul_smul, metricPrimeCoord_apply, mul_comm, ← mul_assoc,
    inv_mul_cancel₀ (Real.sqrt_pos.2 (metricEigenvalue_pos hG j)).ne', one_mul]

/-- **`x'ʲ = ⟨ηⱼ, x⟩`**, so `x = ∑ⱼ ⟨ηⱼ, x⟩ηⱼ`. -/
theorem metricPrimeCoord_eq_metricInner (hG : G.PosDef) (x : Fin m → ℝ) (j : Fin m) :
    metricPrimeCoord hG x j = metricInner G (metricOrthoVector hG j) x := by
  have hx := (metricVector_eq_sum_eigen hG x).2
  have h1 : metricInner G (metricEigenMatrix hG *ᵥ Pi.single j 1) x =
      metricEigenvalue hG j * ((metricEigenMatrix hG)ᵀ *ᵥ x) j := by
    conv_lhs => rw [hx]
    rw [metricInner_mulVec_mulVec, transpose_mul_mul_metricEigenMatrix, metricInner_diagonal]
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have hp := metricEigenvalue_pos hG j
  have hs := Real.sqrt_pos.2 hp
  rw [metricOrthoVector, metricInner, smul_dotProduct, ← metricInner, h1, smul_eq_mul,
    metricPrimeCoord_apply, eq_inv_mul_iff_mul_eq₀ hs.ne', ← mul_assoc, Real.mul_self_sqrt hp.le]

/-- **`⟨x, y⟩ = ∑ⱼ x'ʲy'ʲ`**. -/
theorem metricInner_eq_dotProduct_prime (hG : G.PosDef) (x y : Fin m → ℝ) :
    metricInner G x y = metricPrimeCoord hG x ⬝ᵥ metricPrimeCoord hG y := by
  rw [metricPrimeCoord, metricPrimeCoord, dotProduct_mulVec_mulVec,
    metricEigenFactor_transpose_mul_self, metricInner]

end CliffordAnalysis

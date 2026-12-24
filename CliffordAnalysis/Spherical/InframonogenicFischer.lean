/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HodgeInframonogenic
public import CliffordAnalysis.Spherical.SpinorDimension

/-!
# The Fischer decomposition by inframonogenic polynomials

[MPS10, §3, pp. 7–8], for `Cl_{0,m}`-valued polynomials: `P(k)` is
`(homogeneousCliffordSubmodule m k).restrictScalars ℝ`, `I(k)` is `inframonogenicHomogeneous m k`,
the inframonogenic homogeneous polynomials of degree `k` (`∂ₓP∂ₓ = 0`, `diracSandwich`), and
`⟨P, Q⟩_k = [\overline{P(∂ₓ)} Q(x)]₀` is the real Fischer form `realFischerForm m` of
`Spherical/HodgeInframonogenic.lean`.

* `cliffordScalarCoord_cliffordConj_generator_mul`, `cliffordScalarCoord_cliffordConj_mul_generator`
  — `[\overline{eⱼa} b]₀ = −[ā eⱼ b]₀`, `[\overline{aeⱼ} b]₀ = −[ā b eⱼ]₀`;
* `realFischerForm_polynomialPosition`, `realFischerForm_polynomialRightPosition` —
  `⟨xP, Q⟩ = −⟨P, ∂ₓQ⟩`, `⟨Px, Q⟩ = −⟨P, Q∂ₓ⟩`;
* `realFischerForm_positionSandwich` — **(6)**: `⟨xPx, Q⟩ = ⟨P, ∂ₓQ∂ₓ⟩`;
* `inframonogenicHomogeneous_sup_positionSandwich`, `disjoint_inframonogenicHomogeneous_positionSandwich`,
  `realFischerForm_inframonogenicHomogeneous_positionSandwich`,
  `mem_inframonogenicHomogeneous_iff_orthogonal` — **Theorem 1**: `P(k) = I(k) ⊕ xP(k − 2)x`,
  `I(k) = (xP(k − 2)x)^⊥`;
* `inframonogenicHomogeneous_complete` — **Corollary 1**: `P(k) = ⨁_{s ≤ [k/2]} xˢ I(k − 2s) xˢ`.

## The argument

The paper's: `x` and `−∂ₓ` are adjoint from the left (`cliffordFischerInner_polynomialPosition`),
and, for the scalar part only, from the right; so `P ↦ xPx` and `Q ↦ ∂ₓQ∂ₓ` are adjoint (6), and the
splitting is that of a pair of adjoint maps under a positive definite form
(`ClassicalAnalysis.sup_ker_map_adjoint_eq`). The complete decomposition follows by recursion
(`ClassicalAnalysis.layerRecursionPiece_spec`), `P ↦ xPx` being injective. Grade by grade, with
`xPx = ±(x · x ∧ − x ∧ x ·)P`, this is [Lav10]'s route to its (13)
(`inframonogenic_sup_hodgeSandwichOp`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-! ### The operator `P ↦ ∂ₓP∂ₓ` and the space `I(k)` -/

/-- **`P ↦ ∂ₓ P ∂ₓ`**, the left Dirac operator after the right one. -/
def diracSandwich (m : ℕ) : Module.End ℝ (CliffordPolynomial m) :=
  polynomialDiracLinearMap ∘ₗ polynomialRightDiracLinearMap

theorem diracSandwich_apply (P : CliffordPolynomial m) :
    diracSandwich m P = polynomialDirac (polynomialRightDirac P) := by
  simp [diracSandwich]

/-- **`I(k)`** [MPS10, p. 7]: the inframonogenic homogeneous polynomials of degree `k`. -/
def inframonogenicHomogeneous (m k : ℕ) : Submodule ℝ (CliffordPolynomial m) :=
  (homogeneousCliffordSubmodule m k).restrictScalars ℝ ⊓ LinearMap.ker (diracSandwich m)

theorem mem_inframonogenicHomogeneous {k : ℕ} {P : CliffordPolynomial m} :
    P ∈ inframonogenicHomogeneous m k ↔
      P ∈ homogeneousCliffordSubmodule m k ∧ polynomialDirac (polynomialRightDirac P) = 0 := by
  rw [inframonogenicHomogeneous, Submodule.mem_inf, LinearMap.mem_ker, diracSandwich_apply]
  rfl

private instance finiteDimensional_homogeneous (k : ℕ) :
    FiniteDimensional ℝ ((homogeneousCliffordSubmodule m k).restrictScalars ℝ) := by
  rw [homogeneousCliffordSubmodule_restrictScalars, cliffordTensorSubmodule]
  infer_instance

private theorem polynomialRightPosition_mem_homogeneous {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) :
    polynomialRightPosition P ∈ homogeneousCliffordSubmodule m (k + 1) := by
  have h := polynomialReverse_polynomialPosition (polynomialReverse P)
  rw [polynomialReverse_polynomialReverse] at h
  rw [← h]
  exact polynomialReverse_mem_homogeneous
    (polynomialPosition_mem_homogeneous (polynomialReverse_mem_homogeneous hP))

private theorem polynomialRightDirac_mem_homogeneous {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) :
    polynomialRightDirac P ∈ homogeneousCliffordSubmodule m (k - 1) := by
  rw [polynomialRightDirac_eq_reverse_conj]
  exact polynomialReverse_mem_homogeneous
    (polynomialDirac_mem_homogeneous (polynomialReverse_mem_homogeneous hP))

/-- `xPx` maps `P(k)` to `P(k + 2)`. -/
theorem positionSandwich_mem_homogeneous {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) :
    positionSandwich m P ∈ homogeneousCliffordSubmodule m (k + 2) := by
  rw [positionSandwich_apply]
  exact polynomialPosition_mem_homogeneous (polynomialRightPosition_mem_homogeneous hP)

/-- `∂ₓP∂ₓ` maps `P(k + 2)` to `P(k)`. -/
theorem diracSandwich_mem_homogeneous {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m (k + 2)) :
    diracSandwich m P ∈ homogeneousCliffordSubmodule m k := by
  rw [diracSandwich_apply]
  have := polynomialDirac_mem_homogeneous (polynomialRightDirac_mem_homogeneous hP)
  rwa [show k + 2 - 1 - 1 = k by omega] at this

/-! ### The adjunctions -/

/-- **[MPS10, p. 7]**: `[\overline{eⱼ a} b]₀ = −[ā eⱼ b]₀`. -/
theorem cliffordScalarCoord_cliffordConj_generator_mul (j : Fin m)
    (a b : EuclideanCliffordAlgebra m) :
    cliffordScalarCoord m (cliffordConj (euclideanCliffordGenerator j * a) * b) =
      -cliffordScalarCoord m (cliffordConj a * euclideanCliffordGenerator j * b) := by
  rw [cliffordConj_mul, cliffordConj_generator, mul_neg, neg_mul, map_neg]

/-- **[MPS10, p. 7]**: `[\overline{a eⱼ} b]₀ = −[ā b eⱼ]₀`. -/
theorem cliffordScalarCoord_cliffordConj_mul_generator (j : Fin m)
    (a b : EuclideanCliffordAlgebra m) :
    cliffordScalarCoord m (cliffordConj (a * euclideanCliffordGenerator j) * b) =
      -cliffordScalarCoord m (cliffordConj a * b * euclideanCliffordGenerator j) := by
  rw [cliffordConj_mul, cliffordConj_generator, neg_mul, neg_mul, map_neg, mul_assoc,
    cliffordScalarCoord_mul_comm]

/-- **[MPS10, p. 7]**: `⟨xP, Q⟩ = −⟨P, ∂ₓQ⟩`. -/
theorem realFischerForm_polynomialPosition (P Q : CliffordPolynomial m) :
    realFischerForm m (polynomialPosition P) Q = -realFischerForm m P (polynomialDirac Q) := by
  rw [realFischerForm_apply, realFischerForm_apply, cliffordFischerInner_polynomialPosition,
    map_neg]

/-- **[MPS10, p. 7]**: `⟨Px, Q⟩ = −⟨P, Q∂ₓ⟩`, for the scalar part. -/
theorem realFischerForm_polynomialRightPosition (P Q : CliffordPolynomial m) :
    realFischerForm m (polynomialRightPosition P) Q =
      -realFischerForm m P (polynomialRightDirac Q) := by
  rw [polynomialRightPosition_eq_sum, polynomialRightDirac_eq_sum, map_sum, map_sum,
    LinearMap.sum_apply, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [realFischerForm_apply, cliffordFischerInner_polynomialRightMul_left,
    cliffordFischerInner_polynomialRightMul_right, cliffordFischerInner_polynomialCoordinateMultiplication,
    cliffordConj_generator, neg_mul, map_neg]
  rw [cliffordScalarCoord_mul_comm]
  rfl

/-- `(∂ₓQ)∂ₓ = ∂ₓ(Q∂ₓ)`. -/
theorem polynomialRightDirac_polynomialDirac (Q : CliffordPolynomial m) :
    polynomialRightDirac (polynomialDirac Q) = polynomialDirac (polynomialRightDirac Q) := by
  rw [polynomialDirac_eq_sum, polynomialRightDirac_eq_sum, polynomialRightDirac_eq_sum,
    polynomialDirac_eq_sum]
  simp only [map_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [LinearMap.map_smul_of_tower, polynomialRightMul_smul,
    ← polynomialRightMul_polynomialPartialDerivative, polynomialPartialDerivative_comm_apply]

/-- **[MPS10, (6)], p. 8**: `⟨xPx, Q⟩ = ⟨P, ∂ₓQ∂ₓ⟩`. -/
theorem realFischerForm_positionSandwich (P Q : CliffordPolynomial m) :
    realFischerForm m (positionSandwich m P) Q = realFischerForm m P (diracSandwich m Q) := by
  rw [positionSandwich_apply, realFischerForm_polynomialPosition,
    realFischerForm_polynomialRightPosition, neg_neg, polynomialRightDirac_polynomialDirac,
    diracSandwich_apply]

/-- The adjunction (6) the other way round: `⟨∂ₓP∂ₓ, Q⟩ = ⟨P, xQx⟩`. -/
theorem realFischerForm_diracSandwich (P Q : CliffordPolynomial m) :
    realFischerForm m (diracSandwich m P) Q = realFischerForm m P (positionSandwich m Q) := by
  rw [realFischerForm_comm, ← realFischerForm_positionSandwich, realFischerForm_comm]

/-! ### Theorem 1 -/

/-- **[MPS10, Theorem 1], p. 8**: `P(k) = I(k) + xP(k − 2)x`, `k ≥ 2`. -/
theorem inframonogenicHomogeneous_sup_positionSandwich {k : ℕ} (hk : 2 ≤ k) :
    inframonogenicHomogeneous m k ⊔
        ((homogeneousCliffordSubmodule m (k - 2)).restrictScalars ℝ).map (positionSandwich m) =
      (homogeneousCliffordSubmodule m k).restrictScalars ℝ := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  have hpos : ∀ v, realFischerForm m v v = 0 → v = 0 := fun v h => realFischerForm_self_eq_zero h
  exact sup_ker_map_adjoint_eq (realFischerForm m) (realFischerForm m) (diracSandwich m)
    (positionSandwich m) ((homogeneousCliffordSubmodule m (n + 2)).restrictScalars ℝ)
    ((homogeneousCliffordSubmodule m n).restrictScalars ℝ) (fun v _ => hpos v) (fun w _ => hpos w)
    (fun v _ w _ => realFischerForm_diracSandwich v w)
    (fun v _ w _ => realFischerForm_positionSandwich w v)
    (fun v hv => diracSandwich_mem_homogeneous hv) (fun w hw => positionSandwich_mem_homogeneous hw)

/-- **[MPS10, Theorem 1], p. 8**: the sum `I(k) + xP(k − 2)x` is direct. -/
theorem disjoint_inframonogenicHomogeneous_positionSandwich (k : ℕ) :
    Disjoint (inframonogenicHomogeneous m k)
      (((homogeneousCliffordSubmodule m (k - 2)).restrictScalars ℝ).map (positionSandwich m)) :=
  disjoint_ker_map_adjoint (realFischerForm m) (realFischerForm m) (diracSandwich m)
    (positionSandwich m) _ _ (fun _ _ h => realFischerForm_self_eq_zero h)
    fun v _ w _ => realFischerForm_positionSandwich w v

/-- **[MPS10, Theorem 1], p. 8**: `I(k)` and `xP(k − 2)x` are orthogonal for `⟨ , ⟩_k`. -/
theorem realFischerForm_inframonogenicHomogeneous_positionSandwich {k : ℕ}
    {P Q : CliffordPolynomial m} (hP : P ∈ inframonogenicHomogeneous m k) :
    realFischerForm m P (positionSandwich m Q) = 0 := by
  rw [← realFischerForm_diracSandwich, (LinearMap.mem_ker.1 (Submodule.mem_inf.1 hP).2), map_zero,
    LinearMap.zero_apply]

/-- **[MPS10, proof of Theorem 1], p. 8**: `I(k) = (xP(k − 2)x)^⊥` in `P(k)`, `k ≥ 2`. -/
theorem mem_inframonogenicHomogeneous_iff_orthogonal {k : ℕ} (hk : 2 ≤ k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k) :
    P ∈ inframonogenicHomogeneous m k ↔
      ∀ Q ∈ homogeneousCliffordSubmodule m (k - 2), realFischerForm m (positionSandwich m Q) P = 0 := by
  refine ⟨fun h Q _ => by
    rw [realFischerForm_comm]; exact realFischerForm_inframonogenicHomogeneous_positionSandwich h,
    fun h => ⟨hP, ?_⟩⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hQ := diracSandwich_mem_homogeneous hP
  rw [Nat.add_sub_cancel] at h
  have := h _ hQ
  rw [realFischerForm_positionSandwich] at this
  exact realFischerForm_self_eq_zero this

/-! ### Corollary 1 -/

private theorem inframonogenicHomogeneous_of_lt_two {k : ℕ} (hk : k < 2) :
    inframonogenicHomogeneous m k = (homogeneousCliffordSubmodule m k).restrictScalars ℝ := by
  refine le_antisymm inf_le_left fun P hP => ⟨hP, ?_⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, diracSandwich_apply]
  have h1 := polynomialRightDirac_mem_homogeneous hP
  have h2 := polynomialDirac_mem_homogeneous h1
  rw [show k - 1 - 1 = 0 by omega] at h2
  have h0 : ∀ R ∈ homogeneousCliffordSubmodule m 0, polynomialDirac R = 0 := fun R hR =>
    ((mem_homogeneousMonogenicSubmodule _).1 (mem_homogeneousMonogenicSubmodule_zero hR)).2
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · rw [h0 _ (by simpa using h1)]
  · exact h0 _ (by simpa using h1)

/-- **[MPS10, Corollary 1], p. 8**: `P(k) = ⨁_{s=0}^{[k/2]} xˢ I(k − 2s) xˢ`, `m ≥ 1`: the pieces are
independent and span `P(k)` (for every `k`; the paper states `k ≥ 2`). -/
theorem inframonogenicHomogeneous_complete (hm : 0 < m) (k : ℕ) :
    iSupIndep (fun s : Fin (k / 2 + 1) =>
        (inframonogenicHomogeneous m (k - 2 * s)).map (positionSandwich m ^ (s : ℕ))) ∧
      ⨆ s : Fin (k / 2 + 1),
          (inframonogenicHomogeneous m (k - 2 * s)).map (positionSandwich m ^ (s : ℕ)) =
        (homogeneousCliffordSubmodule m k).restrictScalars ℝ := by
  obtain ⟨hsup, hind⟩ := layerRecursionPiece_spec (positionSandwich m)
    (positionSandwich_injective hm) (inframonogenicHomogeneous m)
    (fun n => (homogeneousCliffordSubmodule m n).restrictScalars ℝ)
    (fun _ hn => inframonogenicHomogeneous_of_lt_two hn)
    (fun n => by
      have h1 := inframonogenicHomogeneous_sup_positionSandwich (m := m) (k := n + 2) (by omega)
      have h2 := disjoint_inframonogenicHomogeneous_positionSandwich (m := m) (n + 2)
      rw [Nat.add_sub_cancel] at h1 h2
      exact ⟨h1, h2⟩) k
  have hF : ∀ s : Fin (k / 2 + 1), (inframonogenicHomogeneous m (k - 2 * s)).map
      (positionSandwich m ^ (s : ℕ)) =
        layerRecursionPiece (positionSandwich m) (inframonogenicHomogeneous m) k s := fun s => by
    rw [layerRecursionPiece, ite_eq_left (by omega)]
  simp only [hF]
  refine ⟨hind.comp Fin.val_injective, ?_⟩
  rw [← hsup]
  refine le_antisymm (iSup_le fun s => le_iSup (layerRecursionPiece _ _ k) s) (iSup_le fun p => ?_)
  by_cases h : 2 * p ≤ k
  · exact le_iSup_of_le (⟨p, by omega⟩ : Fin (k / 2 + 1)) le_rfl
  · rw [layerRecursionPiece, ite_eq_right h]; exact bot_le

end CliffordAnalysis

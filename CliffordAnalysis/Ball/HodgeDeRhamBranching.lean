/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HodgeDeRham
public import CliffordAnalysis.Ball.MonogenicBranchingOrthogonality

/-!
# The branching of the Hodge–de Rham spaces: [BDeSL12, Theorem 3, p. 307]

For `m = n + 1 ≥ 3` the embedding factors of Theorem 1, `X^{(r)}_{m,j}` =
`monogenicEmbeddingFactor n j r` acting by left multiplication (`Polynomial/MonogenicEmbeddingFactor.lean`),
satisfy the interface of `Spherical/HodgeDeRham.lean`
(`isMonogenicEmbeddingFamily_monogenicEmbeddingMap`, `isEmbeddingFactorFormula_monogenicEmbeddingMap`);
with them `hodgeDeRhamEmbeddingFactor n s t k j` is the printed
`X^{s,t,m}_{k,j} = X^{(k−j)}_{m,j} e_m^{s−t} + α X^{(k−1−j)}_{m,j+1}(β^{t−s}(x̲ ∧) + β^{t−s+1}(x̲ •)) e_m^{s−t+1}`.

* `hodgeDeRhamEmbeddingFactor_mem`, `exists_eq_sum_hodgeDeRhamEmbeddingFactor`,
  `eq_zero_of_sum_hodgeDeRhamEmbeddingFactor_eq_zero` — **Theorem 3** for `1 ≤ s ≤ m − 1`:
  `X^{s,t,m}_{k,j} H^t_j(ℝ^{m−1}) ⊆ H^s_k(ℝ^m)` (`t ∈ {s − 1, s}`, `j ≤ k`) and
  `H^s_k(ℝ^m) = ⨁_{j ≤ k} ⨁_{t=s−1}^{s} X^{s,t,m}_{k,j} H^t_j(ℝ^{m−1})`, existence and uniqueness of
  the decomposition;
* `gegenbauerInner_hodgeDeRhamEmbeddingFactor_eq_zero` — orthogonality in `L²(B_m)` (the
  Clifford-valued `∫_{B_m} f̄ g`) of the summands of indices `j`, `j'` with `|j − j'| ≥ 2`, from
  Theorem 1: a summand is `X^{(k−j)}_{m,j} Q_j + α X^{(k−1−j)}_{m,j+1} Q_{j+1}`, so only the index
  sets `{j, j + 1}` and `{j', j' + 1}` matter;
* `hodgeDeRham_branching_zero_printed'`, `hodgeDeRham_branching_top_printed` — **the printed
  theorem fails for `s = 0` and `s = m`** (`m ≥ 2`): `X^{0,0,m}_{1,0} 1` has the bivector part
  `(1/(m − 1)) x̲ e_m`, and `X^{m,m−1,m}_{1,0} e_{1⋯m−1}` the `(m − 2)`-vector part
  `−(1/(m − 1)) x̲ • e_{1⋯m−1}`, both with `α = 0`.

The orthogonality of the summands with `|j − j'| ≤ 1` (same `j`, `t = s` against `t = s − 1`; and
`j' = j + 1`, whose terms share the index `j + 1`), where only the scalar part of the pairing vanishes,
is `Ball/HodgeDeRhamOrthogonality.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

open ClassicalAnalysis Finset MvPolynomial CliffordPolynomial

variable {n : ℕ}

/-- `x̲ Q`, the product with the polynomial `x̲` of Theorem 1, is `lowerPositionOp n Q`. -/
private theorem lowerPosition_mul (Q : CliffordPolynomial (n + 1)) :
    lowerPosition n * Q = lowerPositionOp n Q := by
  have hsum : ∀ f : Fin (n + 1) → CliffordPolynomial (n + 1),
      ∑ i ∈ ({Fin.last n}ᶜ : Finset (Fin (n + 1))), f i = ∑ i : Fin n, f i.castSucc := by
    intro f
    have h1 := Finset.sum_compl_add_sum {Fin.last n} f
    rw [Fin.sum_univ_castSucc, sum_singleton] at h1
    exact add_right_cancel h1
  rw [lowerPositionOp_apply, lowerIndices, hsum, lowerPosition, Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← polynomialCoordinateMultiplication_eq_mul, ← smul_eq_ofClifford_mul]
  rfl

/-- `x̲ e_m Q = x̲ (e_m Q)`. -/
private theorem lowerPositionLast_mul (Q : CliffordPolynomial (n + 1)) :
    lowerPositionLast n * Q = lowerPositionOp n (mulGenLast n Q) := by
  rw [lowerPositionLast, mul_assoc, ← smul_eq_ofClifford_mul, lowerPosition_mul, mulGenLast,
    polyCoeffMap_mulLeft]

/-- Theorem 1's embedding factors as the operator family `X r j = X^{(r)}_{m,j}`. -/
def monogenicEmbeddingOps (n : ℕ) : ℕ → ℕ → Module.End ℝ (CliffordPolynomial (n + 1)) :=
  fun r j => monogenicEmbeddingMap n j r

theorem isMonogenicEmbeddingFamily_monogenicEmbeddingMap (hn : 2 ≤ n) :
    IsMonogenicEmbeddingFamily n (monogenicEmbeddingOps n) := by
  have h : ∀ j : ℕ, 0 < (n : ℝ) - 1 + 2 * j := fun j => by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  refine ⟨fun j Q _ => ?_, fun s j Q hQ => ?_, fun s j Q hQ => ?_⟩
  · simp only [monogenicEmbeddingOps, monogenicEmbeddingMap_apply, monogenicEmbeddingFactor_zero]
    exact one_mul Q
  · have := monogenicEmbeddingFactor_mul_mem (h j) (Nat.le_add_left j s) hQ
    rwa [Nat.add_sub_cancel] at this
  · exact polynomialPartialDerivative_last_monogenicEmbeddingFactor_mul (h j) s hQ

theorem isEmbeddingFactorFormula_monogenicEmbeddingMap :
    IsEmbeddingFactorFormula n (monogenicEmbeddingOps n) (fun r j => harmonicEmbeddingFactor ℝ n j r) := by
  intro r j Q
  simp only [monogenicEmbeddingOps, monogenicEmbeddingMap_apply]
  rcases r with _ | r
  · simp only [monogenicEmbeddingFactor_zero, harmonicEmbeddingFactor_zero, ↓reduceIte,
      ofMvPolynomial_one, ofMvPolynomial_zero]
    rw [one_mul, zero_mul, smul_zero, add_zero]
  · simp only [monogenicEmbeddingFactor_succ, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [add_mul, smul_mul_assoc, mul_assoc, lowerPositionLast_mul]
    rfl

/-- **The embedding factor `X^{s,t,m}_{k,j}`** of [BDeSL12, Theorem 3, p. 307], over the
embedding factors `X^{(r)}_{m,j}` of Theorem 1. -/
def hodgeDeRhamEmbeddingFactor (n s t k j : ℕ) : Module.End ℝ (CliffordPolynomial (n + 1)) :=
  hdrEmbeddingFactor (monogenicEmbeddingOps n) s t k j

/-- **Theorem 3, membership**: `X^{s,t,m}_{k,j} H ∈ H^s_k(ℝ^m)` for `H ∈ H^t_j(ℝ^{m−1})`,
`t ∈ {s − 1, s}`, `j ≤ k`, `1 ≤ s ≤ m − 1`, `m ≥ 3`. -/
theorem hodgeDeRhamEmbeddingFactor_mem (hn : 2 ≤ n) {s t k j : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n)
    {H : CliffordPolynomial (n + 1)} (hH : H ∈ lowerHodgeDeRhamSubmodule n t j)
    (hst : t = s ∨ t + 1 = s) (hjk : j ≤ k) :
    hodgeDeRhamEmbeddingFactor n s t k j H ∈ hodgeDeRhamSubmodule (n + 1) s k :=
  (hodgeDeRham_branching (isMonogenicEmbeddingFamily_monogenicEmbeddingMap hn)
    isEmbeddingFactorFormula_monogenicEmbeddingMap hs hsn k).1 t j H hH hst hjk

/-- **Theorem 3, spanning**: every `P ∈ H^s_k(ℝ^m)`, `1 ≤ s ≤ m − 1`, `m ≥ 3`, is
`∑_{j ≤ k} ∑_{t=s−1}^{s} X^{s,t,m}_{k,j} H_{j,t}` with `H_{j,t} ∈ H^t_j(ℝ^{m−1})`. -/
theorem exists_eq_sum_hodgeDeRhamEmbeddingFactor (hn : 2 ≤ n) {s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n)
    (k : ℕ) {P : CliffordPolynomial (n + 1)} (hP : P ∈ hodgeDeRhamSubmodule (n + 1) s k) :
    ∃ H : ℕ → ℕ → CliffordPolynomial (n + 1), (∀ j t, H j t ∈ lowerHodgeDeRhamSubmodule n t j) ∧
      P = ∑ j ∈ range (k + 1), ∑ t ∈ ({s - 1, s} : Finset ℕ),
        hodgeDeRhamEmbeddingFactor n s t k j (H j t) :=
  (hodgeDeRham_branching (isMonogenicEmbeddingFamily_monogenicEmbeddingMap hn)
    isEmbeddingFactorFormula_monogenicEmbeddingMap hs hsn k).2.1 P hP

/-- **Theorem 3, directness**: the decomposition is unique. -/
theorem eq_zero_of_sum_hodgeDeRhamEmbeddingFactor_eq_zero (hn : 2 ≤ n) {s : ℕ} (hs : 1 ≤ s)
    (hsn : s ≤ n) (k : ℕ) {H : ℕ → ℕ → CliffordPolynomial (n + 1)}
    (hH : ∀ j t, H j t ∈ lowerHodgeDeRhamSubmodule n t j)
    (h : ∑ j ∈ range (k + 1), ∑ t ∈ ({s - 1, s} : Finset ℕ),
      hodgeDeRhamEmbeddingFactor n s t k j (H j t) = 0) :
    ∀ j ≤ k, ∀ t ∈ ({s - 1, s} : Finset ℕ), H j t = 0 :=
  (hodgeDeRham_branching (isMonogenicEmbeddingFamily_monogenicEmbeddingMap hn)
    isEmbeddingFactorFormula_monogenicEmbeddingMap hs hsn k).2.2 H hH h

/-- A summand `X^{s,t,m}_{k,j} H` is `X^{(k−j)}_{m,j} Q + c X^{(r)}_{m,j+1} G` with
`Q ∈ M_j(ℝ^{m−1}, Cl_m)`, `G ∈ M_{j+1}(ℝ^{m−1}, Cl_m)`. -/
private theorem hodgeDeRhamEmbeddingFactor_eq_add {s t k j : ℕ} {H : CliffordPolynomial (n + 1)}
    (hH : H ∈ lowerHodgeDeRhamSubmodule n t j) (hst : t = s ∨ t + 1 = s) :
    ∃ Q ∈ lowerMonogenicSubmodule n j, ∃ G ∈ lowerMonogenicSubmodule n (j + 1), ∃ (c : ℝ) (r : ℕ),
      hodgeDeRhamEmbeddingFactor n s t k j H =
        monogenicEmbeddingFactor n j (k - j) * Q + c • (monogenicEmbeddingFactor n (j + 1) r * G) := by
  refine ⟨_, mulGenLast_pow_mem_lowerMonogenic (s - t) hH.1, ?_⟩
  simp only [hodgeDeRhamEmbeddingFactor, hdrEmbeddingFactor, LinearMap.add_apply, mul_apply_eq_comp,
    monogenicEmbeddingOps, monogenicEmbeddingMap_apply]
  by_cases hc : j < k ∧ hdrAlpha n t j ≠ 0
  · refine ⟨_, hdrSecondFactor_mem_lower hH hst hc.2, hdrAlpha n t j, k - 1 - j, ?_⟩
    simp only [hc.1, ↓reduceIte, LinearMap.smul_apply, mul_apply_eq_comp, monogenicEmbeddingMap_apply]
  · refine ⟨0, Submodule.zero_mem _, 0, 0, ?_⟩
    rw [zero_smul, add_zero]
    split_ifs with hj
    · rw [not_and_or, not_not] at hc
      rcases hc with hc | hc
      · exact absurd hj hc
      · rw [hc, zero_smul, LinearMap.zero_apply, add_zero]
    · rw [LinearMap.zero_apply, add_zero]

/-- **Orthogonality of the summands with `|j − j'| ≥ 2`** in `L²(B_m)` [BDeSL12, Theorem 3, p. 307]:
the Clifford-valued `∫_{B_m} (X^{s,t,m}_{k,j} H)‾ X^{s,t',m}_{k,j'} H' dx` vanishes. -/
theorem gegenbauerInner_hodgeDeRhamEmbeddingFactor_eq_zero (hn : 0 < n) {s t t' k j j' : ℕ}
    (hjj' : j + 1 < j' ∨ j' + 1 < j) {H H' : CliffordPolynomial (n + 1)}
    (hH : H ∈ lowerHodgeDeRhamSubmodule n t j) (hH' : H' ∈ lowerHodgeDeRhamSubmodule n t' j')
    (hst : t = s ∨ t + 1 = s) (hst' : t' = s ∨ t' + 1 = s) :
    gegenbauerInner 0 (hodgeDeRhamEmbeddingFactor n s t k j H)
      (hodgeDeRhamEmbeddingFactor n s t' k j' H') = 0 := by
  obtain ⟨Q, hQ, G, hG, c, r, e⟩ := hodgeDeRhamEmbeddingFactor_eq_add (k := k) hH hst
  obtain ⟨Q', hQ', G', hG', c', r', e'⟩ := hodgeDeRhamEmbeddingFactor_eq_add (k := k) hH' hst'
  have hα : (-1 : ℝ) < 0 := by norm_num
  have o : ∀ {a b : ℕ} {A B : CliffordPolynomial (n + 1)} (u v : ℕ), a ≠ b →
      A ∈ lowerMonogenicSubmodule n a → B ∈ lowerMonogenicSubmodule n b →
      gegenbauerInner 0 (monogenicEmbeddingFactor n a u * A) (monogenicEmbeddingFactor n b v * B) = 0 :=
    fun u v hab hA hB => gegenbauerInner_monogenicEmbeddingFactor_mul_eq_zero hn hα hab u v hA hB
  have hn' : 0 < n + 1 := Nat.succ_pos n
  rw [e, e', gegenbauerInner_add_left hn' hα, gegenbauerInner_add_right hn' hα,
    gegenbauerInner_add_right hn' hα]
  simp only [gegenbauerInner_smul_left, gegenbauerInner_smul_right]
  rw [o _ _ (by omega) hQ hQ', o _ _ (by omega) hQ hG', o _ _ (by omega) hG hQ',
    o _ _ (by omega) hG hG']
  simp

/-- **The printed Theorem 3 fails for `s = 0`** (`m ≥ 2`): `1 ∈ H^0_0(ℝ^{m−1})`, but
`X^{0,0,m}_{1,0} 1 = F^{(1)}_{m,0} + (1/(m − 1)) x̲ e_m ∉ H^0_1(ℝ^m)`. -/
theorem hodgeDeRham_branching_zero_printed' (hn : 1 ≤ n) :
    (1 : CliffordPolynomial (n + 1)) ∈ lowerHodgeDeRhamSubmodule n 0 0 ∧
      hodgeDeRhamEmbeddingFactor n 0 0 1 0 1 ∉ hodgeDeRhamSubmodule (n + 1) 0 1 :=
  hodgeDeRham_branching_zero_printed hn isEmbeddingFactorFormula_monogenicEmbeddingMap
    (harmonicEmbeddingFactor_zero _ _)

/-- The pseudoscalar `e_{1⋯m−1}` of `ℝ^{m−1}`, a constant in `H^{m−1}_0(ℝ^{m−1})`. -/
def lowerPseudoscalar (n : ℕ) : CliffordPolynomial (n + 1) :=
  ofClifford (euclideanCliffordMonomial (n + 1) {Fin.last n}ᶜ)

private theorem lowerPseudoscalar_mem : lowerPseudoscalar n ∈ lowerHodgeDeRhamSubmodule n n 0 := by
  refine ⟨mem_lowerMonogenicSubmodule_polyPartial.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · exact CliffordPolynomial.ofClifford_mem_degree_zero _
  · rw [polynomialDirac_eq_sum]
    exact sum_eq_zero fun i _ => by
      change _ • (_ ⊗ₜ[ℝ] MvPolynomial.pderiv i 1) = 0
      rw [MvPolynomial.pderiv_one, TensorProduct.tmul_zero, smul_zero]
  · change _ ⊗ₜ[ℝ] MvPolynomial.pderiv _ 1 = 0
    rw [MvPolynomial.pderiv_one, TensorProduct.tmul_zero]
  · change polyCoeffMap _ (_ ⊗ₜ[ℝ] (1 : MvPolynomial _ ℝ)) = _
    rw [polyCoeffMap_tmul, cliffordCoordFilter_monomial]
    simp [lowerFilter, Finset.card_compl]
    rfl

/-- **The printed Theorem 3 fails for `s = m`** (`m ≥ 2`): `e_{1⋯m−1} ∈ H^{m−1}_0(ℝ^{m−1})`, but
`X^{m,m−1,m}_{1,0} e_{1⋯m−1} = F^{(1)}_{m,0} e_m e_{1⋯m−1} − (1/(m − 1)) x̲ • e_{1⋯m−1}` (`α = 0`)
has a nonzero `(m − 2)`-vector part, so it is not in `H^m_1(ℝ^m)`. -/
theorem hodgeDeRham_branching_top_printed (hn : 1 ≤ n) :
    lowerPseudoscalar n ∈ lowerHodgeDeRhamSubmodule n n 0 ∧
      hodgeDeRhamEmbeddingFactor n (n + 1) n 1 0 (lowerPseudoscalar n) ∉
        hodgeDeRhamSubmodule (n + 1) (n + 1) 1 := by
  refine ⟨lowerPseudoscalar_mem, fun hmem => ?_⟩
  have hH := (lowerPseudoscalar_mem (n := n)).2
  set H := lowerPseudoscalar n
  set xo := positionOuterOn (lowerIndices n)
  set xi := positionInnerOn (lowerIndices n)
  have hxo : xo H = 0 := eq_zero_of_mem_lowerFilter_of_lt (Nat.lt_succ_self n)
    (positionOuterOn_mem_lowerFilter hH)
  have hX : hodgeDeRhamEmbeddingFactor n (n + 1) n 1 0 H =
      ofMvPolynomial (harmonicEmbeddingFactor ℝ n 0 1) * mulGenLast n H +
        (-((1 : ℝ) / n)) • xi H := by
    simp only [hodgeDeRhamEmbeddingFactor, hdrEmbeddingFactor, hdrAlpha, or_true, ↓reduceIte,
      zero_smul, zero_lt_one, add_zero, Nat.sub_zero, show n + 1 - n = 1 by omega, pow_one,
      mul_apply_eq_comp]
    rw [isEmbeddingFactorFormula_monogenicEmbeddingMap]
    simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, zero_add, harmonicEmbeddingFactor_zero,
      ofMvPolynomial_one, Nat.cast_zero, mul_zero, add_zero]
    rw [one_mul, mulGenLast_mulGenLast_apply, map_neg, lowerPositionOp, LinearMap.add_apply, hxo,
      zero_add, smul_neg]
    exact congrArg _ (neg_smul _ _).symm
  have hg := hmem.2
  rw [hX] at hg
  have mz : ∀ a : CliffordPolynomial (n + 1), a * 0 = 0 := fun a => mul_zero a
  have hxi : xi H ∈ gradePolynomials (n + 1) (n - 1) :=
    mem_gradePolynomials_of_mem_lowerFilter (positionInnerOn_mem_lowerFilter hH)
  have hm : mulGenLast n H ∈ gradePolynomials (n + 1) (n + 1) := mulGenLast_mem_gradePolynomials hH
  have h2 := polyCoeffMap_eq_zero_of_disjoint (q := fun A : Finset (Fin (n + 1)) => A.card = n - 1)
    (fun A (hA : A.card = n + 1) hA' => by omega) hg
  rw [map_add, polyCoeffMap_ofMvPolynomial_mul,
    polyCoeffMap_eq_zero_of_disjoint (fun A (hA : A.card = n + 1) hA' => by omega) hm, mz,
    zero_add, map_smul, mem_coordFilterPolynomials.mp hxi, smul_eq_zero] at h2
  have hc : -((1 : ℝ) / n) ≠ 0 := by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp [this]
  have hzero : lowerPositionOp n H = 0 := by
    rw [lowerPositionOp, LinearMap.add_apply, hxo, zero_add]
    exact h2.resolve_left hc
  exact lowerPositionOp_ofClifford_ne_zero hn
    (by rw [← euclideanCliffordBasis_eq_monomial]; exact (euclideanCliffordBasis _).ne_zero _) hzero

end CliffordAnalysis

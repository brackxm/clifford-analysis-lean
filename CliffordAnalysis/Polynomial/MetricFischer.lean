/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.MetricPolynomial
public import CliffordAnalysis.Polynomial.SpinorFischer
public import CliffordAnalysis.Polynomial.PolyaxialFischer

/-!
# The metric dependent Fischer decompositions

[BDeSS06f, §§2.4–2.6] on Clifford polynomials, transferred from the Euclidean library along
`f ↦ f ∘ B` (`metricSubst`, `CliffordAnalysis/Polynomial/MetricPolynomial.lean`):

* `metricMonogenicSubmodule G k` — **`M⁺_ℓ(k)`**, the left monogenic homogeneous polynomials of
  degree `k`; `metricRightMonogenicSubmodule G k` — **`M⁺_r(k)`**; `metricHarmonicSubmodule G k`
  — **`H(k)`**, the solid `g`-spherical harmonics;
* `metricFischer_exists_unique`, `metricFischer_sup`, `metricFischer_disjoint` — **the Fischer
  decomposition** `𝒫_k = M⁺_ℓ(k) ⊕⊥ x𝒫_{k−1}`; `metricMonogenicDecomposition_exists`,
  `metricMonogenicDecomposition_unique`, `metricFischerPairing_positionPower_eq_zero` — **the
  monogenic decomposition** `R_k = ∑ₛ xˢP_{k−s}`, unique and orthogonal;
* `metricFischerPairing_eq_zero_of_ne` — the spaces `𝒫_k` are mutually orthogonal;
* `metricPolyAngular_positionPower_even`, `…_odd`, `metricPolyDirac_positionPower_succ` — **the
  eigenvalues of `Γ` on `xˢP_k` and `∂[xˢP_k] = B_{s,k} x^{s−1}P_k`**;
* `isHomogeneousOperator_iff` — **an operator is homogeneous of degree `ℓ` iff `[E, A] = ℓA`**;
* `metricHarmonic_sup`, `metricHarmonic_disjoint` — **`H(k) = M⁺_ℓ(k) ⊕ xM⁺_ℓ(k − 1)`**;
  `metricHarmonicDecomposition_exists`, `…_unique` — **the `g`-harmonic Fischer decomposition**
  `R_k = ∑_{2s ≤ k} ‖x‖^{2s} S_{k−2s}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Matrix ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}

/-- `(−r) • f = −(r • f)` for real `r`. -/
theorem real_neg_smul_cliffordPolynomial (r : ℝ) (f : CliffordPolynomial m) :
    (-r) • f = -(r • f) :=
  eq_neg_of_add_eq_zero_left (by rw [← add_smul, neg_add_cancel, zero_smul])

/-- `(r − s) • f = r • f − s • f` for real `r`, `s`. -/
theorem real_sub_smul_cliffordPolynomial (r s : ℝ) (f : CliffordPolynomial m) :
    (r - s) • f = r • f - s • f :=
  eq_sub_of_add_eq (by rw [← add_smul, sub_add_cancel])

theorem metricSubst_eq_zero_iff (hG : G.PosDef) {f : CliffordPolynomial m} :
    metricSubst G f = 0 ↔ f = 0 := by
  rw [← metricSubstEquiv_apply hG]
  exact (metricSubstEquiv hG).map_eq_zero_iff

/-! ## The spaces `M⁺_ℓ(k)`, `M⁺_r(k)`, `H(k)` -/

/-- **`M⁺_ℓ(k)`**: the left monogenic homogeneous polynomials of degree `k`, the solid inner
spherical monogenics of order `k`. -/
def metricMonogenicSubmodule (G : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    Submodule ℝ (CliffordPolynomial m) :=
  (homogeneousCliffordSubmodule m k).restrictScalars ℝ ⊓ LinearMap.ker (metricPolyDirac G)

/-- **`M⁺_r(k)`**: the right monogenic homogeneous polynomials of degree `k`. -/
def metricRightMonogenicSubmodule (G : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    Submodule ℝ (CliffordPolynomial m) :=
  (homogeneousCliffordSubmodule m k).restrictScalars ℝ ⊓ LinearMap.ker (metricPolyRightDirac G)

/-- **`H(k)`**: the solid `g`-spherical harmonics, homogeneous of degree `k` with `Δ_g S = 0`. -/
def metricHarmonicSubmodule (G : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    Submodule ℝ (CliffordPolynomial m) :=
  (homogeneousCliffordSubmodule m k).restrictScalars ℝ ⊓ LinearMap.ker (metricPolyLaplacian G)

theorem mem_metricMonogenicSubmodule {k : ℕ} {f : CliffordPolynomial m} :
    f ∈ metricMonogenicSubmodule G k ↔
      f ∈ homogeneousCliffordSubmodule m k ∧ metricPolyDirac G f = 0 := Iff.rfl

theorem mem_metricRightMonogenicSubmodule {k : ℕ} {f : CliffordPolynomial m} :
    f ∈ metricRightMonogenicSubmodule G k ↔
      f ∈ homogeneousCliffordSubmodule m k ∧ metricPolyRightDirac G f = 0 := Iff.rfl

theorem mem_metricHarmonicSubmodule {k : ℕ} {f : CliffordPolynomial m} :
    f ∈ metricHarmonicSubmodule G k ↔
      f ∈ homogeneousCliffordSubmodule m k ∧ metricPolyLaplacian G f = 0 := Iff.rfl

theorem metricSubst_mem_metricMonogenic_iff (hG : G.PosDef) {k : ℕ} {f : CliffordPolynomial m} :
    metricSubst G f ∈ metricMonogenicSubmodule G k ↔ f ∈ homogeneousMonogenicSubmodule m k := by
  rw [mem_metricMonogenicSubmodule, mem_homogeneousMonogenicSubmodule,
    metricSubst_mem_homogeneous_iff hG, metricPolyDirac_metricSubst hG,
    metricSubst_eq_zero_iff hG]
  rfl

theorem metricSubst_mem_metricHarmonic_iff (hG : G.PosDef) {k : ℕ} {f : CliffordPolynomial m} :
    metricSubst G f ∈ metricHarmonicSubmodule G k ↔ f ∈ homogeneousHarmonicSubmodule m k := by
  rw [mem_metricHarmonicSubmodule, mem_homogeneousHarmonicSubmodule,
    metricSubst_mem_homogeneous_iff hG, metricPolyLaplacian_metricSubst hG,
    metricSubst_eq_zero_iff hG]
  rfl

/-- **The vector variable is injective** on Clifford polynomials, `m ≥ 1`. -/
theorem metricPolyPosition_injective (hm : 0 < m) (hG : G.PosDef) :
    Function.Injective (metricPolyPosition G) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  obtain ⟨f', rfl⟩ := exists_metricSubst_eq hG f
  rw [metricPolyPosition_metricSubst, metricSubst_eq_zero_iff hG] at hf
  have h0 : f' = 0 := polynomialPositionLinearMap_injective hm
    (show polynomialPositionLinearMap f' = polynomialPositionLinearMap 0 by
      rw [map_zero]; exact hf)
  rw [h0, map_zero]

/-- The powers `xˢ`. -/
theorem metricPolyPosition_pow_metricSubst (G : Matrix (Fin m) (Fin m) ℝ) (s : ℕ)
    (f : CliffordPolynomial m) :
    (metricPolyPosition G ^ s) (metricSubst G f) = metricSubst G (polynomialPositionPower s f) := by
  induction s with
  | zero => rfl
  | succ s ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, metricPolyPosition_metricSubst,
        polynomialPositionPower_succ]

/-- The powers `‖x‖^{2s}`. -/
theorem metricPolyRadiusSq_pow_metricSubst (hG : G.PosDef) (s : ℕ) (f : CliffordPolynomial m) :
    (metricPolyRadiusSq G ^ s) (metricSubst G f) = metricSubst G (polynomialRadiusPower s f) := by
  induction s with
  | zero => rfl
  | succ s ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, metricPolyRadiusSq_metricSubst hG,
        polynomialRadiusPower_succ]

theorem metricPolyPosition_mem_homogeneous {k : ℕ} {f : CliffordPolynomial m}
    (hG : G.PosDef) (hf : f ∈ homogeneousCliffordSubmodule m k) :
    metricPolyPosition G f ∈ homogeneousCliffordSubmodule m (k + 1) := by
  obtain ⟨f', rfl⟩ := exists_metricSubst_eq hG f
  rw [metricPolyPosition_metricSubst, metricSubst_mem_homogeneous_iff hG]
  exact polynomialPosition_mem_homogeneous ((metricSubst_mem_homogeneous_iff hG).1 hf)

theorem metricPolyPosition_pow_mem_homogeneous {k : ℕ} {f : CliffordPolynomial m}
    (hG : G.PosDef) (s : ℕ) (hf : f ∈ homogeneousCliffordSubmodule m k) :
    (metricPolyPosition G ^ s) f ∈ homogeneousCliffordSubmodule m (k + s) := by
  obtain ⟨f', rfl⟩ := exists_metricSubst_eq hG f
  rw [metricPolyPosition_pow_metricSubst, metricSubst_mem_homogeneous_iff hG]
  exact polynomialPositionPower_mem_homogeneous s ((metricSubst_mem_homogeneous_iff hG).1 hf)

/-! ## The Fischer decomposition -/

theorem polynomialPosition_finsetSum {ι : Type*} (t : Finset ι) (f : ι → CliffordPolynomial m) :
    polynomialPosition (∑ i ∈ t, f i) = ∑ i ∈ t, polynomialPosition (f i) :=
  map_sum (polynomialPositionLinearMap (n := m)) f t

/-- **The orthogonality of the Fischer decomposition**: `(xR, P) = 0` for `P ∈ M⁺_ℓ(k)`. -/
theorem metricFischerPairing_metricPolyPosition_monogenic (hG : G.PosDef) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ metricMonogenicSubmodule G k)
    (R : CliffordPolynomial m) : metricFischerPairing G (metricPolyPosition G R) P = 0 := by
  rw [metricFischerPairing_metricPolyPosition hG, (mem_metricMonogenicSubmodule.1 hP).2,
    metricFischerPairing, cliffordFischerInner_zero_right, neg_zero]

/-- `M⁺_ℓ(k) ∩ x𝒫 = 0`. -/
theorem eq_zero_of_metricMonogenic_eq_metricPolyPosition (hG : G.PosDef) {k : ℕ}
    {P R : CliffordPolynomial m} (hP : P ∈ metricMonogenicSubmodule G k)
    (h : P = metricPolyPosition G R) : P = 0 := by
  rw [← metricFischerInner_self_eq_zero_iff hG, metricFischerInner]
  conv_lhs => arg 2; arg 2; rw [h]
  rw [metricFischerPairing_metricPolyPosition_monogenic hG hP, map_zero]

/-- **Theorem 2.24 (i), the Fischer decomposition**: every `R_{k+1} ∈ 𝒫_{k+1}` is uniquely
`P_{k+1} + xR_k`, `P_{k+1} ∈ M⁺_ℓ(k + 1)`, `R_k ∈ 𝒫_k`. -/
theorem metricFischer_exists_unique (hm : 0 < m) (hG : G.PosDef) {k : ℕ}
    {R : CliffordPolynomial m} (hR : R ∈ homogeneousCliffordSubmodule m (k + 1)) :
    ∃! p : CliffordPolynomial m × CliffordPolynomial m,
      p.1 ∈ metricMonogenicSubmodule G (k + 1) ∧ p.2 ∈ homogeneousCliffordSubmodule m k ∧
        R = p.1 + metricPolyPosition G p.2 := by
  obtain ⟨R', rfl⟩ := exists_metricSubst_eq hG R
  have hR' := (metricSubst_mem_homogeneous_iff hG).1 hR
  obtain ⟨M, hM, hsum⟩ := homogeneousCliffordFischer_classical_exists hm ⟨R', hR'⟩
  have hmem : ∀ s ∈ Finset.range (k + 1), polynomialPositionPower s (M (s + 1)) ∈
      homogeneousCliffordSubmodule m k := fun s hs => by
    have h := polynomialPositionPower_mem_homogeneous s
      ((mem_homogeneousMonogenicSubmodule _).1 (hM (s + 1) (by simp at hs ⊢; omega))).1
    rwa [show k + 1 - (s + 1) + s = k by simp at hs; omega] at h
  refine ⟨(metricSubst G (M 0),
    metricSubst G (∑ s ∈ Finset.range (k + 1), polynomialPositionPower s (M (s + 1)))),
    ⟨(metricSubst_mem_metricMonogenic_iff hG).2 (hM 0 (by simp)),
      (metricSubst_mem_homogeneous_iff hG).2 (Submodule.sum_mem _ hmem), ?_⟩, ?_⟩
  · simp only
    rw [show R' = _ from hsum, Finset.sum_range_succ', metricPolyPosition_metricSubst,
      ← map_add, add_comm, polynomialPosition_finsetSum]
    rfl
  · rintro ⟨P', Q'⟩ ⟨hP', hQ', hR''⟩
    simp only at hP' hQ' hR''
    set P := metricSubst G (M 0)
    set Q := metricSubst G (∑ s ∈ Finset.range (k + 1), polynomialPositionPower s (M (s + 1)))
    have hPQ : metricSubst G R' = P + metricPolyPosition G Q := by
      rw [show R' = _ from hsum, Finset.sum_range_succ', metricPolyPosition_metricSubst,
        ← map_add, add_comm, polynomialPosition_finsetSum]
      rfl
    have hP : P ∈ metricMonogenicSubmodule G (k + 1) :=
      (metricSubst_mem_metricMonogenic_iff hG).2 (hM 0 (by simp))
    have hdiff : P' - P = metricPolyPosition G (Q - Q') := by
      rw [map_sub, sub_eq_sub_iff_add_eq_add, ← hR'', hPQ, add_comm]
    have h0 := eq_zero_of_metricMonogenic_eq_metricPolyPosition hG
      (Submodule.sub_mem _ hP' hP) hdiff
    have hP'P : P' = P := sub_eq_zero.1 h0
    have hQ : Q' = Q := by
      have h1 : metricPolyPosition G (Q - Q') = 0 := by rw [← hdiff, h0]
      exact (sub_eq_zero.1 ((injective_iff_map_eq_zero _).1
        (metricPolyPosition_injective hm hG) _ h1)).symm
    rw [hP'P, hQ]

/-- **Theorem 2.24 (ii)**: `𝒫_{k+1} = M⁺_ℓ(k + 1) + x𝒫_k`. -/
theorem metricFischer_sup (hm : 0 < m) (hG : G.PosDef) (k : ℕ) :
    metricMonogenicSubmodule G (k + 1) ⊔
        ((homogeneousCliffordSubmodule m k).restrictScalars ℝ).map (metricPolyPosition G) =
      (homogeneousCliffordSubmodule m (k + 1)).restrictScalars ℝ := by
  refine le_antisymm (sup_le inf_le_left ?_) fun R hR => ?_
  · rintro _ ⟨Q, hQ, rfl⟩
    exact metricPolyPosition_mem_homogeneous hG hQ
  · obtain ⟨⟨P, Q⟩, ⟨hP, hQ, hPQ⟩, -⟩ := metricFischer_exists_unique hm hG hR
    rw [hPQ]
    exact Submodule.add_mem_sup hP ⟨Q, hQ, rfl⟩

/-- **Theorem 2.24 (ii)**: the sum `M⁺_ℓ(k) + x𝒫` is direct. -/
theorem metricFischer_disjoint (hG : G.PosDef) (k : ℕ) (W : Submodule ℝ (CliffordPolynomial m)) :
    Disjoint (metricMonogenicSubmodule G k) (W.map (metricPolyPosition G)) := by
  rw [Submodule.disjoint_def]
  rintro P hP ⟨Q, -, hQ⟩
  exact eq_zero_of_metricMonogenic_eq_metricPolyPosition hG hP hQ.symm

/-! ## The monogenic decomposition -/

/-- **Theorem 2.25, existence**: `R_k = ∑_{s=0}^{k} xˢ P_{k−s}`, `P_{k−s} ∈ M⁺_ℓ(k − s)`. -/
theorem metricMonogenicDecomposition_exists (hm : 0 < m) (hG : G.PosDef) {k : ℕ}
    {R : CliffordPolynomial m} (hR : R ∈ homogeneousCliffordSubmodule m k) :
    ∃ P : ℕ → CliffordPolynomial m,
      (∀ s ∈ Finset.range (k + 1), P s ∈ metricMonogenicSubmodule G (k - s)) ∧
        R = ∑ s ∈ Finset.range (k + 1), (metricPolyPosition G ^ s) (P s) := by
  obtain ⟨R', rfl⟩ := exists_metricSubst_eq hG R
  obtain ⟨M, hM, hsum⟩ := homogeneousCliffordFischer_classical_exists hm
    ⟨R', (metricSubst_mem_homogeneous_iff hG).1 hR⟩
  refine ⟨fun s => metricSubst G (M s),
    fun s hs => (metricSubst_mem_metricMonogenic_iff hG).2 (hM s hs), ?_⟩
  rw [show R' = _ from hsum, map_sum]
  exact Finset.sum_congr rfl fun s _ => (metricPolyPosition_pow_metricSubst G s _).symm

/-- **Theorem 2.25, uniqueness**. -/
theorem metricMonogenicDecomposition_unique (hm : 0 < m) (hG : G.PosDef) {k : ℕ}
    {P P' : ℕ → CliffordPolynomial m}
    (hP : ∀ s ∈ Finset.range (k + 1), P s ∈ metricMonogenicSubmodule G (k - s))
    (hP' : ∀ s ∈ Finset.range (k + 1), P' s ∈ metricMonogenicSubmodule G (k - s))
    (h : ∑ s ∈ Finset.range (k + 1), (metricPolyPosition G ^ s) (P s) =
      ∑ s ∈ Finset.range (k + 1), (metricPolyPosition G ^ s) (P' s)) :
    ∀ s ∈ Finset.range (k + 1), P s = P' s := by
  set Ψ := cliffordLinearSubst (fun j k => (metricFactor G)⁻¹ j k)
  have hΦ : ∀ f, metricSubst G (Ψ f) = f := metricSubst_cliffordLinearSubst_inv hG
  have hM : ∀ {Q : ℕ → CliffordPolynomial m},
      (∀ s ∈ Finset.range (k + 1), Q s ∈ metricMonogenicSubmodule G (k - s)) →
        ∀ s ∈ Finset.range (k + 1), Ψ (Q s) ∈ homogeneousMonogenicSubmodule m (k - s) :=
    fun hQ s hs => (metricSubst_mem_metricMonogenic_iff hG).1 (by rw [hΦ]; exact hQ s hs)
  have hsum : ∀ Q : ℕ → CliffordPolynomial m,
      ∑ s ∈ Finset.range (k + 1), (metricPolyPosition G ^ s) (Q s) =
        metricSubst G (∑ s ∈ Finset.range (k + 1), polynomialPositionPower s (Ψ (Q s))) := by
    intro Q
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ => by
      rw [← metricPolyPosition_pow_metricSubst, hΦ]
  rw [hsum, hsum] at h
  have hu := homogeneousCliffordFischer_classical_unique hm (hM hP) (hM hP')
    (metricSubst_injective hG h)
  intro s hs
  rw [← hΦ (P s), ← hΦ (P' s), hu s hs]

/-- **Theorem 2.25, orthogonality**: `(xˢP, xᵗQ) = 0` for `s ≠ t`, `P`, `Q` monogenic. -/
theorem metricFischerPairing_positionPower_eq_zero (hG : G.PosDef) {k l : ℕ}
    {P Q : CliffordPolynomial m} (hP : P ∈ metricMonogenicSubmodule G k)
    (hQ : Q ∈ metricMonogenicSubmodule G l) {s t : ℕ} (hst : s ≠ t) :
    metricFischerPairing G ((metricPolyPosition G ^ s) P) ((metricPolyPosition G ^ t) Q) = 0 := by
  obtain ⟨P', rfl⟩ := exists_metricSubst_eq hG P
  obtain ⟨Q', rfl⟩ := exists_metricSubst_eq hG Q
  have hP' := (mem_homogeneousMonogenicSubmodule _).1
    ((metricSubst_mem_metricMonogenic_iff hG).1 hP)
  have hQ' := (mem_homogeneousMonogenicSubmodule _).1
    ((metricSubst_mem_metricMonogenic_iff hG).1 hQ)
  rw [metricPolyPosition_pow_metricSubst, metricPolyPosition_pow_metricSubst,
    metricFischerPairing_metricSubst hG]
  rcases lt_or_gt_of_ne hst with h | h
  · exact cliffordFischerInner_polynomialPositionPower_eq_zero_of_lt hP'.2 hQ'.1 hQ'.2 s t h
  · rw [← cliffordFischerInner_conj, cliffordFischerInner_polynomialPositionPower_eq_zero_of_lt
      hQ'.2 hP'.1 hP'.2 t s h, map_zero]

/-! ## The spaces `𝒫_k` are mutually orthogonal -/

/-- The Euler operator is symmetric for the Euclidean Fischer pairing. -/
theorem cliffordFischerInner_polynomialEuler (f g : CliffordPolynomial m) :
    cliffordFischerInner (polynomialEuler f) g = cliffordFischerInner f (polynomialEuler g) := by
  rw [polynomialEuler_eq_sum, polynomialEuler_eq_sum, cliffordFischerInner_sum_left,
    cliffordFischerInner_sum_right]
  exact Finset.sum_congr rfl fun i _ => by
    rw [cliffordFischerInner_polynomialCoordinateMultiplication,
      cliffordFischerInner_polynomialCoordinateMultiplication_right]

/-- **The spaces `𝒫_k` are mutually orthogonal** for the Fischer pairing. -/
theorem metricFischerPairing_eq_zero_of_ne (hG : G.PosDef) {k l : ℕ} (hkl : k ≠ l)
    {R S : CliffordPolynomial m} (hR : R ∈ homogeneousCliffordSubmodule m k)
    (hS : S ∈ homogeneousCliffordSubmodule m l) : metricFischerPairing G R S = 0 := by
  obtain ⟨R', rfl⟩ := exists_metricSubst_eq hG R
  obtain ⟨S', rfl⟩ := exists_metricSubst_eq hG S
  rw [metricFischerPairing_metricSubst hG]
  have h := cliffordFischerInner_polynomialEuler R' S'
  rw [polynomialEuler_eq_nsmul_of_mem_homogeneous ((metricSubst_mem_homogeneous_iff hG).1 hR),
    polynomialEuler_eq_nsmul_of_mem_homogeneous ((metricSubst_mem_homogeneous_iff hG).1 hS),
    ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, cliffordFischerInner_real_smul_left,
    cliffordFischerInner_real_smul_right, ← sub_eq_zero, ← sub_smul] at h
  exact (smul_eq_zero.1 h).resolve_left (sub_ne_zero.2 (by exact_mod_cast hkl))

/-! ## The Euler and angular Dirac operators -/

theorem metricSubst_ofClifford (G : Matrix (Fin m) (Fin m) ℝ) (a : EuclideanCliffordAlgebra m) :
    metricSubst G (CliffordPolynomial.ofClifford a) = CliffordPolynomial.ofClifford a := by
  rw [CliffordPolynomial.ofClifford, metricSubst, cliffordLinearSubst_tmul, map_one]

/-- **Proposition 2.28 (ii)**: `Γ[P_k] = −kP_k` for `P_k ∈ M⁺_ℓ(k)`. -/
theorem metricPolyAngular_of_mem_metricMonogenic (hG : G.PosDef) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ metricMonogenicSubmodule G k) :
    metricPolyAngular G P = -(k : ℝ) • P := by
  have h := metricPolyPosition_metricPolyDirac hG P
  rw [(mem_metricMonogenicSubmodule.1 hP).2, map_zero,
    polynomialEuler_eq_nsmul_of_mem_homogeneous (mem_metricMonogenicSubmodule.1 hP).1,
    ← Nat.cast_smul_eq_nsmul ℝ] at h
  rw [real_neg_smul_cliffordPolynomial]
  exact (sub_eq_zero.1 h.symm).symm

/-- **(2.6)**: **`x∂ + ∂x = −2E − m`**. -/
theorem metricPolyPosition_dirac_add_dirac_position (hG : G.PosDef) (f : CliffordPolynomial m) :
    metricPolyPosition G (metricPolyDirac G f) + metricPolyDirac G (metricPolyPosition G f) =
      -((2 : ℝ) • polynomialEuler f) - (m : ℝ) • f := by
  obtain ⟨f', rfl⟩ := exists_metricSubst_eq hG f
  rw [metricPolyDirac_metricSubst hG, metricPolyPosition_metricSubst,
    metricPolyPosition_metricSubst, metricPolyDirac_metricSubst hG, ← map_add, add_comm,
    polynomialDirac_polynomialPosition_anticomm, polynomialEuler_metricSubst,
    ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, map_sub, map_neg,
    metricSubst_real_smul, metricSubst_real_smul]
  norm_num

/-- **(2.6)**: **`∂x = −E − m + Γ`**. -/
theorem metricPolyDirac_metricPolyPosition (hG : G.PosDef) (f : CliffordPolynomial m) :
    metricPolyDirac G (metricPolyPosition G f) =
      -polynomialEuler f - (m : ℝ) • f + metricPolyAngular G f := by
  have h := metricPolyPosition_dirac_add_dirac_position hG f
  rw [metricPolyPosition_metricPolyDirac hG] at h
  rw [← sub_eq_zero, ← sub_eq_zero.2 h, two_smul]
  abel

/-- **Lemma 2.31**: **`∂[x] = −m`**. -/
theorem metricPolyDirac_metricPolyPosition_one (hG : G.PosDef) :
    metricPolyDirac G (metricPolyPosition G (CliffordPolynomial.ofClifford 1)) =
      -(m : ℝ) • CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m) := by
  have hD : metricPolyDirac G (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m)) =
      0 := by
    rw [← metricSubst_ofClifford G, metricPolyDirac_metricSubst hG, polynomialDirac_ofClifford,
      map_zero]
  have hE : polynomialEuler (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m)) =
      0 := by
    rw [CliffordPolynomial.ofClifford, polynomialEuler_eq_nsmul_of_mem_homogeneous (k := 0)
      (CliffordPolynomial.tmul_mem_homogeneous _ (MvPolynomial.isHomogeneous_one _ _)), zero_smul]
  have hΓ : metricPolyAngular G (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m)) =
      0 := by
    have h := metricPolyPosition_metricPolyDirac hG
      (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m))
    rw [hD, map_zero, hE, neg_zero, zero_sub] at h
    exact neg_eq_zero.1 h.symm
  rw [metricPolyDirac_metricPolyPosition hG, hE, hΓ, real_neg_smul_cliffordPolynomial]
  simp

/-- **Theorem 2.37 (i)**: `E[xˢR_k] = (s + k) xˢR_k`. -/
theorem polynomialEuler_metricPolyPosition_pow (hG : G.PosDef) {k : ℕ}
    {R : CliffordPolynomial m} (hR : R ∈ homogeneousCliffordSubmodule m k) (s : ℕ) :
    polynomialEuler ((metricPolyPosition G ^ s) R) =
      ((s : ℝ) + k) • (metricPolyPosition G ^ s) R := by
  rw [polynomialEuler_eq_nsmul_of_mem_homogeneous (metricPolyPosition_pow_mem_homogeneous hG s hR),
    ← Nat.cast_smul_eq_nsmul ℝ]
  push_cast
  rw [add_comm]

/-- **Theorem 2.37 (ii)**: `Γ[x^{2s}P_k] = −k x^{2s}P_k`. -/
theorem metricPolyAngular_positionPower_even (hG : G.PosDef) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ metricMonogenicSubmodule G k) (s : ℕ) :
    metricPolyAngular G ((metricPolyPosition G ^ (2 * s)) P) =
      -(k : ℝ) • (metricPolyPosition G ^ (2 * s)) P := by
  obtain ⟨P', rfl⟩ := exists_metricSubst_eq hG P
  have hP' := (mem_homogeneousMonogenicSubmodule _).1
    ((metricSubst_mem_metricMonogenic_iff hG).1 hP)
  rw [metricPolyPosition_pow_metricSubst, metricPolyAngular_metricSubst hG,
    polynomialAngular_polynomialPositionPower_even hP'.1 hP'.2, metricSubst_real_smul]

/-- **Theorem 2.37 (iii)**: `Γ[x^{2s+1}P_k] = (k + m − 1) x^{2s+1}P_k`. -/
theorem metricPolyAngular_positionPower_odd (hG : G.PosDef) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ metricMonogenicSubmodule G k) (s : ℕ) :
    metricPolyAngular G ((metricPolyPosition G ^ (2 * s + 1)) P) =
      ((k : ℝ) + m - 1) • (metricPolyPosition G ^ (2 * s + 1)) P := by
  obtain ⟨P', rfl⟩ := exists_metricSubst_eq hG P
  have hP' := (mem_homogeneousMonogenicSubmodule _).1
    ((metricSubst_mem_metricMonogenic_iff hG).1 hP)
  rw [metricPolyPosition_pow_metricSubst, metricPolyAngular_metricSubst hG,
    polynomialAngular_polynomialPositionPower_odd hP'.1 hP'.2, metricSubst_real_smul]

/-- **Corollary 2.34**: `Γ[xP_k] = (k + m − 1) xP_k`. -/
theorem metricPolyAngular_metricPolyPosition (hG : G.PosDef) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ metricMonogenicSubmodule G k) :
    metricPolyAngular G (metricPolyPosition G P) = ((k : ℝ) + m - 1) • metricPolyPosition G P := by
  simpa using metricPolyAngular_positionPower_odd hG hP 0

/-- **The constant `B_{s,k}`** of Theorem 2.38: `−s` for `s` even, `−(s − 1 + 2k + m)` for `s`
odd. -/
def metricDiracPowerConstant (m k s : ℕ) : ℝ :=
  if Even s then -(s : ℝ) else -((s : ℝ) - 1 + 2 * k + m)

theorem metricDiracPowerConstant_eq (k s : ℕ) :
    metricDiracPowerConstant m k s = -positionPowerDiracConstant m k s := by
  unfold metricDiracPowerConstant positionPowerDiracConstant
  split_ifs <;> ring

/-- **Theorem 2.38**: **`∂[xˢP_k] = B_{s,k} x^{s−1}P_k`**, `s ≥ 1`. -/
theorem metricPolyDirac_positionPower_succ (hG : G.PosDef) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ metricMonogenicSubmodule G k) (s : ℕ) :
    metricPolyDirac G ((metricPolyPosition G ^ (s + 1)) P) =
      metricDiracPowerConstant m k (s + 1) • (metricPolyPosition G ^ s) P := by
  obtain ⟨P', rfl⟩ := exists_metricSubst_eq hG P
  have hP' := (mem_homogeneousMonogenicSubmodule _).1
    ((metricSubst_mem_metricMonogenic_iff hG).1 hP)
  rw [metricPolyPosition_pow_metricSubst, metricPolyDirac_metricSubst hG,
    polynomialDirac_polynomialPositionPower_succ hP'.1 hP'.2, metricPolyPosition_pow_metricSubst,
    metricDiracPowerConstant_eq, real_neg_smul_cliffordPolynomial, map_neg, metricSubst_real_smul]

/-- **Theorem 2.38**, the display of `∂[x^{2s}P_k] = −2s x^{2s−1}P_k`. -/
theorem metricPolyDirac_positionPower_even (hG : G.PosDef) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ metricMonogenicSubmodule G k) (s : ℕ) :
    metricPolyDirac G ((metricPolyPosition G ^ (2 * s + 2)) P) =
      -(2 * ((s : ℝ) + 1)) • (metricPolyPosition G ^ (2 * s + 1)) P := by
  have he : Even (2 * s + 1 + 1) := ⟨s + 1, by ring⟩
  rw [metricPolyDirac_positionPower_succ hG hP, metricDiracPowerConstant]
  simp only [he, ↓reduceIte]
  push_cast
  ring_nf

/-- **Theorem 2.38**, the display of `∂[x^{2s+1}P_k] = −(2s + 2k + m) x^{2s}P_k`. -/
theorem metricPolyDirac_positionPower_odd (hG : G.PosDef) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ metricMonogenicSubmodule G k) (s : ℕ) :
    metricPolyDirac G ((metricPolyPosition G ^ (2 * s + 1)) P) =
      -(2 * (s : ℝ) + 2 * k + m) • (metricPolyPosition G ^ (2 * s)) P := by
  have he : ¬ Even (2 * s + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one s)
  rw [metricPolyDirac_positionPower_succ hG hP, metricDiracPowerConstant]
  simp only [he, ↓reduceIte]
  push_cast
  ring_nf

/-! ## Homogeneous operators -/

/-- `𝒫_d` for an integer degree `d`: `0` for `d < 0`. -/
def homogeneousCliffordSubmoduleInt (m : ℕ) (d : ℤ) : Submodule ℝ (CliffordPolynomial m) :=
  if 0 ≤ d then (homogeneousCliffordSubmodule m d.toNat).restrictScalars ℝ else ⊥

/-- **A Clifford polynomial operator homogeneous of degree `ℓ`** (Remark 2.29):
`A[𝒫_k] ⊂ 𝒫_{k+ℓ}` for every `k`. -/
def IsHomogeneousOperator (A : Module.End ℝ (CliffordPolynomial m)) (ℓ : ℤ) : Prop :=
  ∀ k : ℕ, ∀ f ∈ homogeneousCliffordSubmodule m k, A f ∈ homogeneousCliffordSubmoduleInt m (k + ℓ)

/-- The Euler operator `E = xʲ∂ⱼ` as an element of `End(𝒫)`. -/
abbrev polynomialEulerEnd (m : ℕ) : Module.End ℝ (CliffordPolynomial m) :=
  (polynomialEulerLinearMap (n := m)).restrictScalars ℝ

theorem polynomialEulerEnd_apply (f : CliffordPolynomial m) :
    polynomialEulerEnd m f = polynomialEuler f := rfl

theorem polynomialEuler_eq_smul_of_mem_homogeneous {k : ℕ} {f : CliffordPolynomial m}
    (hf : f ∈ homogeneousCliffordSubmodule m k) : polynomialEuler f = (k : ℝ) • f := by
  rw [polynomialEuler_eq_nsmul_of_mem_homogeneous hf, Nat.cast_smul_eq_nsmul]

/-- **The converse in Proposition 2.30**: if `[E, B] = λB`, then `B[R_k]` is `0` or homogeneous of
degree `k + λ`. -/
theorem homogeneous_of_euler_commutator (B : Module.End ℝ (CliffordPolynomial m)) (c : ℝ)
    (h : polynomialEulerEnd m * B - B * polynomialEulerEnd m = c • B) {k : ℕ}
    {f : CliffordPolynomial m} (hf : f ∈ homogeneousCliffordSubmodule m k) :
    B f = 0 ∨ ∃ l : ℕ, (l : ℝ) = k + c ∧ B f ∈ homogeneousCliffordSubmodule m l := by
  have hE : polynomialEuler (B f) = ((k : ℝ) + c) • B f := by
    have := congrArg (fun T : Module.End ℝ (CliffordPolynomial m) => T f) h
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
      polynomialEulerEnd_apply, polynomialEuler_eq_smul_of_mem_homogeneous hf,
      LinearMap.map_smul_of_tower] at this
    rw [add_smul, ← this]
    abel
  by_cases hB : B f = 0
  · exact Or.inl hB
  · exact Or.inr (exists_mem_homogeneous_of_polynomialEuler_eq_smul hB hE)

/-- **Proposition 2.30**: **a Clifford polynomial operator is homogeneous of degree `ℓ` if and only
if `[E, A] = ℓA`**. -/
theorem isHomogeneousOperator_iff (A : Module.End ℝ (CliffordPolynomial m)) (ℓ : ℤ) :
    IsHomogeneousOperator A ℓ ↔
      polynomialEulerEnd m * A - A * polynomialEulerEnd m = (ℓ : ℝ) • A := by
  constructor
  · intro hA
    have key : ∀ k : ℕ, ∀ f ∈ homogeneousCliffordSubmodule m k,
        polynomialEuler (A f) - A (polynomialEuler f) = (ℓ : ℝ) • A f := by
      intro k f hf
      rw [polynomialEuler_eq_smul_of_mem_homogeneous hf, LinearMap.map_smul_of_tower]
      have h := hA k f hf
      unfold homogeneousCliffordSubmoduleInt at h
      split_ifs at h with h0
      · rw [polynomialEuler_eq_smul_of_mem_homogeneous h, ← real_sub_smul_cliffordPolynomial]
        congr 1
        rw [show (((k : ℤ) + ℓ).toNat : ℝ) = (((k : ℤ) + ℓ : ℤ) : ℝ) by
          exact_mod_cast Int.toNat_of_nonneg h0]
        push_cast
        ring
      · rw [(Submodule.mem_bot ℝ).1 h, ← polynomialEulerEnd_apply, map_zero]
        simp
    refine LinearMap.ext fun f => ?_
    obtain ⟨N, hN⟩ := exists_sum_cliffordHomogeneousComponent f
    rw [← hN N le_rfl]
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, map_sum,
      polynomialEulerEnd_apply]
    exact Finset.sum_congr rfl fun k _ => key k _ (cliffordHomogeneousComponent_mem k f)
  · intro h k f hf
    rcases homogeneous_of_euler_commutator A ℓ h hf with h0 | ⟨l, hl, hmem⟩
    · rw [h0]
      exact zero_mem _
    · have hl' : ((k : ℤ) + ℓ) = l := by exact_mod_cast hl.symm
      unfold homogeneousCliffordSubmoduleInt
      rw [hl']
      simp only [show (0 : ℤ) ≤ l from Int.natCast_nonneg l, ↓reduceIte, Int.toNat_natCast]
      exact hmem

/-! ## Solid `g`-spherical harmonics -/

/-- **`M⁺_ℓ(k) ⊂ H(k)`**. -/
theorem metricMonogenic_le_metricHarmonic (hG : G.PosDef) (k : ℕ) :
    metricMonogenicSubmodule G k ≤ metricHarmonicSubmodule G k := by
  intro P hP
  refine ⟨(mem_metricMonogenicSubmodule.1 hP).1, ?_⟩
  change metricPolyLaplacian G P = 0
  rw [← neg_neg (metricPolyLaplacian G P), ← metricPolyDirac_metricPolyDirac hG,
    (mem_metricMonogenicSubmodule.1 hP).2, map_zero, neg_zero]

/-- **`M⁺_r(k) ⊂ H(k)`**. -/
theorem metricRightMonogenic_le_metricHarmonic (hG : G.PosDef) (k : ℕ) :
    metricRightMonogenicSubmodule G k ≤ metricHarmonicSubmodule G k := by
  intro P hP
  obtain ⟨P', rfl⟩ := exists_metricSubst_eq hG P
  obtain ⟨hhom, hD⟩ := mem_metricRightMonogenicSubmodule.1 hP
  rw [metricPolyRightDirac_metricSubst hG, metricSubst_eq_zero_iff hG] at hD
  refine ⟨hhom, ?_⟩
  change metricPolyLaplacian G (metricSubst G P') = 0
  rw [metricPolyLaplacian_metricSubst hG, ← neg_neg (polynomialLaplacian P'),
    ← polynomialRightDirac_sq, hD]
  simp [polynomialRightDirac_eq_sum]

/-- **`Δ_g[xP_k] = (−∂²)[xP_k] = ∂[(2k + m)P_k] = 0`**. -/
theorem metricPolyLaplacian_metricPolyPosition (hG : G.PosDef) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ metricMonogenicSubmodule G k) :
    metricPolyLaplacian G (metricPolyPosition G P) =
        metricPolyDirac G ((2 * (k : ℝ) + m) • P) ∧
      metricPolyLaplacian G (metricPolyPosition G P) = 0 := by
  have h1 : metricPolyDirac G (metricPolyPosition G P) = -(2 * (k : ℝ) + m) • P := by
    have := metricPolyDirac_positionPower_succ hG hP 0
    rw [pow_one, pow_zero, one_apply_eq_self, metricDiracPowerConstant] at this
    rw [this]
    simp
  have h2 : metricPolyLaplacian G (metricPolyPosition G P) =
      metricPolyDirac G ((2 * (k : ℝ) + m) • P) := by
    rw [← neg_neg (metricPolyLaplacian G _), ← metricPolyDirac_metricPolyDirac hG, h1,
      real_neg_smul_cliffordPolynomial, map_neg, neg_neg]
  refine ⟨h2, ?_⟩
  rw [h2, LinearMap.map_smul_of_tower, (mem_metricMonogenicSubmodule.1 hP).2, smul_zero]

/-- **`xP_{k} ∈ H(k + 1)`** for `P_k ∈ M⁺_ℓ(k)`. -/
theorem metricPolyPosition_mem_metricHarmonic (hG : G.PosDef) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ metricMonogenicSubmodule G k) :
    metricPolyPosition G P ∈ metricHarmonicSubmodule G (k + 1) :=
  ⟨metricPolyPosition_mem_homogeneous hG (mem_metricMonogenicSubmodule.1 hP).1,
    (metricPolyLaplacian_metricPolyPosition hG hP).2⟩

/-- `∂S_{k+1} ∈ M⁺_ℓ(k)` for `S_{k+1} ∈ H(k + 1)`. -/
theorem metricPolyDirac_mem_metricMonogenic (hG : G.PosDef) {k : ℕ} {S : CliffordPolynomial m}
    (hS : S ∈ metricHarmonicSubmodule G (k + 1)) :
    metricPolyDirac G S ∈ metricMonogenicSubmodule G k := by
  obtain ⟨hhom, hΔ⟩ := mem_metricHarmonicSubmodule.1 hS
  refine ⟨?_, ?_⟩
  · obtain ⟨S', rfl⟩ := exists_metricSubst_eq hG S
    change metricPolyDirac G (metricSubst G S') ∈ homogeneousCliffordSubmodule m k
    rw [metricPolyDirac_metricSubst hG, metricSubst_mem_homogeneous_iff hG]
    simpa using polynomialDirac_mem_homogeneous ((metricSubst_mem_homogeneous_iff hG).1 hhom)
  · change metricPolyDirac G (metricPolyDirac G S) = 0
    rw [metricPolyDirac_metricPolyDirac hG, hΔ, neg_zero]

/-- **The projection in Proposition 2.45**: for `S_k ∈ H(k)`, `k ≥ 1`, `P_{k−1} = ∂S_k`,
`R_k = S_k + xP_{k−1}/(m + 2k − 2)` is left monogenic. -/
theorem metricHarmonic_add_mem_metricMonogenic (hm : 0 < m) (hG : G.PosDef) {k : ℕ}
    {S : CliffordPolynomial m} (hS : S ∈ metricHarmonicSubmodule G (k + 1)) :
    S + ((m : ℝ) + 2 * ((k : ℝ) + 1) - 2)⁻¹ • metricPolyPosition G (metricPolyDirac G S) ∈
      metricMonogenicSubmodule G (k + 1) := by
  have hP := metricPolyDirac_mem_metricMonogenic hG hS
  have hc : (m : ℝ) + 2 * ((k : ℝ) + 1) - 2 = 2 * k + m := by ring
  have hpos : (2 * (k : ℝ) + m) ≠ 0 := by positivity
  refine ⟨Submodule.add_mem _ (mem_metricHarmonicSubmodule.1 hS).1
    (Submodule.smul_of_tower_mem _ _
      (metricPolyPosition_mem_homogeneous hG (mem_metricMonogenicSubmodule.1 hP).1)), ?_⟩
  change metricPolyDirac G _ = 0
  have h1 : metricPolyDirac G (metricPolyPosition G (metricPolyDirac G S)) =
      -(2 * (k : ℝ) + m) • metricPolyDirac G S := by
    have := metricPolyDirac_positionPower_succ hG hP 0
    rw [pow_one, pow_zero, one_apply_eq_self, metricDiracPowerConstant] at this
    rw [this]
    simp
  rw [map_add, LinearMap.map_smul_of_tower, h1, smul_smul, hc, mul_neg, inv_mul_cancel₀ hpos,
    real_neg_smul_cliffordPolynomial, one_smul, add_neg_cancel]

/-- **Proposition 2.45**: **`H(k + 1) = M⁺_ℓ(k + 1) ⊕ xM⁺_ℓ(k)`**, the sum. -/
theorem metricHarmonic_sup (hm : 0 < m) (hG : G.PosDef) (k : ℕ) :
    metricHarmonicSubmodule G (k + 1) =
      metricMonogenicSubmodule G (k + 1) ⊔
        (metricMonogenicSubmodule G k).map (metricPolyPosition G) := by
  refine le_antisymm (fun S hS => ?_) (sup_le (metricMonogenic_le_metricHarmonic hG _) ?_)
  · have hR := metricHarmonic_add_mem_metricMonogenic hm hG hS
    have hP := metricPolyDirac_mem_metricMonogenic hG hS
    set c := ((m : ℝ) + 2 * ((k : ℝ) + 1) - 2)⁻¹
    have hdec : S = (S + c • metricPolyPosition G (metricPolyDirac G S)) +
        metricPolyPosition G ((-c) • metricPolyDirac G S) := by
      rw [LinearMap.map_smul_of_tower, real_neg_smul_cliffordPolynomial, add_neg_cancel_right]
    rw [hdec]
    exact Submodule.add_mem_sup hR ⟨_, Submodule.smul_of_tower_mem _ _ hP, rfl⟩
  · rintro _ ⟨P, hP, rfl⟩
    exact metricPolyPosition_mem_metricHarmonic hG hP

/-- **Proposition 2.45**: the sum `M⁺_ℓ(k + 1) + xM⁺_ℓ(k)` is direct. -/
theorem metricHarmonic_disjoint (hG : G.PosDef) (k : ℕ) :
    Disjoint (metricMonogenicSubmodule G (k + 1))
      ((metricMonogenicSubmodule G k).map (metricPolyPosition G)) :=
  metricFischer_disjoint hG (k + 1) _

/-! ## The `g`-harmonic Fischer decomposition -/

theorem metricPolyRadiusSq_pow_mem_homogeneous (hG : G.PosDef) {k : ℕ} {f : CliffordPolynomial m}
    (s : ℕ) (hf : f ∈ homogeneousCliffordSubmodule m k) :
    (metricPolyRadiusSq G ^ s) f ∈ homogeneousCliffordSubmodule m (k + 2 * s) := by
  obtain ⟨f', rfl⟩ := exists_metricSubst_eq hG f
  rw [metricPolyRadiusSq_pow_metricSubst hG, metricSubst_mem_homogeneous_iff hG]
  exact polynomialRadiusPower_mem_homogeneous s ((metricSubst_mem_homogeneous_iff hG).1 hf)

/-- `‖x‖²` is injective, `m ≥ 1`. -/
theorem metricPolyRadiusSq_injective (hm : 0 < m) (hG : G.PosDef) :
    Function.Injective (metricPolyRadiusSq G) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  have h : metricPolyPosition G (metricPolyPosition G f) = 0 := by
    rw [metricPolyPosition_metricPolyPosition hG, hf, neg_zero]
  exact (injective_iff_map_eq_zero _).1 (metricPolyPosition_injective hm hG) _
    ((injective_iff_map_eq_zero _).1 (metricPolyPosition_injective hm hG) _ h)

/-- **`(‖x‖²R, S) = (R, Δ_g S)`**, the Fischer duality of `x²` and `−Δ_g`. -/
theorem metricFischerPairing_metricPolyRadiusSq (hG : G.PosDef) (R S : CliffordPolynomial m) :
    metricFischerPairing G (metricPolyRadiusSq G R) S =
      metricFischerPairing G R (metricPolyLaplacian G S) := by
  rw [← neg_neg (metricPolyRadiusSq G R), ← metricPolyPosition_metricPolyPosition hG,
    metricFischerPairing, map_neg, cliffordFischerInner_neg_left, ← metricFischerPairing,
    metricFischerPairing_metricPolyPosition_sq hG, neg_neg]

/-- The orthogonality behind Theorem 2.46: `(‖x‖²R, S_k) = 0` for `S_k ∈ H(k)`. -/
theorem metricFischerPairing_metricPolyRadiusSq_harmonic (hG : G.PosDef) {k : ℕ}
    {S : CliffordPolynomial m} (hS : S ∈ metricHarmonicSubmodule G k) (R : CliffordPolynomial m) :
    metricFischerPairing G (metricPolyRadiusSq G R) S = 0 := by
  rw [metricFischerPairing_metricPolyRadiusSq hG, (mem_metricHarmonicSubmodule.1 hS).2,
    metricFischerPairing, cliffordFischerInner_zero_right]

/-- **Theorem 2.46, existence**: `R_k = ∑_{2s ≤ k} ‖x‖^{2s} S_{k−2s}`, `S_{k−2s} ∈ H(k − 2s)`. -/
theorem metricHarmonicDecomposition_exists (hm : 0 < m) (hG : G.PosDef) {k : ℕ}
    {R : CliffordPolynomial m} (hR : R ∈ homogeneousCliffordSubmodule m k) :
    ∃ S : ℕ → CliffordPolynomial m,
      (∀ s ∈ Finset.range (k / 2 + 1), S s ∈ metricHarmonicSubmodule G (k - 2 * s)) ∧
        R = ∑ s ∈ Finset.range (k / 2 + 1), (metricPolyRadiusSq G ^ s) (S s) := by
  obtain ⟨R', rfl⟩ := exists_metricSubst_eq hG R
  have hR' := (metricSubst_mem_homogeneous_iff hG).1 hR
  refine ⟨fun s => metricSubst G (homogeneousHarmonicFischerComponent m k s R'),
    fun s hs => (metricSubst_mem_metricHarmonic_iff hG).2
      (homogeneousHarmonicFischer_reconstruction_components hm hR' s hs), ?_⟩
  conv_lhs => rw [homogeneousHarmonicFischer_reconstruction (d := k) R']
  rw [map_sum]
  exact Finset.sum_congr rfl fun s _ => (metricPolyRadiusSq_pow_metricSubst hG s _).symm

/-- **Theorem 2.46, uniqueness**. -/
theorem metricHarmonicDecomposition_unique (hm : 0 < m) (hG : G.PosDef) {k : ℕ}
    {S S' : ℕ → CliffordPolynomial m}
    (hS : ∀ s ∈ Finset.range (k / 2 + 1), S s ∈ metricHarmonicSubmodule G (k - 2 * s))
    (hS' : ∀ s ∈ Finset.range (k / 2 + 1), S' s ∈ metricHarmonicSubmodule G (k - 2 * s))
    (h : ∑ s ∈ Finset.range (k / 2 + 1), (metricPolyRadiusSq G ^ s) (S s) =
      ∑ s ∈ Finset.range (k / 2 + 1), (metricPolyRadiusSq G ^ s) (S' s)) :
    ∀ s ∈ Finset.range (k / 2 + 1), S s = S' s := by
  set Ψ := cliffordLinearSubst (fun j k => (metricFactor G)⁻¹ j k)
  have hΦ : ∀ f, metricSubst G (Ψ f) = f := metricSubst_cliffordLinearSubst_inv hG
  have hH : ∀ {T : ℕ → CliffordPolynomial m},
      (∀ s ∈ Finset.range (k / 2 + 1), T s ∈ metricHarmonicSubmodule G (k - 2 * s)) →
        ∀ s ∈ Finset.range (k / 2 + 1), Ψ (T s) ∈ homogeneousHarmonicSubmodule m (k - 2 * s) :=
    fun hT s hs => (metricSubst_mem_metricHarmonic_iff hG).1 (by rw [hΦ]; exact hT s hs)
  have hsum : ∀ T : ℕ → CliffordPolynomial m,
      ∑ s ∈ Finset.range (k / 2 + 1), (metricPolyRadiusSq G ^ s) (T s) =
        metricSubst G (∑ s ∈ Finset.range (k / 2 + 1), polynomialRadiusPower s (Ψ (T s))) := by
    intro T
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ => by
      rw [← metricPolyRadiusSq_pow_metricSubst hG, hΦ]
  rw [hsum, hsum] at h
  have hu := homogeneousHarmonicFischer_expansion_unique hm (hH hS) (hH hS')
    (metricSubst_injective hG h)
  intro s hs
  rw [← hΦ (S s), ← hΦ (S' s), hu s hs]

/-- **Theorem 2.46, the first step**: every `R_{k+2} ∈ 𝒫_{k+2}` is uniquely
`S_{k+2} + ‖x‖²R_k`, `S_{k+2} ∈ H(k + 2)`, `R_k ∈ 𝒫_k`. -/
theorem metricHarmonicFischer_exists_unique (hm : 0 < m) (hG : G.PosDef) {k : ℕ}
    {R : CliffordPolynomial m} (hR : R ∈ homogeneousCliffordSubmodule m (k + 2)) :
    ∃! p : CliffordPolynomial m × CliffordPolynomial m,
      p.1 ∈ metricHarmonicSubmodule G (k + 2) ∧ p.2 ∈ homogeneousCliffordSubmodule m k ∧
        R = p.1 + metricPolyRadiusSq G p.2 := by
  obtain ⟨S, hS, hR'⟩ := metricHarmonicDecomposition_exists hm hG hR
  have hk : (k + 2) / 2 + 1 = (k / 2 + 1) + 1 := by omega
  have hmem : ∀ s ∈ Finset.range (k / 2 + 1), (metricPolyRadiusSq G ^ s) (S (s + 1)) ∈
      homogeneousCliffordSubmodule m k := fun s hs => by
    have h := metricPolyRadiusSq_pow_mem_homogeneous hG s
      (mem_metricHarmonicSubmodule.1 (hS (s + 1) (by simp at hs ⊢; omega))).1
    rwa [show k + 2 - 2 * (s + 1) + 2 * s = k by simp at hs; omega] at h
  have hdec : R = S 0 + metricPolyRadiusSq G
      (∑ s ∈ Finset.range (k / 2 + 1), (metricPolyRadiusSq G ^ s) (S (s + 1))) := by
    rw [hR', hk, Finset.sum_range_succ', map_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [pow_succ', mul_apply_eq_comp]
  refine ⟨(S 0, _), ⟨by simpa using hS 0 (by simp), Submodule.sum_mem _ hmem, hdec⟩, ?_⟩
  rintro ⟨S', Q'⟩ ⟨hS', hQ', hR''⟩
  simp only at hS' hQ' hR''
  set Q := ∑ s ∈ Finset.range (k / 2 + 1), (metricPolyRadiusSq G ^ s) (S (s + 1))
  have hS0 : S 0 ∈ metricHarmonicSubmodule G (k + 2) := by simpa using hS 0 (by simp)
  have hdiff : S' - S 0 = metricPolyRadiusSq G (Q - Q') := by
    rw [map_sub, sub_eq_sub_iff_add_eq_add, ← hR'', hdec, add_comm]
  have hD := Submodule.sub_mem _ hS' hS0
  have h0 : S' - S 0 = 0 := by
    rw [← metricFischerInner_self_eq_zero_iff hG, metricFischerInner]
    conv_lhs => arg 2; arg 2; rw [hdiff]
    rw [metricFischerPairing_metricPolyRadiusSq_harmonic hG hD, map_zero]
  have hQ : Q' = Q := by
    have h1 : metricPolyRadiusSq G (Q - Q') = 0 := by rw [← hdiff, h0]
    exact (sub_eq_zero.1 ((injective_iff_map_eq_zero _).1
      (metricPolyRadiusSq_injective hm hG) _ h1)).symm
  rw [sub_eq_zero.1 h0, hQ]
  rfl

/-- **Theorem 2.24 for `k = 0`**: `𝒫₀ = M⁺_ℓ(0)`, the constants are monogenic. -/
theorem mem_metricMonogenicSubmodule_zero (hG : G.PosDef) {R : CliffordPolynomial m}
    (hR : R ∈ homogeneousCliffordSubmodule m 0) : R ∈ metricMonogenicSubmodule G 0 := by
  obtain ⟨R', rfl⟩ := exists_metricSubst_eq hG R
  exact (metricSubst_mem_metricMonogenic_iff hG).2
    (mem_homogeneousMonogenicSubmodule_zero ((metricSubst_mem_homogeneous_iff hG).1 hR))

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.CommutationRelations
public import CliffordAnalysis.Polynomial.PolyaxialFischer
public import ClassicalAnalysis.Operator.LadderOperators

/-!
# The homogeneous and monogenic decompositions of Clifford polynomial operators

[BDeSS06b, §1, (1)–(2)], recalling [SVA92].  On the real Clifford polynomials `𝒫`:

* `exists_homogeneous_decomposition` — **every real endomorphism `A` of `𝒫` is a locally finite
  sum `A = ∑_ℓ A_ℓ` of homogeneous operators**, `[E, A_ℓ] = ℓA_ℓ` and `A_ℓ 𝒫_k ⊂ 𝒫_{k+ℓ}`;
* `cliffordFischerPiece` — `M_{s,k} = xˢ M⁺_ℓ(k)`; `isJointEigenDecomposition_fischer` — the `M_{s,k}` are
  the joint eigenspaces of `E` (eigenvalue `s + k`) and `Γ` (`−k` for even `s`, `m − 1 + k` for odd
  `s`) and `𝒫 = ⨁ M_{s,k}`, `m ≥ 1`; `cliffordFischerInner_cliffordFischerPiece_eq_zero` — they
  are pairwise orthogonal for the Clifford-valued Fischer form;
* `exists_monogenic_decomposition` — **`A = ∑_{λ,κ} A_{λ,κ}`** with `[E, A_{λ,κ}] = λA_{λ,κ}`,
  `[Γ, A_{λ,κ}] = κA_{λ,κ}`, each mapping every `M_{s,k}` into one `M_{s',k'}`.

The decompositions come from `ClassicalAnalysis/Operator/LadderOperators.lean`.  See the reference key in
`references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

variable (n) in
/-- The Euler operator as a real endomorphism of `𝒫`. -/
abbrev polynomialEulerRealEnd : Module.End ℝ (CliffordPolynomial n) :=
  (polynomialEulerLinearMap (n := n)).restrictScalars ℝ

variable (n) in
/-- `𝒫_k`, the homogeneous Clifford polynomials of degree `k`, as a real subspace. -/
abbrev homogeneousCliffordRealSubmodule (k : ℕ) : Submodule ℝ (CliffordPolynomial n) :=
  (homogeneousCliffordSubmodule n k).restrictScalars ℝ

theorem iSup_homogeneousCliffordRealSubmodule : ⨆ k, homogeneousCliffordRealSubmodule n k = ⊤ := by
  rw [eq_top_iff]
  intro P _
  obtain ⟨N, hN⟩ := exists_cliffordHomogeneousComponent_eq_zero P
  rw [← sum_range_cliffordHomogeneousComponent hN]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.mem_iSup_of_mem k (cliffordHomogeneousComponent_mem k P)

theorem polynomialEulerRealEnd_homogeneousCliffordRealSubmodule (k : ℕ) (v : CliffordPolynomial n)
    (hv : v ∈ homogeneousCliffordRealSubmodule n k) : polynomialEulerRealEnd n v = (((k : ℕ) : ℤ) : ℝ) • v := by
  change polynomialEuler v = _
  rw [polynomialEuler_eq_nsmul_of_mem_homogeneous hv]
  push_cast
  exact (Nat.cast_smul_eq_nsmul ℝ k v).symm

/-- **(1): every real endomorphism of `𝒫` is a locally finite sum `A = ∑_ℓ A_ℓ` of homogeneous
operators of degree `ℓ`**: `[E, A_ℓ] = ℓA_ℓ` and `A_ℓ 𝒫_k ⊂ 𝒫_{k+ℓ}` (`0` for `k + ℓ < 0`). -/
theorem exists_homogeneous_decomposition (A : Module.End ℝ (CliffordPolynomial n)) :
    ∃ Aℓ : ℤ → Module.End ℝ (CliffordPolynomial n),
      (∀ ℓ, polynomialEulerRealEnd n * Aℓ ℓ - Aℓ ℓ * polynomialEulerRealEnd n = ((ℓ : ℤ) : ℝ) • Aℓ ℓ) ∧
      (∀ ℓ k, ∀ v ∈ homogeneousCliffordRealSubmodule n k,
        Aℓ ℓ v ∈ ⨆ (j : ℕ) (_ : (j : ℤ) = k + ℓ), homogeneousCliffordRealSubmodule n j) ∧
      ∀ v, (Function.support fun ℓ => Aℓ ℓ v).Finite ∧ A v = ∑ᶠ ℓ, Aℓ ℓ v :=
  exists_ladder_decomposition_single iSup_homogeneousCliffordRealSubmodule polynomialEulerRealEnd_homogeneousCliffordRealSubmodule
    (fun _ _ h => by exact_mod_cast h) A

variable (n) in
/-- **`M_{s,k} = xˢ M⁺_ℓ(k)`**. -/
def cliffordFischerPiece (i : ℕ × ℕ) : Submodule ℝ (CliffordPolynomial n) :=
  (homogeneousMonogenicSubmodule n i.2).map (polynomialPositionPowerLinearMap i.1)

variable (n) in
/-- The joint eigenvalue of `(E, Γ)` on `M_{s,k}`: `(s + k, −k)` for even `s`,
`(s + k, m − 1 + k)` for odd `s`. -/
def cliffordFischerEigen (i : ℕ × ℕ) : ℤ × ℤ :=
  ((i.1 : ℤ) + i.2, if i.1 % 2 = 0 then -(i.2 : ℤ) else (n : ℤ) - 1 + i.2)

theorem cliffordFischerEigen_injective (hn : 0 < n) : Function.Injective (cliffordFischerEigen n) := by
  rintro ⟨s, k⟩ ⟨s', k'⟩ h
  simp only [cliffordFischerEigen, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  simp only [Prod.mk.injEq]
  split_ifs at h2 <;> omega

theorem mem_cliffordFischerPiece {i : ℕ × ℕ} {v : CliffordPolynomial n} :
    v ∈ cliffordFischerPiece n i ↔ ∃ M ∈ homogeneousMonogenicSubmodule n i.2,
      polynomialPositionPower i.1 M = v := by
  simp [cliffordFischerPiece, polynomialPositionPowerLinearMap_apply]

theorem iSup_cliffordFischerPiece (hn : 0 < n) : ⨆ i, cliffordFischerPiece n i = ⊤ := by
  rw [eq_top_iff, ← span_polynomialPositionPower_homogeneousMonogenic hn, Submodule.span_le]
  rintro _ ⟨k, s, M, hM, rfl⟩
  exact Submodule.mem_iSup_of_mem (s, k) (mem_cliffordFischerPiece.2 ⟨M, hM, rfl⟩)

/-- **The `M_{s,k}` are the joint eigenspaces of `E` and `Γ`, with distinct eigenvalues, and
`𝒫 = ⨁ M_{s,k}`**, `m ≥ 1`. -/
theorem isJointEigenDecomposition_fischer (hn : 0 < n) :
    IsJointEigenDecomposition (polynomialEulerRealEnd n) polynomialAngularLinearMap (cliffordFischerPiece n)
      (cliffordFischerEigen n) where
  comm := LinearMap.ext fun f => by
    change polynomialEuler (polynomialAngularLinearMap f) =
      polynomialAngularLinearMap (polynomialEuler f)
    rw [polynomialAngularLinearMap_apply, polynomialAngularLinearMap_apply,
      ← polynomialAngular_polynomialEuler]
  top := iSup_cliffordFischerPiece hn
  eigen₁ i v hv := by
    obtain ⟨M, hM, rfl⟩ := mem_cliffordFischerPiece.1 hv
    have hM' := (mem_homogeneousMonogenicSubmodule _).1 hM
    change polynomialEuler _ = _
    rw [polynomialEuler_eq_nsmul_of_mem_homogeneous (polynomialPositionPower_mem_homogeneous i.1 hM'.1),
      cliffordFischerEigen, ← Nat.cast_smul_eq_nsmul ℝ]
    push_cast; ring_nf
  eigen₂ i v hv := by
    obtain ⟨M, hM, rfl⟩ := mem_cliffordFischerPiece.1 hv
    have hM' := (mem_homogeneousMonogenicSubmodule _).1 hM
    rw [polynomialAngularLinearMap_apply, polynomialAngular_polynomialPositionPower hM'.1 hM'.2,
      cliffordFischerEigen]
    congr 1
    by_cases hs : i.1 % 2 = 0
    · simp only [Nat.even_iff.2 hs, hs, ite_true]; push_cast; ring
    · simp only [show ¬ Even i.1 from fun h => hs (Nat.even_iff.1 h), hs, ite_false]
      push_cast; ring
  inj := cliffordFischerEigen_injective hn

/-- **The pieces `M_{s,k} = xˢ M⁺_ℓ(k)` are pairwise orthogonal** for the Clifford-valued Fischer
form: `xˢM`, `xᵗN` are orthogonal for `s ≠ t` whatever their degrees, and for `s = t` they have
the distinct Euler eigenvalues `s + k ≠ s + k'`. -/
theorem cliffordFischerInner_cliffordFischerPiece_eq_zero {i j : ℕ × ℕ} (hij : i ≠ j)
    {f g : CliffordPolynomial m} (hf : f ∈ cliffordFischerPiece m i) (hg : g ∈ cliffordFischerPiece m j) :
    cliffordFischerInner f g = 0 := by
  obtain ⟨M, hM, rfl⟩ := mem_cliffordFischerPiece.1 hf
  obtain ⟨N, hN, rfl⟩ := mem_cliffordFischerPiece.1 hg
  obtain ⟨hMh, hMm⟩ := (mem_homogeneousMonogenicSubmodule M).1 hM
  obtain ⟨hNh, hNm⟩ := (mem_homogeneousMonogenicSubmodule N).1 hN
  rcases lt_trichotomy i.1 j.1 with h | h | h
  · exact cliffordFischerInner_polynomialPositionPower_eq_zero_of_lt hMm hNh hNm i.1 j.1 h
  · have hk : i.2 ≠ j.2 := fun hk => hij (Prod.ext h hk)
    refine cliffordFischerInner_eq_zero_of_eigen (A := blockEuler Finset.univ)
      (fun f g => cliffordFischerInner_blockEuler _ f g) (a := ((i.1 + i.2 : ℕ) : ℝ))
      (b := ((j.1 + j.2 : ℕ) : ℝ) ) (by exact_mod_cast (by omega : i.1 + i.2 ≠ j.1 + j.2)) ?_ ?_
    · rw [blockEuler_univ, polynomialEuler_eq_nsmul_of_mem_homogeneous
        (polynomialPositionPower_mem_homogeneous i.1 hMh), Nat.cast_smul_eq_nsmul, add_comm]
    · rw [blockEuler_univ, polynomialEuler_eq_nsmul_of_mem_homogeneous
        (polynomialPositionPower_mem_homogeneous j.1 hNh), Nat.cast_smul_eq_nsmul, add_comm]
  · rw [← cliffordFischerInner_conj,
      cliffordFischerInner_polynomialPositionPower_eq_zero_of_lt hNm hMh hMm j.1 i.1 h, map_zero]

/-! ## `∂² + E` and the spaces `H_{s,k}` -/

variable (m) in

/-- **(2): every real endomorphism of `𝒫` is a locally finite sum `A = ∑_{λ,κ} A_{λ,κ}`** with
`[E, A_{λ,κ}] = λA_{λ,κ}`, `[Γ, A_{λ,κ}] = κA_{λ,κ}`, and `A_{λ,κ}` maps `M_{s,k}` into the sum of
the `M_{s',k'}` of joint eigenvalue `(s + k + λ, γ_{s,k} + κ)`, at most one, `m ≥ 1`. -/
theorem exists_monogenic_decomposition (hn : 0 < n) (A : Module.End ℝ (CliffordPolynomial n)) :
    ∃ Ap : ℤ × ℤ → Module.End ℝ (CliffordPolynomial n),
      (∀ p : ℤ × ℤ, IsLadder (polynomialEulerRealEnd n) polynomialAngularLinearMap (Ap p)
        ((p.1 : ℤ) : ℝ) ((p.2 : ℤ) : ℝ)) ∧
      (∀ p i, ∀ v ∈ cliffordFischerPiece n i, Ap p v ∈ ⨆ (j) (_ : (((cliffordFischerEigen n j).1 : ℤ) : ℝ) =
        ((cliffordFischerEigen n i).1 : ℤ) + ((p.1 : ℤ) : ℝ) ∧
          (((cliffordFischerEigen n j).2 : ℤ) : ℝ) = ((cliffordFischerEigen n i).2 : ℤ) + ((p.2 : ℤ) : ℝ)),
            cliffordFischerPiece n j) ∧
      ∀ v, (Function.support fun p => Ap p v).Finite ∧ A v = ∑ᶠ p, Ap p v := by
  obtain ⟨Ap, hAp, hsum⟩ := (isJointEigenDecomposition_fischer hn).exists_ladder_decomposition A
  exact ⟨Ap, hAp, fun p i v hv =>
    (isJointEigenDecomposition_fischer hn).isLadder_mem_iSup (hAp p) hv, hsum⟩

end CliffordAnalysis

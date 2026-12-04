/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SphericalHarmonics.Irreducibility

/-!
# `H_k` is irreducible under `O(n)`, on polynomials, in every dimension

`ClassicalAnalysis/SphericalHarmonics/Irreducibility.lean` proves, for `n ≥ 2`, that a nonzero subspace of the spherical
harmonics `H_k ⊆ L²(S^{n−1})` invariant under every rotation is all of `H_k`. Here the statement
is carried to the real harmonic polynomials of degree `k`, with `O(n)` acting by
`p ↦ p(Ax)` (`eq_bot_or_eq_scalarHarmonicSubmodule_of_orthogonal_invariant`) [BDS10, (4), p. 7],
for every `n`: for `n ≤ 1` the space `H_k` has dimension at most one.

## The argument

Restriction to the sphere is injective on `H_k` (`eq_of_sphereRestrictLp_eq`) and intertwines the
actions (`sphereOrthogonalLp_sphereRestrictLp`), so an invariant `V ≤ H_k` restricts to an invariant
subspace of `L²`, which is `0` or all of the restricted `H_k`. For `n = 0` or `n = 1`, `H_k ≤ P_k`
with `dim P_k = 1` for `k = 0`, and for `k = 1`, `n = 1`; otherwise `H_k = 0`
(`scalarHarmonicSubmodule_zero_eq_bot`, `scalarHarmonicSubmodule_one_eq_bot`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory InnerProductSpace

namespace ClassicalAnalysis

variable {n : ℕ}

/-- Restriction to `L²(σ)` is injective on the real harmonics of degree `k`, `n ≥ 1`. -/
theorem eq_of_sphereRestrictLp_eq (hn : 0 < n) {k : ℕ} {p q : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule n k) (hq : q ∈ scalarHarmonicSubmodule n k)
    (h : sphereRestrictLp n p = sphereRestrictLp n q) : p = q := by
  have hpq : p - q ∈ scalarHarmonicSubmodule n k := Submodule.sub_mem _ hp hq
  have h0 : ∀ ω, scalarSphereRestrict n (p - q) ω = 0 := fun ω => by
    rw [← sphericalHarmonicEval_sphereRestrictLp hpq ω]
    have : (⟨sphereRestrictLp n (p - q), p - q, hpq, rfl⟩ : sphericalHarmonicLp n k) = 0 :=
      Subtype.ext (by simp [map_sub, h])
    rw [this, map_zero]
  have hhom : p - q ∈ MvPolynomial.homogeneousSubmodule (Fin n) ℝ k :=
    (MvPolynomial.mem_homogeneousSubmodule k _).mpr ((mem_scalarHarmonicSubmodule _).mp hpq).1
  have h00 := scalarSphereRestrict_injOn_homogeneous hn hhom (Submodule.zero_mem _)
    (funext fun ω => by rw [h0, map_zero]; rfl)
  exact sub_eq_zero.mp h00

/-- A subspace of a space of dimension at most one is `0` or all of it. -/
theorem eq_bot_or_eq_of_le_of_finrank_le_one {W V : Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    [FiniteDimensional ℝ W] (hV : V ≤ W) (hW : Module.finrank ℝ W ≤ 1) : V = ⊥ ∨ V = W := by
  have : FiniteDimensional ℝ V := Submodule.finiteDimensional_of_le hV
  by_cases h : V = ⊥
  · exact Or.inl h
  · refine Or.inr (Submodule.eq_of_le_of_finrank_le hV ?_)
    have : Module.finrank ℝ V ≠ 0 := fun h0 => h (Submodule.finrank_eq_zero.mp h0)
    omega

/-- For `n ≤ 1`, `dim H_k ≤ 1`. -/
theorem finrank_scalarHarmonicSubmodule_le_one (hn : n ≤ 1) (k : ℕ) :
    Module.finrank ℝ (scalarHarmonicSubmodule n k) ≤ 1 := by
  have hle : scalarHarmonicSubmodule n k ≤ MvPolynomial.homogeneousSubmodule (Fin n) ℝ k :=
    inf_le_left
  have hP := Submodule.finrank_mono hle
  rcases Nat.lt_or_ge k 2 with hk | hk
  · rcases Nat.lt_or_ge k 1 with hk1 | hk1
    · obtain rfl : k = 0 := by omega
      have := finrank_scalarHomogeneous_closedForm n 0
      simp only [Nat.choose_zero_right] at this
      exact hP.trans this.le
    · obtain rfl : k = 1 := by omega
      rcases Nat.lt_or_ge n 1 with hn0 | hn1
      · obtain rfl : n = 0 := by omega
        rw [scalarHarmonicSubmodule_zero_eq_bot le_rfl, finrank_bot]
        omega
      · obtain rfl : n = 1 := by omega
        have := finrank_scalarHomogeneous_closedForm 1 1
        simp only [show 1 + 1 - 1 = 1 by rfl, Nat.choose_self] at this
        exact hP.trans this.le
  · rcases Nat.lt_or_ge n 1 with hn0 | hn1
    · obtain rfl : n = 0 := by omega
      rw [scalarHarmonicSubmodule_zero_eq_bot (by omega), finrank_bot]
      omega
    · obtain rfl : n = 1 := by omega
      rw [scalarHarmonicSubmodule_one_eq_bot hk, finrank_bot]
      omega

/-- **`H_k` is irreducible under `O(n)`**, on real polynomials, every `n` [BDS10, (4), p. 7]: a
subspace of `H_k` invariant under every `p ↦ p(Ax)`, `A ∈ O(n)`, is `0` or `H_k`. -/
theorem eq_bot_or_eq_scalarHarmonicSubmodule_of_orthogonal_invariant {k : ℕ}
    (V : Submodule ℝ (MvPolynomial (Fin n) ℝ)) (hV : V ≤ scalarHarmonicSubmodule n k)
    (hA : ∀ (A : Matrix.orthogonalGroup (Fin n) ℝ) p, p ∈ V →
      scalarLinearSubst (orthogonalMatrix A) p ∈ V) :
    V = ⊥ ∨ V = scalarHarmonicSubmodule n k := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · exact eq_bot_or_eq_of_le_of_finrank_le_one hV
      (finrank_scalarHarmonicSubmodule_le_one (by omega) k)
  have hn0 : 0 < n := by omega
  by_cases hV0 : V = ⊥
  · exact Or.inl hV0
  right
  set U : Submodule ℝ (sphericalHarmonicLp n k) :=
    (V.map (sphereRestrictLp n)).comap (sphericalHarmonicLp n k).subtype with hUdef
  have hU : ∀ (A : Matrix.orthogonalGroup (Fin n) ℝ) f, f ∈ U →
      sphericalHarmonicOrthogonal k A f ∈ U := by
    intro A f hf
    obtain ⟨p, hpV, hpf⟩ := hf
    refine ⟨scalarOrthogonalAction A p, ?_, ?_⟩
    · rw [scalarOrthogonalAction_apply]
      exact hA A⁻¹ p hpV
    · change _ = sphereOrthogonalLp A (f : Lp ℝ 2 (sphereMeasure n))
      rw [show (f : Lp ℝ 2 (sphereMeasure n)) = sphereRestrictLp n p from hpf.symm,
        sphereOrthogonalLp_sphereRestrictLp]
  have hU0 : U ≠ ⊥ := by
    intro hbot
    obtain ⟨p, hpV, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV0
    have hmem : (⟨sphereRestrictLp n p, p, hV hpV, rfl⟩ : sphericalHarmonicLp n k) ∈ U :=
      ⟨p, hpV, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hp0 (eq_of_sphereRestrictLp_eq hn0 (hV hpV) (Submodule.zero_mem _)
      (by rw [map_zero]; exact congrArg Subtype.val hmem))
  have hUtop : U = ⊤ := by
    rcases Nat.lt_or_ge n 3 with h3 | h3
    · obtain rfl : n = 2 := by omega
      exact eq_top_of_orthogonal_invariant_two U hU hU0
    · exact eq_top_of_orthogonal_invariant h3 U hU hU0
  refine le_antisymm hV fun q hq => ?_
  have hmem : (⟨sphereRestrictLp n q, q, hq, rfl⟩ : sphericalHarmonicLp n k) ∈ U := by
    rw [hUtop]
    exact Submodule.mem_top
  obtain ⟨p, hpV, hpq⟩ := hmem
  rwa [eq_of_sphereRestrictLp_eq hn0 (hV hpV) hq hpq] at hpV

end ClassicalAnalysis

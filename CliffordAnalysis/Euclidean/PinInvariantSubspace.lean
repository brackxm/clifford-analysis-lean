/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.Centre
public import CliffordAnalysis.Euclidean.Grade
public import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup

/-!
# `H`-invariant subspaces of `Cl_{0,m}` for odd `m`

[BDeSL12, p. 306] considers the `H`-action `a ↦ r a r⁻¹` of `Pin(m)` on `Cl_m` and claims that the
spaces `Cl^s_m` of `s`-vectors are mutually inequivalent irreducible submodules, and that every
`H`-invariant subspace `V` is a `Cl^S_m = ⨁_{s ∈ S} Cl^s_m`. Both claims fail for odd `m`: the
pseudoscalar `e_N` is then central (`euclideanPseudoscalar_mem_center`), so

* right multiplication by `e_N` commutes with every conjugation `a ↦ r a r*` and carries
  `Cl^0_m = ℝ` onto `Cl^m_m = ℝ e_N`: the two are equivalent `H`-modules
  (`pin_conj_grade_zero_equivalent_grade_top_printed`);
* the line `V = ℝ (1 + e_N)` is fixed by every conjugation, but it is no `Cl^S_m`: it contains no
  scalar `≠ 0` (so `0 ∉ S`), while its element `1 + e_N` has scalar part `1`
  (so `0 ∈ S`) (`pin_conj_invariant_subspace_printed`).

For `r ∈ Pin(m)` (mathlib's `pinGroup`) the inverse is `r* = star r`
(`pinGroup.mul_star_self_of_mem`), so the action is written `a ↦ r a (star r)`.

The decomposition into `s`-vectors is right for even `m`, where the centre is `ℝ`
(`center_eq_bot_of_even`); that corrected statement is not proved here.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CliffordAnalysis

variable {m : ℕ}

/-- The `H`-action `a ↦ r a r⁻¹ = r a r*` of `r ∈ Pin(m)` leaves `V` invariant [BDeSL12, p. 306]. -/
def IsPinConjInvariant (V : Submodule ℝ (EuclideanCliffordAlgebra m)) : Prop :=
  ∀ r ∈ pinGroup (euclideanQuadraticForm m), ∀ a ∈ V, r * a * star r ∈ V

/-- A central element is fixed by the `H`-action. -/
private theorem pin_conj_of_mem_center {c : EuclideanCliffordAlgebra m}
    (hc : c ∈ Subalgebra.center ℝ (EuclideanCliffordAlgebra m))
    {r : EuclideanCliffordAlgebra m} (hr : r ∈ pinGroup (euclideanQuadraticForm m)) :
    r * c * star r = c := by
  rw [Subalgebra.mem_center_iff] at hc
  rw [hc r, mul_assoc, pinGroup.mul_star_self_of_mem hr, mul_one]

/-- For odd `m` the line `ℝ (1 + e_N)` is `H`-invariant. -/
private theorem isPinConjInvariant_span_one_add_pseudoscalar (hm : Odd m) :
    IsPinConjInvariant (Submodule.span ℝ {1 + euclideanPseudoscalar m}) := by
  intro r hr a ha
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
  rw [mul_smul_comm, smul_mul_assoc,
    pin_conj_of_mem_center (add_mem (one_mem _) (euclideanPseudoscalar_mem_center hm)) hr]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- **The printed classification of the `H`-invariant subspaces fails for odd `m`**
[BDeSL12, p. 306]: "Let `V` be an arbitrary `H`-invariant subspace of `Cl_m`. Then `V = Cl^S_m`
for some `S`." The line `ℝ (1 + e_N)` is `H`-invariant and is no sum of grade spaces. -/
theorem pin_conj_invariant_subspace_printed (hm : Odd m) :
    ¬ ∀ V : Submodule ℝ (EuclideanCliffordAlgebra m), IsPinConjInvariant V →
      ∃ S : Set ℕ, V = ⨆ s ∈ S, euclideanGrade m s := by
  intro h
  obtain ⟨S, hS⟩ := h _ (isPinConjInvariant_span_one_add_pseudoscalar hm)
  have hne : (∅ : Finset (Fin m)) ≠ univ := by
    obtain ⟨k, rfl⟩ := hm
    exact fun h => (notMem_empty (0 : Fin (2 * k + 1))) (h ▸ mem_univ _)
  let b := euclideanCliffordBasis m
  have hN : euclideanPseudoscalar m = b univ := (euclideanCliffordBasis_eq_monomial m univ).symm
  have h1 : (1 : EuclideanCliffordAlgebra m) = b ∅ := (euclideanCliffordBasis_empty m).symm
  by_cases h0 : 0 ∈ S
  · -- `1 ∈ C⁰ ≤ V = ℝ (1 + e_N)`, impossible on the coordinate of `e_N`
    have hmem : (1 : EuclideanCliffordAlgebra m) ∈ Submodule.span ℝ {1 + euclideanPseudoscalar m} := by
      rw [hS]
      refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem h0 ?_)
      rw [euclideanGrade_zero]
      exact Submodule.mem_span_singleton_self 1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hcu := congrArg (fun x => b.repr x univ) hc
    have hc0 := congrArg (fun x => b.repr x ∅) hc
    simp only [map_smul, map_add, hN, h1, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.add_apply, Finsupp.single_apply, hne, hne.symm, ↓reduceIte, smul_eq_mul] at hcu hc0
    have e1 : c = 0 := by simpa using hcu
    have e2 : c = 1 := by simpa using hc0
    linarith
  · -- every `C^s`, `s ≠ 0`, has scalar coordinate `0`, but `1 + e_N` has scalar coordinate `1`
    have hle : (⨆ s ∈ S, euclideanGrade m s) ≤
        LinearMap.ker ((Finsupp.lapply ∅).comp b.repr.toLinearMap) := by
      refine iSup₂_le fun s hs x hx => ?_
      rw [LinearMap.mem_ker]
      exact repr_eq_zero_of_mem_euclideanGrade hx (by rw [card_empty]; rintro rfl; exact h0 hs)
    have hx := hle (hS ▸ Submodule.mem_span_singleton_self (1 + euclideanPseudoscalar m))
    rw [LinearMap.mem_ker] at hx
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, Finsupp.lapply_apply,
      map_add, hN, h1, Module.Basis.repr_self, Finsupp.single_apply, hne.symm, ↓reduceIte] at hx
    norm_num at hx

/-- **`Cl^0_m` and `Cl^m_m` are equivalent `H`-modules for odd `m`**, against the printed "the
spaces `Cl^s_m` of `s`-vectors are mutually inequivalent" [BDeSL12, p. 306]: right
multiplication by the central pseudoscalar `e_N` is a linear automorphism of `Cl_m` commuting with
every conjugation `a ↦ r a r*`, `r ∈ Pin(m)`, and carrying `Cl^0_m` onto `Cl^m_m`. -/
theorem pin_conj_grade_zero_equivalent_grade_top_printed (hm : Odd m) :
    ∃ φ : EuclideanCliffordAlgebra m ≃ₗ[ℝ] EuclideanCliffordAlgebra m,
      (euclideanGrade m 0).map φ.toLinearMap = euclideanGrade m m ∧
        ∀ r ∈ pinGroup (euclideanQuadraticForm m), ∀ a,
          φ (r * a * star r) = r * φ a * star r := by
  set N := euclideanPseudoscalar m
  set ε : ℝ := (-1) ^ (m * (m + 1) / 2)
  have hsq : N * N = ε • (1 : EuclideanCliffordAlgebra m) := euclideanPseudoscalar_mul_self m
  have hε : ε * ε = 1 := by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hc := Subalgebra.mem_center_iff.mp (euclideanPseudoscalar_mem_center hm)
  refine ⟨LinearEquiv.ofLinearMap (LinearMap.mulRight ℝ N) (LinearMap.mulRight ℝ (ε • N)) ?_ ?_,
    ?_, ?_⟩
  · ext a
    simp [mul_assoc, hsq, smul_smul, hε]
  · ext a
    simp [mul_assoc, hsq, smul_smul, hε]
  · rw [euclideanGrade_zero, euclideanGrade_self, Submodule.map_span, Set.image_singleton]
    simp [N]
  · intro r _ a
    change r * a * star r * N = r * (a * N) * star r
    simp only [mul_assoc]
    rw [hc (star r)]

end CliffordAnalysis

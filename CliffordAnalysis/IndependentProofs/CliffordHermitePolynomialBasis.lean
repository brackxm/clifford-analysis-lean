/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordHermiteMonogenicOperators

/-!
# The Clifford–Hermite polynomial basis, from the operators `O₁`, `O₂`

A second proof that the Clifford polynomials are the internal direct sum of the pieces
`H_{s,m,k} M⁺_ℓ(k)`, `m ≥ 1` (`isInternal_cliffordHermitePolyPiece`,
`Spherical/PolynomialCliffordHermiteMonogenic.lean`, by the joint eigen-decomposition of the
polynomial operators), following [BDeSS06b, §3]: the pieces span by `span_cliffordHermiteSet`, and
they are independent because their images under the injective `Q ↦ e^{−|x|²/2} Q(√2 x)`
(`gaussPoly_injective`, `Transform/CliffordHermiteMonogenicOperators.lean`) are joint eigenspaces of
`O₁ = ½(∂ − x)(∂ + x)` and `O₂ = ½(∂ + x)(∂ − x)` on `𝓢(ℝᵐ; ℂ_m)` with distinct eigenvalues.  Its
imports reach the first proof's module, so the two are independent at the proof-term level only:
this proof uses none of `isJointEigenDecomposition_cliffordHermitePoly`.
-/

@[expose] public section

noncomputable section

open SchwartzMap

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-- **The `H_{s,m,k}(x) P(x)`, `P ∈ M⁺_ℓ(k)`, form a basis of the Clifford polynomials**: the
Clifford polynomials are the internal direct sum of the `H_{s,m,k} M⁺_ℓ(k)`, `m ≥ 1`; the pieces
span by `span_cliffordHermiteSet` and are independent, their images under
`Q ↦ e^{−|x|²/2} Q(√2 x)` being joint eigenspaces of `O₁`, `O₂` with distinct eigenvalues.  The
statement of `isInternal_cliffordHermitePolyPiece`. -/
theorem isInternal_cliffordHermitePolyPiece_of_jointEigen (hm : 0 < m) :
    DirectSum.IsInternal (cliffordHermitePolyPiece m) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · refine iSupIndep_of_iSupIndep_map ((gaussPoly m).restrictScalars ℝ) gaussPoly_injective ?_
    refine iSupIndep_of_jointEigen (K := ℝ)
      (O₁ := (schwartzDiracWeyl m).opOne.restrictScalars ℝ)
      (O₂ := (schwartzDiracWeyl m).opTwo.restrictScalars ℝ)
      (LinearMap.ext fun f => congrArg (fun L : Module.End ℂ (CliffordSchwartz m) => L f)
        (schwartzDiracWeyl m).opOne_commute_opTwo) ?_ ?_ (chEigen_injective hm)
    · rintro i _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
      have hP' := (mem_homogeneousMonogenicSubmodule _).1 hP
      change (schwartzDiracWeyl m).opOne (cliffordHermiteFunction m i.1 P) = _
      rw [opOne_cliffordHermiteFunction hP'.1 hP'.2, ← chConst_cast, ← Complex.coe_smul]
      push_cast; rfl
    · rintro i _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
      have hP' := (mem_homogeneousMonogenicSubmodule _).1 hP
      change (schwartzDiracWeyl m).opTwo (cliffordHermiteFunction m i.1 P) = _
      rw [opTwo_cliffordHermiteFunction hP'.1 hP'.2, ← chConst_cast, ← Complex.coe_smul]
      push_cast; rfl
  · rw [eq_top_iff, ← span_cliffordHermiteSet hm, Submodule.span_le]
    rintro _ ⟨s, k, M, hM, rfl⟩
    exact Submodule.mem_iSup_of_mem (s, k) ⟨M, hM, rfl⟩

@[deprecated (since := "2026-11-18")] alias cliffordHermitePolyPiece_isInternal :=
  isInternal_cliffordHermitePolyPiece_of_jointEigen

end CliffordAnalysis

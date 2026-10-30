/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.Sommen
public import CliffordAnalysis.Polynomial.MonogenicDimension

/-!
# A nonzero Sommen polynomial

`CK/Sommen.lean` proves that `Δ^{k+m}[(x₀ + x)ʲ Pₖ]` is monogenic for `n = 2m + 1` and `Pₖ`
homogeneous monogenic of degree `k`.  That statement would hold vacuously if there were no
nonzero `Pₖ` with `k ≥ 1`.  Here, for `n = 3` and `k = 1`, there is one — the degree-one
monogenics have dimension `2³ · 2 = 16` (`finrank_homogeneousMonogenic_degree_one`) — and for
each such `P₁`, `Δ²[(x₀ + x)⁴ P₁] = 64 · CK(P₁)` is a nonzero monogenic polynomial.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

namespace Examples

/-- The closed form at `n = 3`, `k = 1`, `j = 4`: `Δ²[(x₀ + x)⁴ P₁] = 64 · CK(P₁)`, with
`c(2, 0) = (−2)² · 2! · (2 · 4) = 64`. -/
theorem ckLaplacian_iterate_two_ckPosition_pow_four_mul_boundaryLift {P : CliffordPolynomial 3}
    (hP : P ∈ homogeneousCliffordSubmodule 3 1) (hmono : PolynomialMonogenic P) :
    ckLaplacian^[2] (ckPosition 3 ^ 4 * ckBoundaryLift P) = (64 : ℝ) • ckExtension P := by
  have h := ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_eq_smul_ckExtension 1 hP hmono
    (by norm_num) 0
  norm_num [fueterSceConstant, Finset.prod_range_succ, Nat.factorial] at h
  exact h

/-- **Sommen's theorem at `n = 3`, `k = 1` is not vacuous**: there is a homogeneous monogenic
`P₁` of degree one for which `Δ²[(x₀ + x)⁴ P₁]` is a nonzero monogenic polynomial. -/
theorem exists_ckLaplacian_iterate_two_ckPosition_pow_four_mul_boundaryLift :
    ∃ P : CliffordPolynomial 3, P ∈ homogeneousCliffordSubmodule 3 1 ∧ PolynomialMonogenic P ∧
      ckDirac (ckLaplacian^[2] (ckPosition 3 ^ 4 * ckBoundaryLift P)) = 0 ∧
      ckLaplacian^[2] (ckPosition 3 ^ 4 * ckBoundaryLift P) ≠ 0 := by
  have hpos : 0 < Module.finrank ℝ (HomogeneousMonogenicPolynomial 3 1) := by
    rw [finrank_homogeneousMonogenic_degree_one (by norm_num)]
    norm_num
  obtain ⟨P, hP0⟩ : ∃ P : HomogeneousMonogenicPolynomial 3 1, P ≠ 0 := by
    by_contra h
    push Not at h
    have : Subsingleton (HomogeneousMonogenicPolynomial 3 1) := ⟨fun a b => by rw [h a, h b]⟩
    rw [Module.finrank_zero_of_subsingleton] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨hP, hmono⟩ := (mem_homogeneousMonogenicSubmodule P.1).mp P.2
  have hP0' : P.1 ≠ 0 := fun h => hP0 (Subtype.ext h)
  exact ⟨P.1, hP, hmono, ckDirac_ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift 1 hP hmono 4,
    ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_ne_zero 1 hP hmono (by norm_num) hP0'⟩

end Examples

end CliffordAnalysis

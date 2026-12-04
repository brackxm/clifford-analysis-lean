/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Theorems.OneCapCounterexample
public import CliffordAnalysis.Hardy.SzegoDiagonals.Theorems.ParavectorCounterexample
public import CliffordAnalysis.Hardy.SzegoDiagonals.Theorems.QuantitativeBound

/-!
# Non-scalar diagonals of the hypersurface Szegő kernel

From Michael Brackx, *Non-scalar diagonals of Clifford Szegő kernels*, companion archive
0.0.1, DOI 10.5281/zenodo.24724324 (the earlier verification-only supplement is
DOI 10.5281/zenodo.24529480). The plateau-profile construction refutes the positive-real
interpretation of [BDeS08, Proposition 6.3] in every ambient dimension at least four. The
exponential-profile construction gives strictly convex domains, arbitrarily close to the ball,
whose diagonal at the origin is `a + b e₁e₂e₃e₄` with `a > b > 0` and `a − b ≥ 1/|∂Ω|`.
The kernel and domains are the library's own; the construction assumes no variation identity
or non-scalar witness.
-/
@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

/-- Every ambient dimension at least four admits a smooth bounded domain containing
the origin whose Szegő diagonal at the origin is not a real scalar. -/
theorem exists_hypersurfaceSzegoKernel_self_not_scalar {n : ℕ} (hn : 2 ≤ n + 1)
    (hm : 4 ≤ n + 1) :
    ∃ D : ClassicalAnalysis.SmoothDomain (n + 1),
      (0 : EuclideanPoint (n + 1)) ∈ domainInner D ∧
      ∀ r : ℝ, hypersurfaceSzegoKernel D hn 0 0 ≠
        algebraMap ℝ (EuclideanCliffordAlgebra (n + 1)) r := by
  exact SzegoDiagonals.ExistingDependencies.actual_counterexample n hm

/-- The assertion that every interior Szegő diagonal is a positive real number
fails in every ambient dimension at least four [BDeS08, Proposition 6.3]. -/
theorem not_forall_hypersurfaceSzegoKernel_self_positive_real {n : ℕ} (hn : 2 ≤ n + 1)
    (hm : 4 ≤ n + 1) :
    ¬ (∀ (D : ClassicalAnalysis.SmoothDomain (n + 1)) (x : EuclideanPoint (n + 1)),
      x ∈ domainInner D →
        ∃ r : ℝ, 0 < r ∧ hypersurfaceSzegoKernel D hn x x = algebraMap ℝ _ r) := by
  obtain ⟨D, hx, h⟩ := exists_hypersurfaceSzegoKernel_self_not_scalar hn hm
  intro hreal
  obtain ⟨r, _, hr⟩ := hreal D 0 hx
  exact h r hr

/-- Every ambient dimension at least four admits a smooth bounded domain with strictly convex
closure containing the origin, whose Szegő diagonal at the origin is `a + b e₁e₂e₃e₄` with
`0 < b < a` and `1/|∂Ω| ≤ a − b`; in particular it is not a real scalar. -/
theorem exists_strictConvex_hypersurfaceSzegoKernel_self_eq_add_bladeFour {n : ℕ}
    (hn : 2 ≤ n + 1) (hm : 4 ≤ n + 1) :
    ∃ D : ClassicalAnalysis.SmoothDomain (n + 1),
      StrictConvex ℝ (closure D.inner) ∧ (0 : EuclideanPoint (n + 1)) ∈ domainInner D ∧
      ∃ a b : ℝ, 0 < b ∧ b < a ∧ 1 / D.surfaceMeasure.real D.boundary ≤ a - b ∧
        hypersurfaceSzegoKernel D hn 0 0 =
          a • (1 : EuclideanCliffordAlgebra (n + 1)) +
            b • SzegoDiagonals.ExistingPaperDiagonalForm.bladeFour (n + 1) hm := by
  obtain ⟨δ, hδall, hδ⟩ :=
    ((SzegoDiagonals.ExistingGeneralRadial.exponential_paper_counterexample n hm).and
      self_mem_nhdsWithin).exists
  obtain ⟨s, hs⟩ := (hδall hδ).exists
  obtain ⟨-, hconv, h0, a, b, hb, hba, -, harea, hform⟩ := hs
  exact ⟨_, hconv, h0, a, b, hb, hba, harea, hform⟩

/-- The positive-real assertion fails already on smooth domains with strictly convex closure, in
every ambient dimension at least four [BDeS08, Proposition 6.3]. -/
theorem not_forall_strictConvex_hypersurfaceSzegoKernel_self_positive_real {n : ℕ}
    (hn : 2 ≤ n + 1) (hm : 4 ≤ n + 1) :
    ¬ (∀ (D : ClassicalAnalysis.SmoothDomain (n + 1)) (x : EuclideanPoint (n + 1)),
      StrictConvex ℝ (closure D.inner) → x ∈ domainInner D →
        ∃ r : ℝ, 0 < r ∧ hypersurfaceSzegoKernel D hn x x = algebraMap ℝ _ r) := by
  obtain ⟨D, hconv, h0, a, b, hb, -, -, hform⟩ :=
    exists_strictConvex_hypersurfaceSzegoKernel_self_eq_add_bladeFour hn hm
  intro hreal
  obtain ⟨r, -, hr⟩ := hreal D 0 hconv h0
  rw [hform] at hr
  refine SzegoDiagonals.ExistingClifford.not_scalar_of_gradeFourCoefficient_ne_zero (n + 1) hm _
    ?_ ⟨r, hr⟩
  rw [SzegoDiagonals.ExistingClifford.gradeFourCoefficient_apply,
    SzegoDiagonals.ExistingPaperDiagonalForm.coordinate_twoComponent,
    ite_eq_right (SzegoDiagonals.ExistingClifford.firstFourBlade_ne_empty (n + 1) hm).symm, ite_eq_left rfl]
  simpa using hb.ne'

end CliffordAnalysis

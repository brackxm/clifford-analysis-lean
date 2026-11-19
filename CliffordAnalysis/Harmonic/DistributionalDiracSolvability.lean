/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.DiracSolvabilityGrowth
public import ClassicalAnalysis.Calculus.IteratedFDerivSymmetric

/-!
# `D S = T` for distributions given as derivatives of functions

[BDS82, 19.3, p. 161; 19.5, p. 163]: every `T ∈ V*_(1)(Ω; A)` is `D S` for some
`S ∈ V*_(1)(Ω; A)` (19.3), and every `T ∈ S*_(1)(ℝ^{m+1}; A)` is `D S` for some
`S ∈ S*_(1)(ℝ^{m+1}; A)` (19.5). The source proves 19.5 by writing `T = ∂^α g` with `g`
continuous of slow growth (Theorem 5.4) and `S = ∂^α f`, `D f = g` (19.4). Here, for the
library's Clifford-valued distributions on the whole space (`CliffordDistribution`,
`distributionalDirac`, `CliffordAnalysis/Distribution/`):

* `testLineDeriv`, `testLineDeriv_comm` — line derivatives of test functions commute (Schwarz);
* `distributionalLineDeriv`, `distributionalLineDeriv_comm`, `mapCLM_distributionalLineDeriv`,
  `distributionalDirac_distributionalLineDeriv` — the distributional line derivatives commute with each
  other, with the coefficient maps and with `D`;
* `distributionalPartialWord`, `distributionalDirac_distributionalPartialWord` — `D ∂^α = ∂^α D`;
* `exists_distributionalDirac_eq_distributionalPartialWord` — **19.3 for `T = ∂^α g`**, `g` smooth:
  `D(∂^α f) = ∂^α g` with `f` smooth, through `D f = g` on the whole space;
* `exists_distributionalDirac_eq_distributionalPartialWord_of_norm_le` — **19.5 for `T = ∂^α g`**,
  `g` smooth of slow growth: `f` smooth of slow growth with growth factor `2l + 4`, so
  `S = ∂^α f` is tempered, through 19.4 (`exists_smoothDirac_eq_of_norm_le`).

## Deviations from the source

* The distributions are given in the form `∂^α g` with `g` smooth: the structure theorem 5.4
  (`T = ∂^α g` with `g` continuous of slow growth for `T ∈ S*`) and its local version for `V*`
  are not formalized, and the solution of `D f = g` is used in the library's `C¹`/`C^∞` form, so
  `g` is taken smooth rather than continuous.
* The open set of 19.3 is the whole space; the source's general `Ω` goes through a partition of
  unity and the Runge approximation 18.9, not formalized for distributions.
* As in `Harmonic/DiracSolvabilityGrowth.lean`, the operator is `D = ∑ eᵢ ∂ᵢ` on `ℝ^{n+1}` with
  the generators of `Cl_{0,n+1}`; the distributions are tested against real test functions
  (`CliffordAnalysis/Distribution/Basic.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

open scoped Distributions ContDiff

noncomputable section

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## `D` commutes with the line derivatives -/

/-- The line derivative of test functions, of infinite order. -/
abbrev testLineDeriv (v : EuclideanPoint n) :
    𝓓(euclideanOpens n, ℝ) →L[ℝ] 𝓓(euclideanOpens n, ℝ) :=
  TestFunction.lineDerivCLM ℝ v

/-- Line derivatives of test functions commute (Schwarz). -/
theorem testLineDeriv_comm (v w : EuclideanPoint n) (φ : 𝓓(euclideanOpens n, ℝ)) :
    testLineDeriv v (testLineDeriv w φ) = testLineDeriv w (testLineDeriv v φ) :=
  ClassicalAnalysis.testFunction_lineDerivCLM_comm v w φ

/-- The distributional line derivative on Clifford-valued distributions. -/
abbrev distributionalLineDeriv (v : EuclideanPoint n) :
    CliffordDistribution n →L[ℝ] CliffordDistribution n :=
  Distribution.lineDerivCLM v

@[deprecated (since := "2026-11-18")] alias distLineDeriv := distributionalLineDeriv

/-- **Distributional line derivatives commute.** -/
theorem distributionalLineDeriv_comm (v w : EuclideanPoint n) (T : CliffordDistribution n) :
    distributionalLineDeriv v (distributionalLineDeriv w T) = distributionalLineDeriv w (distributionalLineDeriv v T) := by
  ext φ : 1
  change -(-T (testLineDeriv w (testLineDeriv v φ))) =
    -(-T (testLineDeriv v (testLineDeriv w φ)))
  rw [testLineDeriv_comm]

@[deprecated (since := "2026-11-18")] alias distLineDeriv_comm := distributionalLineDeriv_comm

/-- `mapCLM` commutes with the distributional line derivatives. -/
theorem mapCLM_distributionalLineDeriv
    (A : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n)
    (v : EuclideanPoint n) (T : CliffordDistribution n) :
    Distribution.mapCLM A (distributionalLineDeriv v T) = distributionalLineDeriv v (Distribution.mapCLM A T) := by
  ext φ : 1
  change A (-T (testLineDeriv v φ)) = -A (T (testLineDeriv v φ))
  rw [map_neg]

@[deprecated (since := "2026-11-18")] alias mapCLM_distLineDeriv := mapCLM_distributionalLineDeriv

/-- **`D` commutes with the line derivatives**: `D ∂_v T = ∂_v D T`. -/
theorem distributionalDirac_distributionalLineDeriv (v : EuclideanPoint n) (T : CliffordDistribution n) :
    distributionalDirac n (distributionalLineDeriv v T) = distributionalLineDeriv v (distributionalDirac n T) :=
  ClassicalAnalysis.distributionalDiracWith_lineDerivCLM _ _ v T

@[deprecated (since := "2026-11-18")]
alias distributionalDirac_distLineDeriv := distributionalDirac_distributionalLineDeriv

/-- The iterated distributional derivative `∂_{e_{A₁}} ⋯ ∂_{e_{Aₖ}} T` along coordinate
directions. -/
def distributionalPartialWord (A : List (Fin n)) (T : CliffordDistribution n) :
    CliffordDistribution n :=
  A.foldr (fun i S => distributionalLineDeriv (standardBasisVector i) S) T

@[deprecated (since := "2026-11-18")] alias distributionalIterDeriv := distributionalPartialWord

/-- **`D` commutes with `∂^α`.** -/
theorem distributionalDirac_distributionalPartialWord (A : List (Fin n))
    (T : CliffordDistribution n) :
    distributionalDirac n (distributionalPartialWord A T) =
      distributionalPartialWord A (distributionalDirac n T) := by
  induction A with
  | nil => rfl
  | cons i A ih =>
    simp only [distributionalPartialWord, List.foldr_cons] at ih ⊢
    rw [distributionalDirac_distributionalLineDeriv, ih]

@[deprecated (since := "2026-11-18")]
alias distributionalDirac_distributionalIterDeriv := distributionalDirac_distributionalPartialWord

/-! ## `D S = T` -/

/-- **`D S = T` for `T = ∂^α g`** [BDS82, 19.3, p. 161, on `ℝ^{n+1}`]: for `g` smooth on
`ℝ^{n+1}`, `n + 1 ≥ 2`, and every multi-index `α` (a list of coordinate directions), there is
`f` smooth with `D(∂^α f) = ∂^α g` as distributions; `D f = g` on the whole space
(`exists_smoothDirac_eq_of_cliffordSmoothOn`) and `D ∂^α = ∂^α D`. -/
theorem exists_distributionalDirac_eq_distributionalPartialWord (hn : 2 ≤ n + 1)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hg : CliffordSmooth g)
    (A : List (Fin (n + 1))) :
    ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), CliffordSmooth f ∧
      distributionalDirac (n + 1) (distributionalPartialWord A (cliffordOfFun f)) =
        distributionalPartialWord A (cliffordOfFun g) := by
  obtain ⟨f, hf, hfD⟩ := exists_smoothDirac_eq_of_cliffordSmoothOn hn (cliffordSmoothOn_univ.2 hg)
  have hf' : CliffordSmooth f := cliffordSmoothOn_univ.1 hf
  refine ⟨f, hf', ?_⟩
  rw [distributionalDirac_distributionalPartialWord, distributionalDirac_cliffordOfFun hf',
    show smoothDirac f = g from funext hfD]

@[deprecated (since := "2026-11-18")]
alias exists_distributionalDirac_eq_distributionalIterDeriv :=
  exists_distributionalDirac_eq_distributionalPartialWord

/-- **Theorem 19.5 for `T = ∂^α g`, `g` of slow growth** [BDS82, 19.5, p. 163]: for `g` smooth on
`ℝ^{n+1}`, `n + 1 ≥ 2`, with `‖g(x)‖ ≤ c (1 + |x|)^l`, and every `α`, there is `f` smooth with
`‖f(x)‖ ≤ C (1 + |x|)^{2l + 4}` and `D(∂^α f) = ∂^α g`: the tempered distribution `S = ∂^α f`
solves `D S = T` (19.4, `exists_smoothDirac_eq_of_norm_le`). -/
theorem exists_distributionalDirac_eq_distributionalPartialWord_of_norm_le (hn : 2 ≤ n + 1)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hg : CliffordSmooth g)
    {c : ℝ} {l : ℕ} (hgb : ∀ x, ‖cliffordCoordinates g x‖ ≤ c * (1 + euclideanNorm x) ^ l)
    (A : List (Fin (n + 1))) :
    ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), CliffordSmooth f ∧
      (∃ C, ∀ x, ‖cliffordCoordinates f x‖ ≤ C * (1 + euclideanNorm x) ^ (2 * l + 4)) ∧
      distributionalDirac (n + 1) (distributionalPartialWord A (cliffordOfFun f)) =
        distributionalPartialWord A (cliffordOfFun g) := by
  have hgs : CliffordSmoothOn g Set.univ := cliffordSmoothOn_univ.2 hg
  obtain ⟨f, hreg, hfD, hgrowth⟩ :=
    exists_smoothDirac_eq_of_norm_le hn (hgs.cliffordContDiffOn 1) hgb
  have hf' : CliffordSmooth f := cliffordSmoothOn_univ.1
    (contDiffOn_infty.2 fun m => hreg m (hgs.cliffordContDiffOn m))
  refine ⟨f, hf', hgrowth, ?_⟩
  rw [distributionalDirac_distributionalPartialWord, distributionalDirac_cliffordOfFun hf',
    show smoothDirac f = g from funext hfD]

@[deprecated (since := "2026-11-18")]
alias exists_distributionalDirac_eq_distributionalIterDeriv_of_norm_le :=
  exists_distributionalDirac_eq_distributionalPartialWord_of_norm_le

end CliffordAnalysis

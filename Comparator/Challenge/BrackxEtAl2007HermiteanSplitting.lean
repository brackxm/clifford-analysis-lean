/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.DiracWeyl.HermitianSplitting
public import CliffordAnalysis.Transform.SmoothCliffordDiracWeyl

/-!
# The comparator challenge: [BBDeSESS07b]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2007HermiteanSplitting.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem

namespace CliffordAnalysis.Comparator.BBDeSESS07b

variable {n : ℕ}

/-- **[BBDeSESS07b, (5.2)–(5.3)], p. 10**: `𝔣ₖ† : ℂSₙ^{(j)} → ℂSₙ^{(j+1)}` and
`𝔣ₖ : ℂSₙ^{(j)} → ℂSₙ^{(j−1)}`, the spinor degree being the eigenvalue of `β`. -/
theorem display_5_2_5_3 (k : Fin n) {F : cliffordSmoothFun (n + n)} {j : ℂ}
    (hF : (smoothDiracWeylC (n + n)).spinEuler F = j • F) :
    (smoothDiracWeylC (n + n)).spinEuler ((smoothDiracWeylC (n + n)).wittDagger k F) =
        (j + 1) • (smoothDiracWeylC (n + n)).wittDagger k F ∧
      (smoothDiracWeylC (n + n)).spinEuler ((smoothDiracWeylC (n + n)).witt k F) =
        (j - 1) • (smoothDiracWeylC (n + n)).witt k F := sorry

/-- **[BBDeSESS07b, Proposition 5.1], p. 11**: for `F = F₀ + ⋯ + Fₙ` split into its homogeneous
spinor parts, `∂_z† F = 0` iff `∂_z† F_j = 0` for all `j`, and `∂_z F = 0` iff `∂_z F_j = 0` for all
`j`. -/
theorem proposition_5_1 (F : ℕ → cliffordSmoothFun (n + n))
    (hF : ∀ j ∈ Finset.range (n + 1), (smoothDiracWeylC (n + n)).spinEuler (F j) = (j : ℂ) • F j) :
    ((smoothDiracWeylC (n + n)).hDiracDagger (∑ j ∈ Finset.range (n + 1), F j) = 0 ↔
        ∀ j ∈ Finset.range (n + 1), (smoothDiracWeylC (n + n)).hDiracDagger (F j) = 0) ∧
      ((smoothDiracWeylC (n + n)).hDirac (∑ j ∈ Finset.range (n + 1), F j) = 0 ↔
        ∀ j ∈ Finset.range (n + 1), (smoothDiracWeylC (n + n)).hDirac (F j) = 0) := sorry

/-- **[BBDeSESS07b, §5], p. 11**, `j = 0`: for `F = αI`, `∂_z† F = 0` holds, and `∂_z F = 0` iff
`∂_{zⱼ} F = 0` for all `j`: the solutions are the anti-holomorphic `α`. -/
theorem degree_zero {F : cliffordSmoothFun (n + n)}
    (hF : ∀ k, (smoothDiracWeylC (n + n)).witt k F = 0) :
    (smoothDiracWeylC (n + n)).hDiracDagger F = 0 ∧
      ((smoothDiracWeylC (n + n)).hDirac F = 0 ↔ ∀ j, (smoothDiracWeylC (n + n)).dz j F = 0) := sorry

/-- **[BBDeSESS07b, §5], p. 11**, `j = n`: for `F = β 𝔣₁†⋯𝔣ₙ† I`, `∂_z F = 0` holds, and
`∂_z† F = 0` iff `∂_{zⱼᶜ} F = 0` for all `j`: the solutions are the holomorphic `β`. -/
theorem degree_top {F : cliffordSmoothFun (n + n)}
    (hF : ∀ k, (smoothDiracWeylC (n + n)).wittDagger k F = 0) :
    (smoothDiracWeylC (n + n)).hDirac F = 0 ∧
      ((smoothDiracWeylC (n + n)).hDiracDagger F = 0 ↔ ∀ j, (smoothDiracWeylC (n + n)).dzc j F = 0) := sorry

/-- **[BBDeSESS07b, §6], p. 12**, spinor degree `1`: `F = ∑ₖ 𝔣ₖ† Gₖ` is `h`-monogenic iff
`[G₁, …, Gₙ]` is divergence free, `∂_z† F = ∑ₖ ∂_{zₖᶜ} Gₖ = 0`, and rotation free,
`∂_{zⱼ} Gₖ = ∂_{zₖ} Gⱼ` (for `n = 2`, `∂_{z₁} f₂ − ∂_{z₂} f₁ = 0 = ∂_{z₁ᶜ} f₁ + ∂_{z₂ᶜ} f₂`). -/
theorem degree_one {G : Fin n → cliffordSmoothFun (n + n)}
    (hG : ∀ j l, (smoothDiracWeylC (n + n)).witt l (G j) = 0) :
    (smoothDiracWeylC (n + n)).hDiracDagger (∑ k, (smoothDiracWeylC (n + n)).wittDagger k (G k)) =
        ∑ k, (smoothDiracWeylC (n + n)).dzc k (G k) ∧
      ((smoothDiracWeylC (n + n)).hDirac (∑ k, (smoothDiracWeylC (n + n)).wittDagger k (G k)) = 0 ↔
        ∀ j k, (smoothDiracWeylC (n + n)).dz j (G k) = (smoothDiracWeylC (n + n)).dz k (G j)) := sorry

end CliffordAnalysis.Comparator.BBDeSESS07b

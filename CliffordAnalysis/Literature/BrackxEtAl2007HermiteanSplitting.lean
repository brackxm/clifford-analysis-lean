/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianSplitting
public import CliffordAnalysis.Transform.SmoothCliffordDiracWeyl

/-!
# [BBDeSESS07b]: Fundaments of Hermitean Clifford analysis. Part II: Splitting of h-monogenic equations

F. Brackx, J. Bureš, H. De Schepper, D. Eelbode, F. Sommen and V. Souček, "Fundaments of
Hermitean Clifford analysis. Part II: Splitting of h-monogenic equations," *Complex Var. Elliptic
Equ.* **52** (2007), no. 10–11, 1063–1079, DOI 10.1080/17476930701466614; read on the authors'
preprint in the corpus (13 pp.), whose page numbers the docstrings give and whose numbering
(Proposition 5.1, its one numbered statement) the statements follow.

The paper's results, each stated as the paper states it and proved by one declaration of the
library, in the setting of Part I and the Toolbox (`Literature/BrackxEtAl2007HermiteanComplexStructure.lean`,
`Literature/BrackxEtAl2008HermiteanToolbox.lean`): smooth functions `cliffordSmoothFun (n + n)`
with the operators of `smoothDiracWeylC (n + n)`, `∂_z`, `∂_z†` (`hDirac`, `hDiracDagger`),
`∂_{zⱼ}`, `∂_{zⱼᶜ}` (`dz`, `dzc`), `β = ∑ 𝔣ⱼ†𝔣ⱼ` (`spinEuler`); the splitting itself is a statement
about any module on which the Hermitean Dirac–Weyl system acts
(`ClassicalAnalysis/DiracWeyl/HermitianSplitting.lean`).

Where the formal statement departs from the paper:

* §5: the homogeneous parts `ℂSₙ^{(j)} = (ℂΛₙ†)^{(j)} I` are read as the eigenspaces `β = j` of the
  spin-Euler operator, which counts the factors `𝔣ₖ†` of `𝔣_{k₁}† ⋯ 𝔣_{kⱼ}† I` (`β I = 0`,
  `β 𝔣ₖ† = 𝔣ₖ†(β + 1)`); (5.2)–(5.3) are stated as `𝔣ₖ†`, `𝔣ₖ` shifting the eigenvalue by `±1`; the
  degree-`0` functions `F = αI` are read as the `F` killed by every `𝔣ₖ` (`𝔣ₖ I = 0`), with
  `∂_{zⱼ}(αI) = (∂_{zⱼ}α) I`, so "`α` anti-holomorphic" is `∂_{zⱼ} F = 0` for all `j`; the degree-`n`
  functions `F = β 𝔣₁†⋯𝔣ₙ† I` as the `F` killed by every `𝔣ₖ†`; the paper's "`n` independent
  subsystems, `j = 0, …, n`" are `n + 1`;
* §6: the characterization for `n = 2` is stated for every `n` and spinor degree `1`,
  `F = ∑ₖ 𝔣ₖ† Gₖ` with each `Gₖ` of degree `0` (for `n = 2`, `Gₖ = fₖ I`): `∂_z† F = ∑ₖ ∂_{zₖᶜ} Gₖ`
  and `∂_z F = 0` iff `∂_{zⱼ} Gₖ = ∂_{zₖ} Gⱼ`; with the degrees `0` and `n` and Proposition 5.1 this
  is the full characterization for `n = 2`.

Not stated: the splitting of the Dirac equation by the columns of a matrix realization (§2), the
recall of Part I (§§3–4), the invariance of `ℂSₙ^{(j)}` under `Spin_J(2n)` through its Lie algebra
(§5, a remark), and the Dirac matrices of §6.

This file is [BBDeSESS07b]'s reference key: `references.md` points here and records how the paper
was read.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem

namespace CliffordAnalysis.BBDeSESS07b

variable {n : ℕ}

/-- **[BBDeSESS07b, (5.2)–(5.3)], p. 10**: `𝔣ₖ† : ℂSₙ^{(j)} → ℂSₙ^{(j+1)}` and
`𝔣ₖ : ℂSₙ^{(j)} → ℂSₙ^{(j−1)}`, the spinor degree being the eigenvalue of `β`. -/
theorem display_5_2_5_3 (k : Fin n) {F : cliffordSmoothFun (n + n)} {j : ℂ}
    (hF : (smoothDiracWeylC (n + n)).spinEuler F = j • F) :
    (smoothDiracWeylC (n + n)).spinEuler ((smoothDiracWeylC (n + n)).wittDagger k F) =
        (j + 1) • (smoothDiracWeylC (n + n)).wittDagger k F ∧
      (smoothDiracWeylC (n + n)).spinEuler ((smoothDiracWeylC (n + n)).witt k F) =
        (j - 1) • (smoothDiracWeylC (n + n)).witt k F :=
  ⟨spinEuler_wittDagger_apply_of_eigen _ k hF, spinEuler_witt_apply_of_eigen _ k hF⟩

/-- **[BBDeSESS07b, Proposition 5.1], p. 11**: for `F = F₀ + ⋯ + Fₙ` split into its homogeneous
spinor parts, `∂_z† F = 0` iff `∂_z† F_j = 0` for all `j`, and `∂_z F = 0` iff `∂_z F_j = 0` for all
`j`. -/
theorem proposition_5_1 (F : ℕ → cliffordSmoothFun (n + n))
    (hF : ∀ j ∈ Finset.range (n + 1), (smoothDiracWeylC (n + n)).spinEuler (F j) = (j : ℂ) • F j) :
    ((smoothDiracWeylC (n + n)).hDiracDagger (∑ j ∈ Finset.range (n + 1), F j) = 0 ↔
        ∀ j ∈ Finset.range (n + 1), (smoothDiracWeylC (n + n)).hDiracDagger (F j) = 0) ∧
      ((smoothDiracWeylC (n + n)).hDirac (∑ j ∈ Finset.range (n + 1), F j) = 0 ↔
        ∀ j ∈ Finset.range (n + 1), (smoothDiracWeylC (n + n)).hDirac (F j) = 0) :=
  ⟨hDiracDagger_sum_eq_zero_iff _ F _ hF, hDirac_sum_eq_zero_iff _ F _ hF⟩

/-- **[BBDeSESS07b, §5], p. 11**, `j = 0`: for `F = αI`, `∂_z† F = 0` holds, and `∂_z F = 0` iff
`∂_{zⱼ} F = 0` for all `j`: the solutions are the anti-holomorphic `α`. -/
theorem degree_zero {F : cliffordSmoothFun (n + n)}
    (hF : ∀ k, (smoothDiracWeylC (n + n)).witt k F = 0) :
    (smoothDiracWeylC (n + n)).hDiracDagger F = 0 ∧
      ((smoothDiracWeylC (n + n)).hDirac F = 0 ↔ ∀ j, (smoothDiracWeylC (n + n)).dz j F = 0) :=
  ⟨hDiracDagger_eq_zero_of_vacuum _ hF, hDirac_eq_zero_iff_of_vacuum _ hF⟩

/-- **[BBDeSESS07b, §5], p. 11**, `j = n`: for `F = β 𝔣₁†⋯𝔣ₙ† I`, `∂_z F = 0` holds, and
`∂_z† F = 0` iff `∂_{zⱼᶜ} F = 0` for all `j`: the solutions are the holomorphic `β`. -/
theorem degree_top {F : cliffordSmoothFun (n + n)}
    (hF : ∀ k, (smoothDiracWeylC (n + n)).wittDagger k F = 0) :
    (smoothDiracWeylC (n + n)).hDirac F = 0 ∧
      ((smoothDiracWeylC (n + n)).hDiracDagger F = 0 ↔ ∀ j, (smoothDiracWeylC (n + n)).dzc j F = 0) :=
  ⟨hDirac_eq_zero_of_top _ hF, hDiracDagger_eq_zero_iff_of_top _ hF⟩

/-- **[BBDeSESS07b, §6], p. 12**, spinor degree `1`: `F = ∑ₖ 𝔣ₖ† Gₖ` is `h`-monogenic iff
`[G₁, …, Gₙ]` is divergence free, `∂_z† F = ∑ₖ ∂_{zₖᶜ} Gₖ = 0`, and rotation free,
`∂_{zⱼ} Gₖ = ∂_{zₖ} Gⱼ` (for `n = 2`, `∂_{z₁} f₂ − ∂_{z₂} f₁ = 0 = ∂_{z₁ᶜ} f₁ + ∂_{z₂ᶜ} f₂`). -/
theorem degree_one {G : Fin n → cliffordSmoothFun (n + n)}
    (hG : ∀ j l, (smoothDiracWeylC (n + n)).witt l (G j) = 0) :
    (smoothDiracWeylC (n + n)).hDiracDagger (∑ k, (smoothDiracWeylC (n + n)).wittDagger k (G k)) =
        ∑ k, (smoothDiracWeylC (n + n)).dzc k (G k) ∧
      ((smoothDiracWeylC (n + n)).hDirac (∑ k, (smoothDiracWeylC (n + n)).wittDagger k (G k)) = 0 ↔
        ∀ j k, (smoothDiracWeylC (n + n)).dz j (G k) = (smoothDiracWeylC (n + n)).dz k (G j)) :=
  ⟨hDiracDagger_degree_one _ hG, hDirac_degree_one_eq_zero_iff _ hG⟩

end CliffordAnalysis.BBDeSESS07b

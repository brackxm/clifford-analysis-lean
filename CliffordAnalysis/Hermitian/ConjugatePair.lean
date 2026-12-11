/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.SmoothConstants
public import ClassicalAnalysis.DiracWeyl.HermitianConjugatePair

/-!
# Hermitean conjugate pairs of smooth functions: the vacuum `I`

The constant function `I` (the self-adjoint idempotent `I = 𝔣₁𝔣₁† ⋯ 𝔣ₙ𝔣ₙ†`) is a nonzero vacuum of
`smoothDiracWeylC (n + n)`: every `Dⱼ` and every `𝔣ⱼ` kills it (`smoothConst_hermIdem_vacuum`). So
the counterexamples of `ClassicalAnalysis/DiracWeyl/HermitianConjugatePair.lean` apply to the smooth
`ℂ_{2n}`-valued functions: [BDeSLS13, Theorem 4] as printed (`G⁰ = z₁ I`) and the printed equation
for `V` in [BDeSLS13, Theorem 9'] (`g¹ = z̄ₙ I`, `F⁰ = zₙ z̄ₙ I`, `V = z₁ z̄₁ I`) fail for every
`n ≥ 2` (`smoothDiracWeylC_not_conjugatePair_of_system'_printed`,
`smoothDiracWeylC_not_potential_second_kind_printed`).
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem

namespace CliffordAnalysis

variable {n : ℕ}

/-- The constant function `I` is a nonzero vacuum: `Dⱼ I = 0` and `𝔣ⱼ I = 0`. -/
theorem smoothConst_hermIdem_vacuum :
    smoothConst (coordOf (complexEucGens (n + n)).hermIdem) ≠ 0 ∧
      (∀ i, (smoothDiracWeylC (n + n)).D i
        (smoothConst (coordOf (complexEucGens (n + n)).hermIdem)) = 0) ∧
      ∀ j, (smoothDiracWeylC (n + n)).witt j
        (smoothConst (coordOf (complexEucGens (n + n)).hermIdem)) = 0 := by
  refine ⟨fun h => ?_, fun i => D_smoothConst i _, fun j => ?_⟩
  · have := congrArg (fun f : cliffordSmoothFun (n + n) => f 0) h
    simp only [smoothConst_apply, cliffordSmoothFun.zero_apply] at this
    exact coordOf_ne_zero hermIdem_ne_zero this
  · rw [← smoothCliffordOpCC_witt, smoothCliffordOpCC_smoothConst,
      (complexEucGens (n + n)).witt_mul_hermIdem, coordOf_zero, smoothConst_zero]

/-- [BDeSLS13, Theorem 4] as printed fails for smooth functions, `n + 1 ≥ 2`. -/
theorem smoothDiracWeylC_not_conjugatePair_of_system'_printed (hn : 0 < n) :
    ¬ ∀ g₁ G₀ h₀ : cliffordSmoothFun (n + 1 + (n + 1)),
      (smoothDiracWeylC (n + 1 + (n + 1))).witt (Fin.last n) g₁ = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).witt (Fin.last n) G₀ = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).witt (Fin.last n) h₀ = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).hDiracDaggerTilde g₁ = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).hDiracDaggerTilde
          ((smoothDiracWeylC (n + 1 + (n + 1))).hDiracTilde g₁) +
        (smoothDiracWeylC (n + 1 + (n + 1))).dz (Fin.last n)
          ((smoothDiracWeylC (n + 1 + (n + 1))).dzc (Fin.last n) g₁) = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).dz (Fin.last n) G₀ =
        (smoothDiracWeylC (n + 1 + (n + 1))).hDiracTilde g₁ →
      (smoothDiracWeylC (n + 1 + (n + 1))).dz (Fin.last n) h₀ = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).hDiracTilde h₀ = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).hDiracDaggerTilde h₀ =
        -(smoothDiracWeylC (n + 1 + (n + 1))).dzc (Fin.last n) g₁ -
          (smoothDiracWeylC (n + 1 + (n + 1))).hDiracDaggerTilde G₀ →
      (smoothDiracWeylC (n + 1 + (n + 1))).hDiracTilde (G₀ + h₀) = 0 :=
  let h := smoothConst_hermIdem_vacuum (n := n + 1)
  (smoothDiracWeylC (n + 1 + (n + 1))).not_conjugatePair_of_system'_printed hn h.1 h.2.1 h.2.2

/-- [BDeSLS13, Theorem 9'] with its printed equation for `V` fails for smooth functions,
`n + 1 ≥ 2`. -/
theorem smoothDiracWeylC_not_potential_second_kind_printed (hn : 0 < n) :
    ¬ ∀ g₁ F₀ V : cliffordSmoothFun (n + 1 + (n + 1)),
      (smoothDiracWeylC (n + 1 + (n + 1))).witt (Fin.last n) g₁ = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).hDiracDaggerTilde g₁ = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).hDiracDaggerTilde
          ((smoothDiracWeylC (n + 1 + (n + 1))).hDiracTilde g₁) +
        (smoothDiracWeylC (n + 1 + (n + 1))).dz (Fin.last n)
          ((smoothDiracWeylC (n + 1 + (n + 1))).dzc (Fin.last n) g₁) = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).witt (Fin.last n) F₀ = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).hDiracDaggerTilde F₀ = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).dz (Fin.last n) F₀ = g₁ →
      (smoothDiracWeylC (n + 1 + (n + 1))).witt (Fin.last n) V = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).hDiracDaggerTilde V = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).dz (Fin.last n) V = 0 →
      (smoothDiracWeylC (n + 1 + (n + 1))).hDiracDaggerTilde
          ((smoothDiracWeylC (n + 1 + (n + 1))).hDiracTilde V) =
        (smoothDiracWeylC (n + 1 + (n + 1))).dzc (Fin.last n) g₁ -
          (smoothDiracWeylC (n + 1 + (n + 1))).hDiracDaggerTilde
            ((smoothDiracWeylC (n + 1 + (n + 1))).hDiracTilde F₀) →
      (smoothDiracWeylC (n + 1 + (n + 1))).hDiracDagger
        ((smoothDiracWeylC (n + 1 + (n + 1))).hDirac (F₀ + V)) = 0 :=
  let h := smoothConst_hermIdem_vacuum (n := n + 1)
  (smoothDiracWeylC (n + 1 + (n + 1))).not_potential_second_kind_printed hn h.1 h.2.1 h.2.2

end CliffordAnalysis

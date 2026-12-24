/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Literature.DeBieEtAl2011CliffordFourierClass

/-!
# [DBDS11], the open results

The results of [DBDS11] that `CliffordAnalysis/Literature/DeBieEtAl2011CliffordFourierClass.lean`
does not yet prove, stated as the paper states them and proved by `sorry`: the specification of
what is left. The setting is that file's. When a result here is proved, it moves to the
`Literature` file.

The paper recalls from its [10] (De Bie–Xu) that the kernel `K_±` of the Clifford–Fourier
transform `F_± = e^{iπm/4} e^{∓iπΓ/2} e^{iπ(Δ−|x|²)/4}` satisfies the system (1.1)/(2.6) and the
symmetry (2.9) in every dimension. The Literature file proves them in even dimension, where the
kernel is the finite Bessel sum (2.7)–(2.8) of [BDeSS10] (`equation_1_1`, `equation_2_6`,
`equation_2_9`). In odd dimension the library has the transform `F_±` on `L²`
(`evenCliffordFourierL2`, the spectral definition valid for every `m`) but not its integral
kernel. Missing: the integral kernel of the Clifford–Fourier transform in odd dimension — its
reduction to `m = 3` and the integral representation there ([10, Lemma 4.5, Theorem 5.3]), with
the polynomial bound that makes `F_±` an integral transform on `𝓢`.

This module is not part of the library: it lives in the `Open` library, outside the default build
target, and nothing imports it.
-/

@[expose] public section

noncomputable section

open MeasureTheory

open scoped ComplexConjugate

namespace CliffordAnalysis.DBDS11.Open

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- **[DBDS11, (1.1), (2.5), (2.9)], pp. 2, 5–6**, odd `m`, recalled from [10]: the
Clifford–Fourier transforms `F_±` are integral transforms with smooth kernels `K_±`,
`F_±[f](y) = (2π)^{−m/2} ∫ K_±(x, y) f(x) dV(x)` on `𝓢`, and `K_+` solves
`∂_y[K_+(x, y)] = (−I)^m K_+(x, −y)ᶜ x`, `[K_+(x, y)]∂_x = (−I)^m y K_+(x, −y)ᶜ`, with
`K_+(x, y) = K_−(x, −y)ᶜ`.

Proved for even `m` (`equation_1_1`, `equation_2_6`, `equation_2_9`). Missing: the integral
kernel of the Clifford–Fourier transform in odd dimension ([10, Lemma 4.5, Theorem 5.3]). -/
theorem equation_1_1_odd (hmo : Odd m) (hm : 3 ≤ m) :
    ∃ Kp Km : E × E → CliffordCoordVec m, ContDiff ℝ ⊤ Kp ∧ ContDiff ℝ ⊤ Km ∧
      (∀ f : CliffordSchwartz m, ∃ g : CliffordSchwartz m,
        evenCliffordFourierL2 (by omega) 1 (f.toLp 2) = g.toLp 2 ∧
          ∀ y, g y = cfClassTransform m Kp f y) ∧
      (∀ f : CliffordSchwartz m, ∃ g : CliffordSchwartz m,
        evenCliffordFourierL2 (by omega) (-1) (f.toLp 2) = g.toLp 2 ∧
          ∀ y, g y = cfClassTransform m Km f y) ∧
      (∀ x y : E,
        kernelDiracLeft Kp (x, y) = ((-Complex.I) ^ m) •
          cliffordCoordMul (cliffordCoordConj (Kp (x, -y))) (cliffordC m (euclideanVec x)) ∧
        kernelDiracRight Kp (x, y) = ((-Complex.I) ^ m) •
          cliffordCoordMul (cliffordC m (euclideanVec y)) (cliffordCoordConj (Kp (x, -y)))) ∧
      ∀ x y : E, Kp (x, y) = cliffordCoordConj (Km (x, -y)) := by
  sorry

end CliffordAnalysis.DBDS11.Open

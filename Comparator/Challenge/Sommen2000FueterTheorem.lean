/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Axial.FueterSceHolomorphic

/-!
# The comparator challenge: [Som00]

Generated from `CliffordAnalysis/Literature/Sommen2000FueterTheorem.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open ComplexConjugate

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.Som00

/-- **[Som00, Theorem 1], p. 900**: for odd `m`, `f(x₀ + x)` holomorphic and `Pₖ` spherical
monogenic of degree `k`, `Δ^{k+(m−1)/2} [f(x₀ + x) Pₖ(x)]` is left monogenic. -/
theorem theorem_1 {m : ℕ} (hm : Odd m) {k : ℕ} {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z))
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[k + (m - 1) / 2]
      (smoothAxialMul m (holA f) (holB f) (cliffordPolynomialRealize m P)))
      (axialDomain m (holDomain D)) := sorry

end CliffordAnalysis.Comparator.Som00

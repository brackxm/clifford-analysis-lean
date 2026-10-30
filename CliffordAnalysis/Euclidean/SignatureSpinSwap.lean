/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Algebra.CliffordSpinSwap
public import CliffordAnalysis.Euclidean.SignatureEven

/-!
# `Spin(p, q) ≅ Spin(q, p)`

[DSS92, I.1.10.2, p. 73]: "although in general `Pin(p, q)` and `Pin(q, p)` are not identical,
`Spin(p, q)` and `Spin(q, p)` are isomorphic", since `ℝ⁺_{p,q} ≅ ℝ⁺_{q,p}`.

* `sigSpinSwapEquiv`: **`Spin(p, q) ≃* Spin(q, p)`**, the restriction of
  `ℝ⁺_{p,q} ≅ ℝ⁺(−Q_{p,q}) ≅ ℝ⁺_{q,p}` (mathlib's `evenToNeg`, then the isometry
  `−ℝ^{p,q} ≅ ℝ^{q,p}`, `sigNegIsometryEquivNeg`);
* `coe_sigSpinSwapEquiv`: its value.

Source pin: [DSS92, I.1.10.2, p. 73].

## Deviations from the source

`Spin(p, q)` is `spinSigned` (`Algebra/CliffordSpinSigned.lean`); the isomorphism is that of the
source, restricted to `Spin` through `spinSignedEquivNeg` and `spinSignedEquivOfIsometry`.

See the reference key in `references.md`.
-/

@[expose] public section

open CliffordAlgebra

namespace CliffordAnalysis

/-- **`Spin(p, q) ≃* Spin(q, p)`** [DSS92, I.1.10.2, p. 73]. -/
noncomputable def sigSpinSwapEquiv (p q : ℕ) :
    spinSigned (sigQuadraticForm p q) ≃* spinSigned (sigQuadraticForm q p) :=
  (spinSignedEquivNeg (-sigQuadraticForm p q) rfl (neg_neg _).symm).trans
    (spinSignedEquivOfIsometry (sigNegIsometryEquivNeg p q))

theorem coe_sigSpinSwapEquiv (p q : ℕ) (x : spinSigned (sigQuadraticForm p q)) :
    (((sigSpinSwapEquiv p q x : spinSigned (sigQuadraticForm q p)) :
      (SigCliffordAlgebra q p)ˣ) : SigCliffordAlgebra q p) =
      equivOfIsometry (sigNegIsometryEquivNeg p q)
        ((evenToNeg (sigQuadraticForm p q) (-sigQuadraticForm p q) rfl
          ⟨_, mem_even_of_mem_spinSigned x.2⟩ : even (-sigQuadraticForm p q)) :
          CliffordAlgebra (-sigQuadraticForm p q)) :=
  rfl

end CliffordAnalysis

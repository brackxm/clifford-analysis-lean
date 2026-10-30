/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SignatureMatrix
public import CliffordAnalysis.Euclidean.Ideals
public import CliffordAnalysis.Euclidean.SignatureEven
public import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# `ℝ_{p,q}` is simple for `p + q` even

[DSS92, I.1.9.1 (1), p. 68]: for `n = p + q` even, `ℝ_{p,q}` is simple.  The library proves it for
`Cl_{0,n}` (`isSimpleRing_of_even`); here every signature follows by the isomorphisms of
`Euclidean/SignatureClifford.lean` and `Euclidean/SignatureMatrix.lean`:

* `isSimpleRing_sigCliffordAlgebra_of_even` — **`ℝ_{p,q}` is simple for `p + q` even**, by
  induction: `ℝ_{p+1,q+1} ≅ ℝ_{p,q}(2)` (`sigOneOneMatrixTensorEquiv`), `ℝ_{p+8,0} ≅ ℝ_{p,0}(16)`
  (`sigPeriodicityEquivLeft`), and the bases `ℝ_{0,q} ≅ Cl_{0,q}`, `ℝ_{2,0} ≅ ℝ(2)`,
  `ℝ_{4,0} ≅ ℝ_{0,4}`, `ℝ_{6,0} ≅ ℝ_{2,0} ⊗ ℝ_{0,4} ≅ ℝ_{0,4}(2)`; a matrix algebra over a simple
  ring is simple (mathlib's `IsSimpleRing.matrix`).
* `isSimpleRing_even_sigQuadraticForm_of_odd` — **`ℝ⁺_{p,q}` is simple for `p + q` odd** [I.1.9.2
  (1), p. 68], through `ℝ⁺_{p,q+1} ≅ ℝ_{p,q}` and `ℝ⁺_{p+1,0} ≅ ℝ_{0,p}`
  (`Euclidean/SignatureEven.lean`).

## Deviations from the source

The source reads simplicity off the trivial centre; here it is transported from `Cl_{0,q}` along the
classification isomorphisms.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-- `ℝ_{0,q}` is simple for `q` even. -/
theorem isSimpleRing_sigCliffordAlgebra_zero_left {q : ℕ} (hq : Even q) :
    IsSimpleRing (SigCliffordAlgebra 0 q) :=
  IsSimpleRing.of_ringEquiv (sigZeroEquivEuclidean q).symm.toRingEquiv (isSimpleRing_of_even hq)

/-- `ℝ_{p,0}` is simple for `p` even. -/
theorem isSimpleRing_sigCliffordAlgebra_zero_right :
    ∀ p : ℕ, Even p → IsSimpleRing (SigCliffordAlgebra p 0)
  | 0, _ => isSimpleRing_sigCliffordAlgebra_zero_left (q := 0) (by decide)
  | 1, h => absurd h (by decide)
  | 2, _ => IsSimpleRing.of_ringEquiv sigTwoZeroMatrixEquiv.symm.toRingEquiv inferInstance
  | 3, h => absurd h (by decide)
  | 4, _ => IsSimpleRing.of_ringEquiv sigFourZeroEquivZeroFour.symm.toRingEquiv
      (isSimpleRing_sigCliffordAlgebra_zero_left (q := 4) (by decide))
  | 5, h => absurd h (by decide)
  | 6, _ =>
      haveI := isSimpleRing_sigCliffordAlgebra_zero_left (q := 4) (by decide)
      IsSimpleRing.of_ringEquiv
        ((sigCliffordCongr (by norm_num : 6 = 2 + 4) rfl).trans ((sigTwoZeroTensorEquiv 0 4).trans
          ((Algebra.TensorProduct.congr sigTwoZeroMatrixEquiv AlgEquiv.refl).trans
            (matrixTwoTensorLeftEquiv _)))).symm.toRingEquiv inferInstance
  | 7, h => absurd h (by decide)
  | p + 8, h =>
      haveI := isSimpleRing_sigCliffordAlgebra_zero_right p (by
        rw [Nat.even_add] at h; exact h.2 (by decide))
      IsSimpleRing.of_ringEquiv
        ((sigCliffordCongr (add_comm p 8) rfl).trans (sigPeriodicityEquivLeft p 0)).symm.toRingEquiv
        inferInstance

/-- **`ℝ_{p,q}` is simple for `p + q` even** [DSS92, I.1.9.1 (1), p. 68]. -/
theorem isSimpleRing_sigCliffordAlgebra_of_even :
    ∀ p q : ℕ, Even (p + q) → IsSimpleRing (SigCliffordAlgebra p q)
  | 0, q, h => isSimpleRing_sigCliffordAlgebra_zero_left (by simpa using h)
  | p + 1, 0, h => isSimpleRing_sigCliffordAlgebra_zero_right (p + 1) h
  | p + 1, q + 1, h =>
      haveI := isSimpleRing_sigCliffordAlgebra_of_even p q (by
        rw [show p + 1 + (q + 1) = p + q + 2 by ring, Nat.even_add] at h
        exact h.2 (by decide))
      IsSimpleRing.of_ringEquiv
        ((sigCliffordCongr (add_comm p 1) (add_comm q 1)).trans
          (sigOneOneMatrixTensorEquiv p q)).symm.toRingEquiv inferInstance

/-- **`ℝ⁺_{p,q}` is simple for `p + q` odd** [DSS92, I.1.9.2 (1), p. 68], through
`ℝ⁺_{p,q+1} ≅ ℝ_{p,q}` and `ℝ⁺_{p+1,0} ≅ ℝ_{0,p}` (`sigEvenEquiv`, `sigEvenEquivSwap`). -/
theorem isSimpleRing_even_sigQuadraticForm_of_odd :
    ∀ p q : ℕ, Odd (p + q) → IsSimpleRing (CliffordAlgebra.even (sigQuadraticForm p q))
  | p, q + 1, h =>
      haveI := isSimpleRing_sigCliffordAlgebra_of_even p q (by
        rw [← add_assoc, Nat.odd_add_one] at h; exact Nat.not_odd_iff_even.mp h)
      IsSimpleRing.of_ringEquiv (sigEvenEquiv p q).toRingEquiv inferInstance
  | 0, 0, h => absurd h (by decide)
  | p + 1, 0, h =>
      haveI := isSimpleRing_sigCliffordAlgebra_of_even 0 p (by
        rw [add_zero, Nat.odd_add_one] at h; simpa using Nat.not_odd_iff_even.mp h)
      IsSimpleRing.of_ringEquiv (sigEvenEquivSwap p 0).toRingEquiv inferInstance

end CliffordAnalysis

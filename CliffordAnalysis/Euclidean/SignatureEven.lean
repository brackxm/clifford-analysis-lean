/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SignatureClifford
public import CliffordAnalysis.Euclidean.Centre

/-!
# The even subalgebra of `ℝ_{p,q}`

[DSS92, I.1.7.2, Theorem, p. 63]: `ℝ⁺_{p,q} ≅ ℝ_{p,q−1}` for `q ≥ 1` and `ℝ⁺_{p,q} ≅ ℝ_{q,p−1}` for
`p ≥ 1`.  The library has the case `p = 0` (`euclideanEvenEquiv`); here every signature:

* `evenEquivOfIsometry` — an isometry carries the even subalgebra onto the even subalgebra.
* `sigEvenIsometry`, `sigEvenEquiv` — **`ℝ_{p,q} ≅ ℝ⁺_{p,q+1}`**, through mathlib's
  `CliffordAlgebra.equivEven`, `ℝ^{p,q} ⊕ (ℝ, −r²) ≅ ℝ^{p,q+1}`.
* `sigNegIsometryEquivNeg`, `sigEvenEquivSwap` — **`ℝ_{q,p} ≅ ℝ⁺_{p+1,q}`**: the even subalgebras of
  `C(Q)` and `C(−Q)` agree (`CliffordAlgebra.evenEquivEvenNeg`) and `−ℝ^{p+1,q} ≅ ℝ^{q,p+1}`.

## Deviations from the source

The source maps `e_l ↦ f_l = e_j e_l` for a fixed generator `e_j` with `e_j² = ∓1`; here the
generator is the first one of the negative (resp. the positive) block, through mathlib's
`equivEven`, which sends `v ↦ e₀ v` with `e₀² = −1`, and the indices are shifted to `q + 1`,
`p + 1` instead of the source's `q − 1`, `p − 1`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra

namespace CliffordAnalysis

/-- **An isometry carries the even subalgebra onto the even subalgebra.** -/
def evenEquivOfIsometry {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℝ M₁] [AddCommGroup M₂]
    [Module ℝ M₂] {Q₁ : QuadraticForm ℝ M₁} {Q₂ : QuadraticForm ℝ M₂}
    (e : Q₁.IsometryEquiv Q₂) : CliffordAlgebra.even Q₁ ≃ₐ[ℝ] CliffordAlgebra.even Q₂ :=
  ((equivOfIsometry e).subalgebraMap _).trans
    (Subalgebra.equivOfEq _ _ (Subalgebra.toSubmodule_injective (by
      rw [Subalgebra.map_toSubmodule, even_toSubmodule, even_toSubmodule]
      exact evenOdd_map_equivOfIsometry _ 0)))

/-- `ℝ^{p,q} ⊕ (ℝ, −r²) ≅ ℝ^{p,q+1}`, `(x, y, r) ↦ (x, (r, y))`. -/
def sigEvenIsometry (p q : ℕ) :
    (EquivEven.Q' (sigQuadraticForm p q)).IsometryEquiv (sigQuadraticForm p (q + 1)) where
  toLinearEquiv := (LinearEquiv.prodAssoc ℝ _ _ _).trans
    ((LinearEquiv.refl ℝ (Fin p → ℝ)).prodCongr ((LinearEquiv.prodComm ℝ (Fin q → ℝ) ℝ).trans
      (Fin.consLinearEquiv ℝ fun _ : Fin (q + 1) => ℝ)))
  map_app' v := by
    obtain ⟨⟨x, y⟩, r⟩ := v
    change sigQuadraticForm p (q + 1) (x, Fin.cons r y) = EquivEven.Q' _ ((x, y), r)
    rw [EquivEven.Q'_apply, sigQuadraticForm_apply, sigQuadraticForm_apply, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring

/-- **`ℝ_{p,q} ≅ ℝ⁺_{p,q+1}`** [DSS92, I.1.7.2, Theorem, p. 63]. -/
def sigEvenEquiv (p q : ℕ) :
    SigCliffordAlgebra p q ≃ₐ[ℝ] CliffordAlgebra.even (sigQuadraticForm p (q + 1)) :=
  (equivEven (sigQuadraticForm p q)).trans (evenEquivOfIsometry (sigEvenIsometry p q))

/-- `−ℝ^{p,q} ≅ ℝ^{q,p}`, the negation written `−Q`. -/
def sigNegIsometryEquivNeg (p q : ℕ) :
    (-sigQuadraticForm p q).IsometryEquiv (sigQuadraticForm q p) :=
  (show -sigQuadraticForm p q = (-1 : ℝ) • sigQuadraticForm p q by ext v; simp) ▸
    sigNegIsometryEquiv p q

/-- **`ℝ_{q,p} ≅ ℝ⁺_{p+1,q}`** [DSS92, I.1.7.2, Theorem, p. 63]. -/
def sigEvenEquivSwap (p q : ℕ) :
    SigCliffordAlgebra q p ≃ₐ[ℝ] CliffordAlgebra.even (sigQuadraticForm (p + 1) q) :=
  (sigEvenEquiv q p).trans ((evenEquivOfIsometry (sigNegIsometryEquivNeg (p + 1) q)).symm.trans
    (evenEquivEvenNeg (sigQuadraticForm (p + 1) q)).symm)

end CliffordAnalysis

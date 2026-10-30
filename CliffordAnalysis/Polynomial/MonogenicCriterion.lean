/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.OperatorRelations

/-!
# `Δ(X f) = X Δf + 2 D f`, and monogenic ⇔ harmonic together with `X f`

[DSS92, II.0.2.5, eq. (0.24), p. 155] records, for `f ∈ C²(Ω; V)`,

`Δ(x f) = 2 ∂ₓ f + x Δ f`,  so  `∂ₓ f = 0 ⟺ Δ f = 0 and Δ(x f) = 0`,

and uses exactly this to prove that the inversion `I f(x) = (x/|x|^{m+1}) f(x/|x|²)` preserves
monogenicity: monogenicity is reduced to two applications of the Kelvin transform of the
*Laplacian*.  This file proves the identity and the criterion on polynomials, where both are
algebra over the operator relations the library already has.

The identity needs nothing but `D² = −Δ`, the anticommutator `DX + XD = −2E − n`, and the
commutator `[E, D] = −D`: the Euler terms cancel and the `n f` terms cancel, leaving
`2 D f`.  It is the first consumer of `Polynomial/OperatorRelations.lean`, which
`docs/plan.md` §5 records as once advertised as a foundation and used by nothing.

The smooth-level statement, which is the source's, is `Smooth/Position.lean`, through its
product rule for `x f`; the inversion, which the source reaches through this criterion and the
Kelvin transform, is proved directly in `Smooth/Inversion.lean`.  See `docs/decisions.md` D5.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-- **`Δ(X f) = X Δ f + 2 D f`** ([DSS92, II.0.2.5, eq. (0.24), p. 155], on polynomials). -/
theorem polynomialLaplacian_polynomialPosition {n : ℕ} (f : CliffordPolynomial n) :
    polynomialLaplacian (polynomialPosition f) =
      polynomialPosition (polynomialLaplacian f) + (2 : ℕ) • polynomialDirac f := by
  have hsq : ∀ g : CliffordPolynomial n,
      polynomialLaplacian g = -polynomialDirac (polynomialDirac g) := fun g => by
    rw [polynomialDirac_sq, neg_neg]
  have hanti := polynomialDirac_polynomialPosition_anticomm f
  have hantiD := polynomialDirac_polynomialPosition_anticomm (polynomialDirac f)
  have hcomm := polynomialEuler_dirac_commutator f
  -- `D(X f) = −X(D f) − 2 E f − n f`, and the same one derivative further in
  have h1 : polynomialDirac (polynomialPosition f) =
      -polynomialPosition (polynomialDirac f) - (2 : ℕ) • polynomialEuler f - n • f :=
    by rw [eq_sub_of_add_eq hanti]; abel
  have h2 : polynomialDirac (polynomialPosition (polynomialDirac f)) =
      -polynomialPosition (polynomialDirac (polynomialDirac f)) -
        (2 : ℕ) • polynomialEuler (polynomialDirac f) - n • polynomialDirac f :=
    by rw [eq_sub_of_add_eq hantiD]; abel
  rw [hsq, hsq, h1]
  rw [show polynomialDirac
        (-polynomialPosition (polynomialDirac f) - (2 : ℕ) • polynomialEuler f - n • f) =
      -polynomialDirac (polynomialPosition (polynomialDirac f)) -
        (2 : ℕ) • polynomialDirac (polynomialEuler f) - n • polynomialDirac f by
    simp only [← polynomialDiracLinearMap_apply, map_sub, map_neg, map_nsmul]]
  have hpn : ∀ g : CliffordPolynomial n, polynomialPosition (-g) = -polynomialPosition g :=
    fun g => map_neg (polynomialPositionLinearMap (n := n)) g
  have hDE : polynomialDirac (polynomialEuler f) =
      polynomialEuler (polynomialDirac f) + polynomialDirac f := by
    rw [sub_eq_iff_eq_add] at hcomm
    rw [hcomm]
    abel
  rw [h2, hpn, hDE]
  abel

/-- **The source's criterion** ([DSS92, II.0.2.5, eq. (0.24), p. 155]): a polynomial is
monogenic exactly when it and `X f` are both harmonic. -/
theorem polynomialMonogenic_iff_harmonic_and_position {n : ℕ} (f : CliffordPolynomial n) :
    PolynomialMonogenic f ↔
      PolynomialHarmonic f ∧ PolynomialHarmonic (polynomialPosition f) := by
  constructor
  · intro hf
    refine ⟨hf.polynomialHarmonic, ?_⟩
    unfold PolynomialHarmonic
    rw [polynomialLaplacian_polynomialPosition, hf.polynomialHarmonic]
    show polynomialPosition 0 + (2 : ℕ) • polynomialDirac f = 0
    rw [hf]
    simp [polynomialPosition]
  · rintro ⟨hΔ, hΔX⟩
    have h := polynomialLaplacian_polynomialPosition f
    rw [hΔX, hΔ] at h
    have h2 : (2 : ℕ) • polynomialDirac f = 0 := by
      have hz : polynomialPosition (0 : CliffordPolynomial n) = 0 := map_zero _
      rw [hz, zero_add] at h
      exact h.symm
    have : (2 : ℝ) • polynomialDirac f = 0 := by
      rw [← Nat.cast_smul_eq_nsmul ℝ] at h2
      simpa using h2
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero

end CliffordAnalysis

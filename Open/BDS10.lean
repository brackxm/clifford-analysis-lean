/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.FischerDirectSum
public import CliffordAnalysis.Polynomial.HomogeneousDimension
public import CliffordAnalysis.Scalar.FischerDirectSum
public import CliffordAnalysis.Spherical.InvariantPolynomial
public import CliffordAnalysis.Spherical.MonogenicEquivariant

/-!
# [BDS10], the open results

The Euclidean results of [BDS10] that `CliffordAnalysis/Literature/BDS10.lean` does not yet state,
stated as the paper states them and proved by `sorry`: the specification of what is left.  The
setting is that file's: real polynomials on `ℝ^m` (`MvPolynomial (Fin m) ℝ`) for the paper's
complex-valued ones, `Cl_{0,m}`-valued ones (`CliffordPolynomial m`) for its spinor-valued ones, so
that the counts carry `2^m`; the library's `n` is the paper's `m`.  `O(m)` acts by `P ↦ P ∘ A`
(`scalarLinearSubst (orthogonalMatrix A)`).  Pages are those of the author's version read.  When a
result here is proved, it moves to the `Literature` file (decision D24).

This module is not part of the library: it lives in the `Open` library, outside the default build
target, and nothing imports it.

Not stated here, because the library cannot yet express them in the paper's terms: the
irreducibility and inequivalence of the `Pin(m)`-modules `Xᵖ M_k(ℝ^m; S)` in (6) and
`H_k(ℝ^m; S) = H_k(ℝ^m; ℂ) ⊗ S` in (7), which need spinor-valued polynomials `P(ℝ^m; S)` with the
`L`-action of `Pin(m)` (the library's `Cl_{0,m}`-valued `M_k` is reducible for `m ≡ 0, 3 (mod 4)`);
the `Pin(m)`-invariants of §4, which need `End(S)`-valued polynomials (read in `Cl_{0,m}`, a unit
vector sends `1` to `−1`, `Spherical/InvariantPolynomial.lean`; the `Spin(m)` form is proved); the
`Pin(E)` form of §2's `[∂, L(s)] = 0`, which needs an action of `Pin(m)` on polynomials; and the
Hermitean results — the bidegree splitting `H_k = ⨁ H_{a,k−a}` and (5) of §3, the
`Pin_J(2n)`-invariants and (8) of §5, §6 with (9)–(12), Lemmas 1–3, Propositions 1–2 and Theorem 1,
and the Hermitean counts and (13) of §7 — which need the Witt basis, the variables `zⱼ, zⱼᶜ` and
bidegrees, the Hermitean Dirac operators `∂_z, ∂_z†`, the homogeneous parts `S^{(v)}` of spinor
space and `Pin_J(2n)`, none of which the library defines.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace CliffordAnalysis.BDS10.Open

/-- **[BDS10, (4)], p. 7**, the irreducibility: every `O(m)`-invariant subspace of `H_k(ℝ^m)` is
`0` or `H_k(ℝ^m)`; read for real-valued polynomials. -/
theorem equation_4_irreducible {n k : ℕ} (V : Submodule ℝ (MvPolynomial (Fin n) ℝ))
    (hV : V ≤ scalarHarmonicSubmodule n k)
    (hA : ∀ (A : Matrix.orthogonalGroup (Fin n) ℝ) p, p ∈ V →
      scalarLinearSubst (orthogonalMatrix A) p ∈ V) :
    V = ⊥ ∨ V = scalarHarmonicSubmodule n k :=
  sorry

/-- **[BDS10, (4)], p. 7**, the inequivalence: for `k ≠ l`, a linear map `H_k(ℝ^m) → H_l(ℝ^m)`
commuting with `O(m)` is zero; read for real-valued polynomials. -/
theorem equation_4_inequivalent {n k l : ℕ} (hkl : k ≠ l)
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ)
    (hT : ∀ p ∈ scalarHarmonicSubmodule n k, T p ∈ scalarHarmonicSubmodule n l)
    (hA : ∀ (A : Matrix.orthogonalGroup (Fin n) ℝ) p, p ∈ scalarHarmonicSubmodule n k →
      T (scalarLinearSubst (orthogonalMatrix A) p) = scalarLinearSubst (orthogonalMatrix A) (T p)) :
    ∀ p ∈ scalarHarmonicSubmodule n k, T p = 0 :=
  sorry

/-- **[BDS10, §3], p. 7**: for `n ≥ 1`, the polynomials on `ℝ^{2n}` invariant under
`O_J(2n) = {G ∈ O(2n) : GJ = JG} ≅ U(n)`, `J = [[0, 1ₙ], [−1ₙ, 0]]`, have the basis
`1, r², r⁴, …`; read for real-valued polynomials. -/
theorem section_3_unitary_invariant {n : ℕ} (hn : 1 ≤ n) (p : MvPolynomial (Fin (2 * n)) ℝ) :
    (∀ A : Matrix.orthogonalGroup (Fin (2 * n)) ℝ,
        (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) *
            Matrix.of (fun i j : Fin (2 * n) =>
              if (j : ℕ) = i + n then (1 : ℝ) else if (i : ℕ) = j + n then -1 else 0) =
          Matrix.of (fun i j : Fin (2 * n) =>
              if (j : ℕ) = i + n then (1 : ℝ) else if (i : ℕ) = j + n then -1 else 0) *
            (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) →
        scalarLinearSubst (orthogonalMatrix A) p = p) ↔
      ∃ (N : ℕ) (c : ℕ → ℝ), p = ∑ j ∈ Finset.range N, C (c j) * normSqPolynomial (2 * n) ^ j :=
  sorry

/-- **[BDS10, §7], p. 18**, the second closed form: for `m ≥ 1` and `k ≥ 2`,
`h_k = 2^m (m + 2k − 2)/(m + k − 2) C(m + k − 2, k)` (the paper's
`2ⁿ (2n + 2k − 2)/(2n + k − 2) C(2n + k − 2, k)` on `ℝ^{2n}`). -/
theorem dim_H_closedForm_quotient {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) :
    (Module.finrank ℝ (HomogeneousHarmonicPolynomial n k) : ℝ) =
      2 ^ n * (((n + 2 * k - 2 : ℕ) : ℝ) / ((n + k - 2 : ℕ) : ℝ)) * ((n + k - 2).choose k : ℝ) :=
  sorry

end CliffordAnalysis.BDS10.Open

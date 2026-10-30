/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.Signum

/-!
# [Bra19], the open results

The results of [Bra19] that `CliffordAnalysis/Literature/Bra19.lean` does not yet state, stated as
the preprint states them and proved by `sorry`: the specification of what is left.  The setting is
that file's: `ℝ^m` is `EuclideanPoint m`, `x = rω`, `r = |x|`, `ω ∈ S^{m−1}`
(`Metric.sphere 0 1`), test functions are smooth with compact support.  A test function
`φ(r, ω) ∈ D(ℝ × S^{m−1})` is read as a smooth function on `ℝ × ℝ^m` taken on `ℝ × S^{m−1}`, every
smooth function on `ℝ × S^{m−1}` extending to one, and its support is bounded in `r`; the
polynomial `{∂_rⁿφ(r, ω)}|_{r=0}` in `(ω₁, …, ω_m)` is a real `MvPolynomial (Fin m) ℝ` evaluated at
`ω`.  When a result here is proved, it moves to the `Literature` file (decision D24).

This module is not part of the library: it lives in the `Open` library, outside the default build
target, and nothing imports it.

Not stated here, because the library cannot yet express them in the preprint's terms: the spherical
representations `T(r, ω) ∈ D′(ℝ × S^{m−1})` and the restrictions `T̃ ∈ V′`, `Ũ ∈ W′` of §§1 and 3,
with (1), (3)–(5), which need distributions on `ℝ × S^{m−1}` and the topologies of `V` and `W`;
and §§4–8, Definitions 1–12, Propositions 2–4, Examples 2–5, Remarks 1–12 and (9)–(13), which need
the radial and angular derivatives `ω∂_r T`, `(1/r)∂_ω T`, the products `rT`, `ωT` and the classes
of distributions modulo multiples of `δ` obtained by division by `x`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis.Bra19.Open

/-- **[Bra19, Lemma 1], p. 2**, the direction from `V` to `D(ℝ^m)`, after Helgason: every
`φ(r, ω) ∈ D(ℝ × S^{m−1})` that is even, `φ(−r, −ω) = φ(r, ω)`, and has
`{∂_rⁿφ(r, ω)}|_{r=0}` a homogeneous polynomial of degree `n` in `(ω₁, …, ω_m)` for every
`n ∈ ℕ` is `φ̃(r, ω) = φ(rω)` for a test function `φ(x) ∈ D(ℝ^m)`. -/
theorem lemma_1 {m : ℕ} {ψ : ℝ × EuclideanPoint m → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hsupp : ∃ R : ℝ, ∀ (r : ℝ) (ω : EuclideanPoint m), ω ∈ Metric.sphere 0 1 → R < |r| →
      ψ (r, ω) = 0)
    (heven : ∀ (r : ℝ) (ω : EuclideanPoint m), ω ∈ Metric.sphere 0 1 → ψ (-r, -ω) = ψ (r, ω))
    (hhom : ∀ n : ℕ, ∃ P : MvPolynomial (Fin m) ℝ, P.IsHomogeneous n ∧
      ∀ ω ∈ Metric.sphere (0 : EuclideanPoint m) 1,
        iteratedDeriv n (fun r : ℝ => ψ (r, ω)) 0 = MvPolynomial.eval ω P) :
    ∃ φ : EuclideanPoint m → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧
      ∀ (r : ℝ) (ω : EuclideanPoint m), ω ∈ Metric.sphere 0 1 → φ (r • ω) = ψ (r, ω) :=
  sorry

end CliffordAnalysis.Bra19.Open

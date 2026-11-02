/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.PolarTestFunction
public import CliffordAnalysis.Distribution.Signum
public import CliffordAnalysis.Spherical.Restriction

/-!
# The converse of [Bra19, Lemma 1]

[Bra19, Lemma 1, p. 2], the direction from `V` to `D(ℝ^m)`, which the preprint takes from
Helgason: a smooth `φ(r, ω)` on `ℝ × ℝ^m` whose support is bounded in `r` on the unit sphere, even,
`φ(−r, −ω) = φ(r, ω)`, and with `{∂_rⁿφ(r, ω)}|_{r=0}` a homogeneous polynomial of degree `n` in
`(ω₁, …, ω_m)` on the sphere, is `φ(rω)` for a test function `φ ∈ D(ℝ^m)`
(`exists_contDiff_hasCompactSupport_smul_eq_of_isHomogeneous`). The sphere is the Euclidean one,
`|ω| = 1` (`euclideanNorm`); the direction from `D(ℝ^m)` to `V` is `sphericalTest_even` and
`exists_isHomogeneous_iteratedDeriv_sphericalTest` (`Distribution/Signum.lean`).

## The argument

Through the isometry `ℝ^m ≅ EuclideanSpace ℝ (Fin m)` this is
`exists_contDiff_hasCompactSupport_smul_eq` (`Analysis/PolarTestFunction.lean`), with
`Qₙ(v) = Pₙ(v)`, smooth (`contDiff_eval_mvPolynomial'`) and homogeneous
(`mvPolynomial_eval_smul_of_isHomogeneous`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace CliffordAnalysis

variable {m : ℕ}

/-- A real polynomial is a smooth function. -/
theorem contDiff_eval_mvPolynomial' (P : MvPolynomial (Fin m) ℝ) :
    ContDiff ℝ ∞ fun x : EuclideanPoint m => MvPolynomial.eval x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    have hi : ContDiff ℝ ∞ fun x : EuclideanPoint m => x i := contDiff_apply ℝ (fun _ => ℝ) i
    simpa using hp.mul hi

/-- **[Bra19, Lemma 1], the direction from `V` to `D(ℝ^m)`** (after Helgason): `ψ(r, ω)` smooth on
`ℝ × ℝ^m`, vanishing for large `|r|` on the Euclidean unit sphere, even, with `∂_rⁿψ(0, ω)` a
homogeneous polynomial of degree `n` on the sphere, is `ψ(r, ω) = φ(rω)` for a test function `φ`. -/
theorem exists_contDiff_hasCompactSupport_smul_eq_of_isHomogeneous {ψ : ℝ × EuclideanPoint m → ℝ}
    (hψ : ContDiff ℝ ∞ ψ)
    (hsupp : ∃ R : ℝ, ∀ (r : ℝ) (w : EuclideanPoint m), euclideanNorm w = 1 → R < |r| →
      ψ (r, w) = 0)
    (heven : ∀ (r : ℝ) (w : EuclideanPoint m), euclideanNorm w = 1 → ψ (-r, -w) = ψ (r, w))
    (hhom : ∀ n : ℕ, ∃ P : MvPolynomial (Fin m) ℝ, P.IsHomogeneous n ∧
      ∀ w : EuclideanPoint m, euclideanNorm w = 1 →
        iteratedDeriv n (fun r : ℝ => ψ (r, w)) 0 = MvPolynomial.eval w P) :
    ∃ φ : EuclideanPoint m → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∀ (r : ℝ) (w : EuclideanPoint m), euclideanNorm w = 1 → φ (r • w) = ψ (r, w) := by
  set e := euclideanSpaceEquiv m with he
  set ψ' : ℝ × EuclideanSpace ℝ (Fin m) → ℝ := fun q => ψ (q.1, e q.2) with hψ'
  have hψ's : ContDiff ℝ ∞ ψ' := hψ.comp (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd))
  have hnorm : ∀ v, euclideanNorm (e v) = ‖v‖ := euclideanNorm_euclideanSpaceEquiv
  obtain ⟨φ', hφ's, hφ'c, hφ'e⟩ := exists_contDiff_hasCompactSupport_smul_eq hψ's
    (by
      obtain ⟨R, hR⟩ := hsupp
      exact ⟨R, fun r v hv hr => hR r (e v) (by rw [hnorm, hv]) hr⟩)
    (fun r v hv => by
      simp only [hψ', map_neg]
      exact heven r (e v) (by rw [hnorm, hv]))
    (fun n => by
      obtain ⟨P, hP, hPd⟩ := hhom n
      refine ⟨fun v => MvPolynomial.eval (e v) P, (contDiff_eval_mvPolynomial' P).comp e.contDiff,
        fun c v => ?_, fun v hv => hPd (e v) (by rw [hnorm, hv])⟩
      simp only [map_smul]
      exact mvPolynomial_eval_smul_of_isHomogeneous hP c (e v))
  refine ⟨φ' ∘ e.symm, hφ's.comp e.symm.contDiff, hφ'c.comp_homeomorph e.symm.toHomeomorph,
    fun r w hw => ?_⟩
  have hw' : ‖e.symm w‖ = 1 := by rw [← hnorm, ContinuousLinearEquiv.apply_symm_apply, hw]
  simp only [Function.comp_apply, map_smul]
  rw [hφ'e r (e.symm w) hw', hψ']
  simp

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianSphereL2
public import CliffordAnalysis.Spherical.Moments

/-!
# The bihomogeneous harmonics on `ℂⁿ` are orthogonal in `L²` of the sphere

[BDeSL15, §3]: for the surface measure `σ` of `S^{2n−1} ⊂ ℂⁿ = ℝ^{2n}`, the harmonics of
different bidegrees are orthogonal, and so are the Gel'fand–Tsetlin polynomials `h_μ` of different
patterns. The pairing, the circle action and the Fubini step are Clifford-free
(`ClassicalAnalysis/DiracWeyl/HermitianSphereL2.lean`); the theorems are here for the
orthogonality of spherical harmonics of different degrees (`Spherical/Orthogonality.lean`).

* `hzSphereInner_eq_zero_of_ne` — **harmonics of different bidegrees are orthogonal**: by the
  circle action `z ↦ e^{iθ} z` when `a − b ≠ c − d`, by the orthogonality of spherical harmonics
  of different degrees when `a + b ≠ c + d`;
* `hzSphereInner_gtB_eq_zero` — **the Gel'fand–Tsetlin polynomials of different patterns are
  orthogonal** [BDeSL15, Proposition 1], by induction on `n`: the Gaussian integral splits over
  `ℂ × ℂ^{n−1}` (Fubini), and in `z̲` it is a radial weight against `h_{μ̲} h̄_{μ̲'}`, whose sphere
  integral vanishes by the bidegrees or by induction.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory MvPolynomial Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- **Harmonics of different bidegrees are orthogonal on the sphere.** -/
theorem hzSphereInner_eq_zero_of_ne {a b c d : ℕ} {P Q : HZPoly n} (hP : P ∈ hzHarm n a b)
    (hQ : Q ∈ hzHarm n c d) (h : ¬(a = c ∧ b = d)) : hzSphereInner P Q = 0 := by
  by_cases hk : (a : ℤ) - b = (c : ℤ) - d
  · -- different total degrees
    have hdeg : a + b ≠ c + d := fun h' => h ⟨by omega, by omega⟩
    have hPr := hzReal_mem_harmonicSubmodule hP
    have hQr := hzReal_mem_harmonicSubmodule hQ
    rw [hzSphereInner_eq,
      integral_scalarSphereRestrict_mul_eq_zero_of_ne (polyRe_mem_harmonicSubmodule hPr)
        (polyRe_mem_harmonicSubmodule hQr) hdeg,
      integral_scalarSphereRestrict_mul_eq_zero_of_ne (polyIm_mem_harmonicSubmodule hPr)
        (polyIm_mem_harmonicSubmodule hQr) hdeg,
      integral_scalarSphereRestrict_mul_eq_zero_of_ne (polyIm_mem_harmonicSubmodule hPr)
        (polyRe_mem_harmonicSubmodule hQr) hdeg,
      integral_scalarSphereRestrict_mul_eq_zero_of_ne (polyRe_mem_harmonicSubmodule hPr)
        (polyIm_mem_harmonicSubmodule hQr) hdeg]
    simp
  · -- the circle action
    set k : ℤ := ((a : ℤ) - b) - ((c : ℤ) - d)
    have hk0 : (k : ℝ) ≠ 0 := by
      have : k ≠ 0 := sub_ne_zero.2 hk
      exact_mod_cast this
    set θ : ℝ := Real.pi / k
    set F : unitSphere (n + n) → ℂ := fun ω => hzFn P (euclideanSpaceEquiv (n + n) ω) *
      starRingEnd ℂ (hzFn Q (euclideanSpaceEquiv (n + n) ω)) with hFdef
    have hrot := integral_comp_orthogonalSphereHomeomorph (hzPhaseOrth (n := n) θ) F
    have hexp : Complex.exp ((((a : ℤ) - b : ℤ) : ℂ) * (θ * Complex.I)) *
        starRingEnd ℂ (Complex.exp ((((c : ℤ) - d : ℤ) : ℂ) * (θ * Complex.I))) = -1 := by
      rw [← Complex.exp_conj, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast,
        ← Complex.exp_add]
      have hk0' : (k : ℂ) ≠ 0 := by exact_mod_cast hk0
      have : (((a : ℤ) - b : ℤ) : ℂ) * (θ * Complex.I) + ((c : ℤ) - d : ℤ) * (θ * -Complex.I) =
          Real.pi * Complex.I := by
        rw [show (((a : ℤ) - b : ℤ) : ℂ) = (k : ℂ) + ((c : ℤ) - d : ℤ) by simp [k]]
        simp only [θ]
        push_cast
        field_simp
        ring
      rw [this, Complex.exp_pi_mul_I]
    have hF : ∀ ω, F (orthogonalSphereHomeomorph (hzPhaseOrth θ) ω) = -F ω := fun ω => by
      simp only [hFdef, euclideanSpaceEquiv_orthogonalSphereHomeomorph, linearSubstMap_hzPhaseOrth,
        hzFn_phase hP.1, hzFn_phase hQ.1, map_mul]
      linear_combination (hzFn P (euclideanSpaceEquiv (n + n) ω) *
          starRingEnd ℂ (hzFn Q (euclideanSpaceEquiv (n + n) ω))) * hexp
    simp only [hF, integral_neg] at hrot
    rw [hzSphereInner]
    linear_combination (-1 / 2 : ℂ) * hrot

/-- **[BDeSL15, Proposition 1], the orthogonality**: the Gel'fand–Tsetlin polynomials `h_μ` of
different patterns with the same top `(a, b)` are orthogonal in `L²(S^{2n−1})`, `n = m + 1`. -/
theorem hzSphereInner_gtB_eq_zero :
    ∀ (m : ℕ) {a b : ℕ} (p q : GTP m a b), p ≠ q → hzSphereInner (gtB p) (gtB q) = 0
  | 0, a, b, p, q, h => by
    exact absurd (Subtype.ext rfl : (p : {_u : Unit // a = 0 ∨ b = 0}) = q) h
  | m + 1, a, b, p, q, h => by
    change Σ cd : Fin (a + 1) × Fin (b + 1), GTP m cd.1 cd.2 at p q
    obtain ⟨cd, p⟩ := p
    obtain ⟨cd', q⟩ := q
    have hp := gtB_mem p
    have hq := gtB_mem q
    rw [show gtB (m := m + 1) ⟨cd, p⟩ = gtB (GTP.mk cd p) from rfl,
      show gtB (m := m + 1) ⟨cd', q⟩ = gtB (GTP.mk cd' q) from rfl, gtB_mk, gtB_mk]
    refine hzSphereInner_embFactor_mul_liftZ (by omega) hp.1 hq.1 ?_ ?_ ?_
    · rw [← gtB_mk]; exact (gtB_mem _).1
    · rw [← gtB_mk]; exact (gtB_mem _).1
    by_cases hcd : cd = cd'
    · subst hcd
      exact hzSphereInner_gtB_eq_zero m p q fun hpq => h (hpq ▸ rfl)
    · refine hzSphereInner_eq_zero_of_ne hp hq fun h' => hcd (Prod.ext ?_ ?_)
      · exact Fin.ext h'.1
      · exact Fin.ext h'.2

end CliffordAnalysis

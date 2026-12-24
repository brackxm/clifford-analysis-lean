/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SphericalHarmonics.BranchingL2
public import ClassicalAnalysis.SphericalHarmonics.GelfandTsetlin
public import CliffordAnalysis.Spherical.Orthogonality

/-!
# The branching of the spherical harmonics is orthogonal in `L²(B_m)`

[BDeSL12, (1)–(3), p. 305], the orthogonality: the summands `F^{(k−j)}_{m,j} H_j(ℝ^{m−1})` of
`H_k(ℝ^m)` are orthogonal in `L²(B_m)`, and so are the Gel'fand–Tsetlin polynomials `h_{k,μ}` of
different patterns. The statements are Clifford-free (complex-valued polynomials, the unit ball of
`EuclideanSpace ℝ (Fin m)` with Lebesgue measure); they are here because the orthogonality of
spherical harmonics of different degrees on the sphere is `Spherical/Orthogonality.lean`.

* `cpolySphereInner_eq_zero_of_ne`, `cpolyBallInner_eq_zero_of_ne` — complex harmonics of different
  degrees are orthogonal in `L²(S^{N−1})` and in `L²(B_N)`, from the real case by real and
  imaginary parts;
* `cpolyBallInner_branchingSummand_eq_zero` — **[BDeSL12, (1)]: the summands of different `j` are
  orthogonal in `L²(B_m)`**, by the Fubini step `cpolyBallInner_harmonicEmbeddingFactor_mul_rename`;
* `cpolyBallInner_planeForm_pow` — `(x₁ − i x₂)^k ⊥ (x₁ + i x₂)^k` in `L²(B₂)`, `k ≥ 1`: on the
  circle the product is `(x₁ + i x₂)^{2k}`, a harmonic of degree `2k` against the constant `1`;
* `cpolyBallInner_planeForm_false_pow` — [BDeSL12, p. 304]: the powers `z^a`, `z^b`, `a ≠ b`, of
  `z = x₁ + i x₂` are orthogonal in `L²(B₂)`;
* `cpolyBallInner_gtPoly_eq_zero` — **[BDeSL12, (3)]: the `h_{k,μ}` of different patterns are
  orthogonal in `L²(B_m)`**, by induction on `m`: different `k_{m−1}` by the degrees, equal ones by
  induction, each through the Fubini step.
-/

@[expose] public section

noncomputable section

open MeasureTheory MvPolynomial

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## Harmonics of different degrees -/

private theorem integral_eval_mul_eq_zero_of_ne {k l : ℕ} {p q : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ harmonicSubmodule ℝ n k) (hq : q ∈ harmonicSubmodule ℝ n l) (hkl : k ≠ l) :
    ∫ ω, scalarSphereRestrict n p ω * scalarSphereRestrict n q ω ∂sphereMeasure n = 0 :=
  integral_scalarSphereRestrict_mul_eq_zero_of_ne hp hq hkl

/-- **Complex harmonics of different degrees are orthogonal in `L²(S^{n−1})`.** -/
theorem cpolySphereInner_eq_zero_of_ne {k l : ℕ} {P Q : MvPolynomial (Fin n) ℂ}
    (hP : P ∈ harmonicSubmodule ℂ n k) (hQ : Q ∈ harmonicSubmodule ℂ n l) (hkl : k ≠ l) :
    cpolySphereInner P Q = 0 := by
  have hc : ∀ p q : MvPolynomial (Fin n) ℝ, Integrable (fun ω : unitSphere n =>
      scalarSphereRestrict n p ω * scalarSphereRestrict n q ω) (sphereMeasure n) :=
    fun p q => integrable_sphereMeasure_of_continuous
      ((continuous_scalarSphereRestrict p).mul (continuous_scalarSphereRestrict q))
  have key : ∀ ω : unitSphere n, starRingEnd ℂ (cpolyFn P (euclideanSpaceEquiv n ω)) *
      cpolyFn Q (euclideanSpaceEquiv n ω) =
        ((scalarSphereRestrict n (polyRe P) ω * scalarSphereRestrict n (polyRe Q) ω +
          scalarSphereRestrict n (polyIm P) ω * scalarSphereRestrict n (polyIm Q) ω : ℝ) : ℂ) +
        Complex.I * ((scalarSphereRestrict n (polyRe P) ω * scalarSphereRestrict n (polyIm Q) ω -
          scalarSphereRestrict n (polyIm P) ω * scalarSphereRestrict n (polyRe Q) ω : ℝ) : ℂ) := by
    intro ω
    rw [cpolyFn_eq_re_add_im, cpolyFn_eq_re_add_im]
    simp only [scalarSphereRestrict_apply]
    apply Complex.ext <;> simp; ring
  rw [cpolySphereInner, integral_congr_ae (Filter.Eventually.of_forall key),
    integral_add ((hc _ _).add (hc _ _)).ofReal (((hc _ _).sub (hc _ _)).ofReal.const_mul _),
    integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
    integral_add (hc _ _) (hc _ _), integral_sub (hc _ _) (hc _ _),
    integral_eval_mul_eq_zero_of_ne (polyRe_mem_harmonicSubmodule hP) (polyRe_mem_harmonicSubmodule hQ) hkl,
    integral_eval_mul_eq_zero_of_ne (polyIm_mem_harmonicSubmodule hP) (polyIm_mem_harmonicSubmodule hQ) hkl,
    integral_eval_mul_eq_zero_of_ne (polyRe_mem_harmonicSubmodule hP) (polyIm_mem_harmonicSubmodule hQ) hkl,
    integral_eval_mul_eq_zero_of_ne (polyIm_mem_harmonicSubmodule hP) (polyRe_mem_harmonicSubmodule hQ) hkl]
  simp

/-- **Complex harmonics of different degrees are orthogonal in `L²(B_n)`.** -/
theorem cpolyBallInner_eq_zero_of_ne (hn : 0 < n) {k l : ℕ} {P Q : MvPolynomial (Fin n) ℂ}
    (hP : P ∈ harmonicSubmodule ℂ n k) (hQ : Q ∈ harmonicSubmodule ℂ n l) (hkl : k ≠ l) :
    cpolyBallInner P Q = 0 :=
  (cpolyBallInner_eq_zero_iff hn (mem_harmonicSubmodule.1 hP).1 (mem_harmonicSubmodule.1 hQ).1).2
    (cpolySphereInner_eq_zero_of_ne hP hQ hkl)

/-! ## The branching -/

/-- **[BDeSL12, (1), p. 305], the orthogonality**: the summands `F^{(k−j)}_{m,j} H_j(ℝ^{m−1})` and
`F^{(k−j')}_{m,j'} H_{j'}(ℝ^{m−1})`, `j ≠ j'`, of `H_k(ℝ^m)`, `m = n + 1`, are orthogonal in `L²(B_m)`. -/
theorem cpolyBallInner_branchingSummand_eq_zero (hn : 0 < n) {k j j' : ℕ} (hjj : j ≠ j')
    {P Q : MvPolynomial (Fin (n + 1)) ℂ} (hP : P ∈ branchingSummand ℂ n k j)
    (hQ : Q ∈ branchingSummand ℂ n k j') : cpolyBallInner P Q = 0 := by
  obtain ⟨h, hh, rfl⟩ := mem_branchingSummand.1 hP
  obtain ⟨h', hh', rfl⟩ := mem_branchingSummand.1 hQ
  exact cpolyBallInner_harmonicEmbeddingFactor_mul_rename hn (mem_harmonicSubmodule.1 hh).1
    (mem_harmonicSubmodule.1 hh').1 (cpolyBallInner_eq_zero_of_ne hn hh hh' hjj)

/-! ## The Gel'fand–Tsetlin polynomials -/

private theorem conj_cpolyFn_planeForm (b : Bool) (x : EuclideanPoint 2) :
    starRingEnd ℂ (cpolyFn (planeForm b) x) = cpolyFn (planeForm (!b)) x := by
  simp only [cpolyFn, eval_planeForm, map_add, map_mul, Complex.conj_ofReal]
  cases b <;> simp

private theorem one_mem_harmonicSubmodule_zero : (1 : MvPolynomial (Fin 2) ℂ) ∈ harmonicSubmodule ℂ 2 0 :=
  mem_harmonicSubmodule.2 ⟨isHomogeneous_one _ _, polyLaplacian_eq_zero_of_lt_two (by norm_num)
    (isHomogeneous_one _ _)⟩

/-- `(x₁ ∓ i x₂)^k ⊥ (x₁ ± i x₂)^k` in `L²(S¹)`, `k ≥ 1`. -/
private theorem cpolySphereInner_planeForm_pow (b : Bool) {k : ℕ} (hk : k ≠ 0) :
    cpolySphereInner (planeForm b ^ k) (planeForm (!b) ^ k) = 0 := by
  have h : cpolySphereInner (planeForm b ^ k) (planeForm (!b) ^ k) =
      cpolySphereInner 1 (planeForm (!b) ^ (2 * k)) := by
    rw [cpolySphereInner, cpolySphereInner]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [cpolyFn, map_pow, map_one, one_mul]
    rw [← cpolyFn, conj_cpolyFn_planeForm, cpolyFn, two_mul, pow_add]
  rw [h]
  exact cpolySphereInner_eq_zero_of_ne one_mem_harmonicSubmodule_zero (planeForm_pow_mem _ _)
    (by omega)

/-- **The plane: `(x₁ − i x₂)^k ⊥ (x₁ + i x₂)^k` in `L²(B₂)`**, `k ≥ 1`. -/
theorem cpolyBallInner_planeForm_pow {k : ℕ} (hk : k ≠ 0) :
    cpolyBallInner (planeForm true ^ k) (planeForm false ^ k) = 0 :=
  (cpolyBallInner_eq_zero_iff (by norm_num) (mem_harmonicSubmodule.1 (planeForm_pow_mem _ _)).1
    (mem_harmonicSubmodule.1 (planeForm_pow_mem _ _)).1).2 (cpolySphereInner_planeForm_pow true hk)

/-- **[BDeSL12, p. 304]: the powers of `z = x₁ + i x₂` are orthogonal in `L²(B₂)`**:
`⟨z^a, z^b⟩ = 0` for `a ≠ b` (harmonics of different degrees). -/
theorem cpolyBallInner_planeForm_false_pow {a b : ℕ} (hab : a ≠ b) :
    cpolyBallInner (planeForm false ^ a) (planeForm false ^ b) = 0 :=
  cpolyBallInner_eq_zero_of_ne (by norm_num) (planeForm_pow_mem _ _) (planeForm_pow_mem _ _) hab

/-- The Gel'fand–Tsetlin polynomials of different patterns are orthogonal in `L²(S^{m−1})`. -/
private theorem cpolySphereInner_gtPoly_eq_zero :
    ∀ (n : ℕ) {k : ℕ} (p q : GTPattern n k), p ≠ q → cpolySphereInner (gtPoly p) (gtPoly q) = 0
  | 0, k, p, q, h => by
    change {b : Bool // k = 0 → b = true} at p q
    have hk : k ≠ 0 := fun hk => h (Subtype.ext ((p.2 hk).trans (q.2 hk).symm))
    have hpq : q.1 = !p.1 := by
      have : p.1 ≠ q.1 := fun e => h (Subtype.ext e)
      cases hp : p.1 <;> cases hq : q.1 <;> simp_all
    change cpolySphereInner (planeForm p.1 ^ k) (planeForm q.1 ^ k) = 0
    rw [hpq]
    exact cpolySphereInner_planeForm_pow p.1 hk
  | n + 1, k, p, q, h => by
    change Σ j : Fin (k + 1), GTPattern n j at p q
    obtain ⟨j, p⟩ := p
    obtain ⟨j', q⟩ := q
    rw [gtPoly_succ, gtPoly_succ]
    refine cpolySphereInner_harmonicEmbeddingFactor_mul_rename (by omega)
      (mem_harmonicSubmodule.1 (gtPoly_mem p)).1 (mem_harmonicSubmodule.1 (gtPoly_mem q)).1 ?_
    by_cases hj : j = j'
    · subst hj
      exact cpolySphereInner_gtPoly_eq_zero n p q fun hpq => h (hpq ▸ rfl)
    · exact cpolySphereInner_eq_zero_of_ne (gtPoly_mem p) (gtPoly_mem q) fun e => hj (Fin.ext e)

/-- **[BDeSL12, (3), p. 305], the orthogonality**: the Gel'fand–Tsetlin polynomials `h_{k,μ}` of
different patterns are orthogonal in `L²(B_m)`, `m = n + 2`. -/
theorem cpolyBallInner_gtPoly_eq_zero (n : ℕ) {k : ℕ} (p q : GTPattern n k) (h : p ≠ q) :
    cpolyBallInner (gtPoly p) (gtPoly q) = 0 :=
  (cpolyBallInner_eq_zero_iff (by omega) (mem_harmonicSubmodule.1 (gtPoly_mem p)).1
    (mem_harmonicSubmodule.1 (gtPoly_mem q)).1).2 (cpolySphereInner_gtPoly_eq_zero n p q h)

end CliffordAnalysis

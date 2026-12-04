/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Ball.CliffordGegenbauerOrthogonality
public import CliffordAnalysis.Polynomial.HarmonicScalarPart
public import CliffordAnalysis.Spherical.Spin.SpinInvariantPolynomial

/-!
# Orthonormal solid harmonics and their gradients on the unit ball

[Del07, Remark 7, pp. 1059–1060]: for real spherical harmonics `sᵢ` of degree `d`, orthonormal in
`L²(S^{n−1})`, and the real part of the pairing `(f, g)_B = ∫_B f̄ g dx` on the unit ball of `ℝⁿ`
(`gegenbauerInner 0`), `n ≥ 1`:

* `∫_B [P̄ Q]₀ = (n + 2d)⁻¹ ∫_S [P̄ Q]₀` for `P`, `Q` homogeneous of degree `d`
  (`cliffordScalarCoord_gegenbauerInner_zero_of_homogeneous`, the polar factorization at weight
  `0`), so **the solid harmonics `√(n + 2d) sᵢ` are orthonormal in `L²(B)`**
  (`cliffordScalarCoord_gegenbauerInner_zero_sqrt_smul`);
* `∫_S [(D p)‾ D q]₀ = d (n + 2d − 2) ∫_S p q` for real harmonics of degree `d ≥ 1`
  (`sphereScalarInner_polynomialDirac_ofMvPolynomial`), through the Gaussian pairing — `D² q = 0`
  makes `⟨D p, D q⟩ = ⟨x p, D q⟩` (`hermiteInner_dirac_sub_position`), and
  `[(x p)‾ D q]₀ = p ⟨x, ∇q⟩ = d p q` by Euler's identity
  (`cliffordScalarCoord_position_mul_dirac`) — so `∫_B ∇p · ∇q = d ∫_S p q`
  (`cliffordScalarCoord_gegenbauerInner_zero_polynomialDirac`) and
  **the vector-valued monogenics `D sᵢ/√d` are orthonormal for the real part of `(·, ·)_B`**
  (`cliffordScalarCoord_gegenbauerInner_zero_inv_sqrt_smul_polynomialDirac`).

With `n = m + 1` and `d = k + 1` the source prints the factors `√(2k + m + 1) = √(n + 2d − 2)` and
`√((2k + m + 1)/(k + 1)) = √((n + 2d − 2)/d)`; they give squared norms `(n + 2d − 2)/(n + 2d)` and
`n + 2d − 2` (`cliffordScalarCoord_gegenbauerInner_zero_printed_harmonic`,
`cliffordScalarCoord_gegenbauerInner_zero_printed_dirac`). The basis property, which the source
takes from its reference [15], and (iii) are in `Ball/HarmonicOrthonormalBasis.lean`.
-/

@[expose] public section

noncomputable section

open MvPolynomial MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-- `[a b]₀ = −⟨a, b⟩` for vectors. -/
theorem cliffordScalarCoord_ι_mul_ι (a b : Fin n → ℝ) :
    cliffordScalarCoord n (CliffordAlgebra.ι (euclideanQuadraticForm n) a *
      CliffordAlgebra.ι (euclideanQuadraticForm n) b) = -∑ k, a k * b k := by
  have h := congrArg (cliffordScalarCoord n) (ι_mul_ι_add_ι_mul_ι a b)
  rw [map_add, cliffordScalarCoord_mul_comm (CliffordAlgebra.ι _ b), Algebra.algebraMap_eq_smul_one,
    map_smul, cliffordScalarCoord_one, smul_eq_mul, mul_one, dotProduct] at h
  linarith

/-- `1/m` is the ball's radial factor at `α = 0`. -/
theorem ballRadialFactor_zero {m : ℕ} (hm : 0 < m) : ballRadialFactor 0 m = (m : ℝ)⁻¹ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [ballRadialFactor, zero_add, Real.Gamma_one, mul_one, add_zero,
    Real.Gamma_add_one (by positivity)]
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < (m : ℝ) / 2 by positivity)
  field_simp

/-- `x p` against `D q` on the sphere: `[(ω p(ω))‾ (D q)(ω)]₀ = d p(ω) q(ω)` for `q` homogeneous of
degree `d`. -/
theorem cliffordScalarCoord_position_mul_dirac {d : ℕ} (p q : MvPolynomial (Fin n) ℝ)
    (hq : q.IsHomogeneous d) (y : EuclideanPoint n) :
    cliffordScalarCoord n (cliffordConj (cliffordPolynomialRealize n
      (polynomialPosition (CliffordPolynomial.ofMvPolynomial p)) y) *
      cliffordPolynomialRealize n (polynomialDirac (CliffordPolynomial.ofMvPolynomial q)) y) =
      d * (eval y p * eval y q) := by
  have hE : ∑ k, y k * eval y (pderiv k q) = d * eval y q := by
    have := congrArg (eval y) hq.sum_X_mul_pderiv
    simpa [map_sum, nsmul_eq_mul] using this
  rw [cliffordPolynomialRealize_polynomialPosition, smoothPosition,
    CliffordPolynomial.ofMvPolynomial,
    cliffordPolynomialRealize_tmul, polynomialDirac_ofMvPolynomial, map_sum, Finset.sum_apply]
  simp only [cliffordPolynomialRealize_tmul, mul_smul_comm, mul_one]
  rw [map_smul, cliffordConj_ι, show (∑ i, eval y (pderiv i q) • euclideanCliffordGenerator i) =
      CliffordAlgebra.ι (euclideanQuadraticForm n) (fun i => eval y (pderiv i q)) by
    rw [ι_eq_sum_smul_generator]; rfl, smul_mul_assoc, neg_mul, smul_neg, map_neg, map_smul,
    cliffordScalarCoord_ι_mul_ι, smul_eq_mul, hE]
  ring

/-- **The Dirichlet identity on the sphere**, for real harmonic `p`, `q` homogeneous of degree
`d ≥ 1`: `∫_S [(D p)‾ D q]₀ = d (n + 2d − 2) ∫_S p q`, through the Gaussian pairing:
`⟨D p, D q⟩ = ⟨x p, D q⟩` (`hermiteInner_dirac_sub_position`, `D² q = 0`) and Euler's identity. -/
theorem sphereScalarInner_polynomialDirac_ofMvPolynomial (hn : 0 < n) {d : ℕ} (hd : 1 ≤ d)
    {p q : MvPolynomial (Fin n) ℝ} (hp : p ∈ scalarHarmonicSubmodule n d)
    (hq : q ∈ scalarHarmonicSubmodule n d) :
    sphereScalarInner (sphereRestrict n (polynomialDirac (CliffordPolynomial.ofMvPolynomial p)))
        (sphereRestrict n (polynomialDirac (CliffordPolynomial.ofMvPolynomial q))) =
      d * (n + 2 * d - 2) *
        sphereScalarInner (sphereRestrict n (CliffordPolynomial.ofMvPolynomial p))
          (sphereRestrict n (CliffordPolynomial.ofMvPolynomial q)) := by
  obtain ⟨hph, hpΔ⟩ := hp
  obtain ⟨hqh, hqΔ⟩ := hq
  have hph' : p.IsHomogeneous d := hph
  have hqh' : q.IsHomogeneous d := hqh
  obtain ⟨P, hP⟩ : ∃ P, P = CliffordPolynomial.ofMvPolynomial p := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = CliffordPolynomial.ofMvPolynomial q := ⟨_, rfl⟩
  rw [← hP, ← hQ]
  have hPd : P ∈ homogeneousCliffordSubmodule n d :=
    hP ▸ CliffordPolynomial.ofMvPolynomial_mem_homogeneous hph'
  have hQd : Q ∈ homogeneousCliffordSubmodule n d :=
    hQ ▸ CliffordPolynomial.ofMvPolynomial_mem_homogeneous hqh'
  have hDQ : polynomialDirac (polynomialDirac Q) = 0 := by
    rw [polynomialDirac_sq, hQ, polynomialLaplacian_ofMvPolynomial,
      show scalarLaplacian q = 0 from hqΔ]
    simp [CliffordPolynomial.ofMvPolynomial]
  -- `⟨D P, D Q⟩ = ⟨x P, D Q⟩`
  have hadj := hermiteInner_dirac_sub_position P (polynomialDirac Q)
  rw [hDQ, hermiteInner_zero_right, hermiteInner_sub_left, sub_eq_zero] at hadj
  have h1 := cliffordScalarCoord_hermiteInner_eq_mul_sphereScalarInner hn
    (polynomialDirac_mem_homogeneous hPd) (polynomialDirac_mem_homogeneous hQd)
  have h2 := cliffordScalarCoord_hermiteInner_eq_mul_sphereScalarInner hn
    (polynomialPosition_mem_homogeneous hPd) (polynomialDirac_mem_homogeneous hQd)
  rw [hadj, h2] at h1
  -- the position term on the sphere
  have h3 : sphereScalarInner (sphereRestrict n (polynomialPosition P))
      (sphereRestrict n (polynomialDirac Q)) =
      d * sphereScalarInner (sphereRestrict n P) (sphereRestrict n Q) := by
    rw [hP, hQ, sphereScalarInner_ofMvPolynomial, sphereScalarInner,
      ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [sphereRestrict_apply]
    rw [cliffordScalarCoord_position_mul_dirac p q hqh']
    rfl
  rw [h3] at h1
  have hj : n + (d - 1) + (d - 1) = n + 2 * d - 2 := by omega
  have hj2 : n + (d + 1) + (d - 1) = (n + 2 * d - 2) + 2 := by omega
  rw [hj, hj2, gaussianRadialFactor_add_two (by omega)] at h1
  have hg := gaussianRadialFactor_pos (show 0 < n + 2 * d - 2 by omega)
  have hcast : ((n + 2 * d - 2 : ℕ) : ℝ) = n + 2 * d - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at h1
  apply mul_left_cancel₀ hg.ne'
  linear_combination -h1

/-- **The ball pairing of homogeneous polynomials of degree `d`**:
`∫_B [P̄ Q]₀ = (n + 2d)⁻¹ ∫_S [P̄ Q]₀`. -/
theorem cliffordScalarCoord_gegenbauerInner_zero_of_homogeneous (hn : 0 < n) {d : ℕ}
    {P Q : CliffordPolynomial n} (hP : P ∈ homogeneousCliffordSubmodule n d)
    (hQ : Q ∈ homogeneousCliffordSubmodule n d) :
    cliffordScalarCoord n (gegenbauerInner 0 P Q) =
      ((n : ℝ) + 2 * d)⁻¹ * sphereScalarInner (sphereRestrict n P) (sphereRestrict n Q) := by
  rw [gegenbauerInner_eq_smul_sphereInner hn (by norm_num) hP hQ, map_smul, smul_eq_mul,
    ballRadialFactor_zero (by omega),
    ← sphereScalarInner_eq_cliffordScalarCoord_sphereInner
      (continuous_sphereCoordinates_sphereRestrict P)
      (continuous_sphereCoordinates_sphereRestrict Q)]
  push_cast
  ring

/-- **The ball pairing of the gradients of harmonics**: for real harmonic `p`, `q` homogeneous of
degree `d ≥ 1`, `∫_B [(D p)‾ D q]₀ = ∫_B ∇p · ∇q = d ∫_S p q`. -/
theorem cliffordScalarCoord_gegenbauerInner_zero_polynomialDirac (hn : 0 < n) {d : ℕ} (hd : 1 ≤ d)
    {p q : MvPolynomial (Fin n) ℝ} (hp : p ∈ scalarHarmonicSubmodule n d)
    (hq : q ∈ scalarHarmonicSubmodule n d) :
    cliffordScalarCoord n (gegenbauerInner 0 (polynomialDirac (CliffordPolynomial.ofMvPolynomial p))
        (polynomialDirac (CliffordPolynomial.ofMvPolynomial q))) =
      d * sphereScalarInner (sphereRestrict n (CliffordPolynomial.ofMvPolynomial p))
        (sphereRestrict n (CliffordPolynomial.ofMvPolynomial q)) := by
  have hPd := polynomialDirac_mem_homogeneous (CliffordPolynomial.ofMvPolynomial_mem_homogeneous
    (show p.IsHomogeneous d from hp.1))
  have hQd := polynomialDirac_mem_homogeneous (CliffordPolynomial.ofMvPolynomial_mem_homogeneous
    (show q.IsHomogeneous d from hq.1))
  rw [cliffordScalarCoord_gegenbauerInner_zero_of_homogeneous hn hPd hQd,
    sphereScalarInner_polynomialDirac_ofMvPolynomial hn hd hp hq]
  have hcast : ((d - 1 : ℕ) : ℝ) = d - 1 := by rw [Nat.cast_sub hd]; simp
  rw [hcast]
  have hne : (n : ℝ) + 2 * (d - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  field_simp
  ring

/-- **[Del07, Remark 7 (i)], corrected**: for real harmonics `sᵢ` of degree `d`, orthonormal in
`L²(S^{n−1})`, the solid harmonics `√(n + 2d) sᵢ` are orthonormal in `L²(B)`. -/
theorem cliffordScalarCoord_gegenbauerInner_zero_sqrt_smul (hn : 0 < n) {d : ℕ} {ι : Type*}
    [DecidableEq ι]
    {s : ι → MvPolynomial (Fin n) ℝ} (hs : ∀ i, (s i).IsHomogeneous d)
    (hON : ∀ i j, sphereScalarInner (sphereRestrict n (CliffordPolynomial.ofMvPolynomial (s i)))
      (sphereRestrict n (CliffordPolynomial.ofMvPolynomial (s j))) = if i = j then 1 else 0)
    (i j : ι) :
    cliffordScalarCoord n (gegenbauerInner 0
      (Real.sqrt ((n : ℝ) + 2 * d) • CliffordPolynomial.ofMvPolynomial (s i))
      (Real.sqrt ((n : ℝ) + 2 * d) • CliffordPolynomial.ofMvPolynomial (s j))) =
      if i = j then 1 else 0 := by
  rw [gegenbauerInner_smul_left, gegenbauerInner_smul_right, smul_smul, map_smul, smul_eq_mul,
    cliffordScalarCoord_gegenbauerInner_zero_of_homogeneous hn
      (CliffordPolynomial.ofMvPolynomial_mem_homogeneous (hs i))
      (CliffordPolynomial.ofMvPolynomial_mem_homogeneous (hs j)), hON,
    Real.mul_self_sqrt (by positivity)]
  have hne : (n : ℝ) + 2 * d ≠ 0 := by positivity
  split_ifs <;> field_simp

/-- **[Del07, Remark 7 (ii)], corrected**: for real harmonics `sᵢ` of degree `d ≥ 1`, orthonormal in
`L²(S^{n−1})`, the vector-valued monogenics `D sᵢ/√d` are orthonormal for the real part of the
`L²(B)` pairing. -/
theorem cliffordScalarCoord_gegenbauerInner_zero_inv_sqrt_smul_polynomialDirac (hn : 0 < n) {d : ℕ}
    (hd : 1 ≤ d) {ι : Type*} [DecidableEq ι] {s : ι → MvPolynomial (Fin n) ℝ}
    (hs : ∀ i, s i ∈ scalarHarmonicSubmodule n d)
    (hON : ∀ i j, sphereScalarInner (sphereRestrict n (CliffordPolynomial.ofMvPolynomial (s i)))
      (sphereRestrict n (CliffordPolynomial.ofMvPolynomial (s j))) = if i = j then 1 else 0)
    (i j : ι) :
    cliffordScalarCoord n (gegenbauerInner 0
      ((Real.sqrt d)⁻¹ • polynomialDirac (CliffordPolynomial.ofMvPolynomial (s i)))
      ((Real.sqrt d)⁻¹ • polynomialDirac (CliffordPolynomial.ofMvPolynomial (s j)))) =
      if i = j then 1 else 0 := by
  rw [gegenbauerInner_smul_left, gegenbauerInner_smul_right, smul_smul, map_smul, smul_eq_mul,
    cliffordScalarCoord_gegenbauerInner_zero_polynomialDirac hn hd (hs i) (hs j), hON]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hsq : (Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹ = (d : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hd'.le]
  rw [hsq]
  split_ifs <;> field_simp

/-- **[Del07, Remark 7 (i)] as printed is not normalized**: with `n = m + 1` and degree `d = k + 1`,
the printed factor `√(2k + m + 1) = √(n + 2d − 2)` gives
`∫_B (√(n + 2d − 2) s)² = (n + 2d − 2)/(n + 2d)` for `∫_S s² = 1`. -/
theorem cliffordScalarCoord_gegenbauerInner_zero_printed_harmonic (hn : 0 < n) {d : ℕ}
    {s : MvPolynomial (Fin n) ℝ} (hs : s.IsHomogeneous d)
    (h1 : sphereScalarInner (sphereRestrict n (CliffordPolynomial.ofMvPolynomial s))
      (sphereRestrict n (CliffordPolynomial.ofMvPolynomial s)) = 1) (hd : 1 ≤ d) :
    cliffordScalarCoord n (gegenbauerInner 0
      (Real.sqrt ((n : ℝ) + 2 * d - 2) • CliffordPolynomial.ofMvPolynomial s)
      (Real.sqrt ((n : ℝ) + 2 * d - 2) • CliffordPolynomial.ofMvPolynomial s)) =
      ((n : ℝ) + 2 * d - 2) / (n + 2 * d) := by
  have hpos : (0 : ℝ) ≤ n + 2 * d - 2 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  rw [gegenbauerInner_smul_left, gegenbauerInner_smul_right, smul_smul, map_smul, smul_eq_mul,
    cliffordScalarCoord_gegenbauerInner_zero_of_homogeneous hn
      (CliffordPolynomial.ofMvPolynomial_mem_homogeneous hs)
      (CliffordPolynomial.ofMvPolynomial_mem_homogeneous hs), h1, Real.mul_self_sqrt hpos]
  ring

/-- **[Del07, Remark 7 (ii)] as printed is not normalized**: the printed factor
`√((2k + m + 1)/(k + 1)) = √((n + 2d − 2)/d)` gives `∫_B |√((n + 2d − 2)/d) D s|² = n + 2d − 2`
for a real harmonic `s` of degree `d ≥ 1` with `∫_S s² = 1`. -/
theorem cliffordScalarCoord_gegenbauerInner_zero_printed_dirac (hn : 0 < n) {d : ℕ} (hd : 1 ≤ d)
    {s : MvPolynomial (Fin n) ℝ} (hs : s ∈ scalarHarmonicSubmodule n d)
    (h1 : sphereScalarInner (sphereRestrict n (CliffordPolynomial.ofMvPolynomial s))
      (sphereRestrict n (CliffordPolynomial.ofMvPolynomial s)) = 1) :
    cliffordScalarCoord n (gegenbauerInner 0
      (Real.sqrt (((n : ℝ) + 2 * d - 2) / d) •
        polynomialDirac (CliffordPolynomial.ofMvPolynomial s))
      (Real.sqrt (((n : ℝ) + 2 * d - 2) / d) •
        polynomialDirac (CliffordPolynomial.ofMvPolynomial s))) =
      (n : ℝ) + 2 * d - 2 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0 : ℝ) ≤ ((n : ℝ) + 2 * d - 2) / d := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact div_nonneg (by linarith) (by linarith)
  rw [gegenbauerInner_smul_left, gegenbauerInner_smul_right, smul_smul, map_smul, smul_eq_mul,
    cliffordScalarCoord_gegenbauerInner_zero_polynomialDirac hn hd hs hs, h1,
    Real.mul_self_sqrt hpos]
  field_simp

/-- **[Del07, Remark 7 (i)] as printed fails**: the printed `√(n + 2d − 2) s` has squared norm
`(n + 2d − 2)/(n + 2d) ≠ 1` (`cliffordScalarCoord_gegenbauerInner_zero_printed_harmonic`). -/
theorem cliffordScalarCoord_gegenbauerInner_zero_printed_harmonic_ne_one (hn : 0 < n) {d : ℕ}
    {s : MvPolynomial (Fin n) ℝ} (hs : s.IsHomogeneous d)
    (h1 : sphereScalarInner (sphereRestrict n (CliffordPolynomial.ofMvPolynomial s))
      (sphereRestrict n (CliffordPolynomial.ofMvPolynomial s)) = 1) (hd : 1 ≤ d) :
    cliffordScalarCoord n (gegenbauerInner 0
      (Real.sqrt ((n : ℝ) + 2 * d - 2) • CliffordPolynomial.ofMvPolynomial s)
      (Real.sqrt ((n : ℝ) + 2 * d - 2) • CliffordPolynomial.ofMvPolynomial s)) ≠ 1 := by
  rw [cliffordScalarCoord_gegenbauerInner_zero_printed_harmonic hn hs h1 hd]
  have : (0 : ℝ) < n + 2 * d := by positivity
  rw [ne_eq, div_eq_one_iff_eq this.ne']
  linarith

/-- **[Del07, Remark 7 (ii)] as printed fails** for `n ≥ 2`: the printed `√((n + 2d − 2)/d) D s`
has squared norm `n + 2d − 2 ≠ 1` (`cliffordScalarCoord_gegenbauerInner_zero_printed_dirac`). -/
theorem cliffordScalarCoord_gegenbauerInner_zero_printed_dirac_ne_one (hn : 2 ≤ n) {d : ℕ}
    (hd : 1 ≤ d) {s : MvPolynomial (Fin n) ℝ} (hs : s ∈ scalarHarmonicSubmodule n d)
    (h1 : sphereScalarInner (sphereRestrict n (CliffordPolynomial.ofMvPolynomial s))
      (sphereRestrict n (CliffordPolynomial.ofMvPolynomial s)) = 1) :
    cliffordScalarCoord n (gegenbauerInner 0
      (Real.sqrt (((n : ℝ) + 2 * d - 2) / d) •
        polynomialDirac (CliffordPolynomial.ofMvPolynomial s))
      (Real.sqrt (((n : ℝ) + 2 * d - 2) / d) •
        polynomialDirac (CliffordPolynomial.ofMvPolynomial s))) ≠ 1 := by
  rw [cliffordScalarCoord_gegenbauerInner_zero_printed_dirac (by omega) hd hs h1]
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  intro h; linarith

end CliffordAnalysis

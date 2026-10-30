/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.HomogeneousEquivalence
public import CliffordAnalysis.CK.Uniqueness
public import CliffordAnalysis.Polynomial.FischerDirectSum
public import CliffordAnalysis.Polynomial.PositionPowerDirac

/-!
# The CK extension of `x^s P_k`, and the Fischer decomposition of the CK-monogenics

[DSS92, III.2.2, pp. 312–316] studies the CK extensions of the building blocks `x^s P_k` of the
Fischer decomposition, `P_k` an inner spherical monogenic of degree `k` on `ℝ^m` (here `m = n`,
the spatial dimension of `CKPolynomial n`).  Two of its results are proved here.

* **Theorem 2.2.3 (i)** (p. 315): the homogeneous CK-monogenic polynomials of degree `d` are the
  direct sum `⨁_{s ≤ d} CK(x^s M_{d−s})` (`ckPositionMonogenicPiece_iSupIndep`,
  `iSup_ckPositionMonogenicPiece`).  The source's proof is the one given: CK is an isomorphism
  from `P_d` onto the degree-`d` CK-monogenics, and `P_d = ⨁_s x^s M_{d−s}` is the Fischer
  decomposition (`Polynomial/FischerDirectSum.lean`).  Part (ii), orthogonality in
  `L²(S^m)`, is proved in `Axial/CKFischerOrthogonality.lean`
  (`ckSphereInner_ckExtension_polynomialPositionPower_eq_zero_of_ne`).
  Together, (i) and (ii) are the Clifford-algebra-valued branching decomposition of monogenics,
  stated in this library's coefficient convention by transporting the Fischer direct sum along
  the degree-wise CK isomorphism, with its pieces orthogonal on the sphere; its classical
  `Cl_{0,m}`-valued form needs coefficients independent of the number of variables.
* **Theorem 2.2.1** (p. 312), **in series form**: for `M` homogeneous monogenic of degree `k`,

  `CK(x^s M) = ∑_{j ≤ s} (κ(s) κ(s−1) ⋯ κ(s−j+1) / j!) x₀^j x^{s−j} M`
  (`ckExtension_polynomialPositionPower`),

  where `κ(t)` is the constant of `D(x^t M) = −κ(t) x^{t−1} M`: `t` for even `t` and
  `t + 2k + n − 1` for odd `t` ([DSS92, II.1.12.1, Proposition 3], already in
  `Polynomial/PositionPowerDirac.lean`).  The proof reads the CK series `∑ (−x₀)^j/j! D^j f`
  off the iterates `D^j(x^s M) = (−1)^j κ(s) ⋯ κ(s−j+1) x^{s−j} M`, which vanish from `j = s + 1`
  on, so the extension is the partial series through order `s`.

The source writes the same polynomial as `X_k^s(x₀, x) P_k` with
`X_k^s = A_k^s r^s (C_s^μ(x₀/r) + (2k+m−1)/(s+2k+m−1) C_{s−1}^{μ+1}(x₀/r) x/r)`,
`μ = (m−1)/2 + k`, through Gegenbauer polynomials, obtained in polar coordinates.  That closed
form is proved in `CK/Gegenbauer.lean`
(`ckExtension_polynomialPositionPower_eq_ckGegenbauerExtension`), for `n + 2k ≥ 2`; the series
form here has no such restriction.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

variable {n : ℕ}

/-! ### The CK-monogenic Fischer pieces -/

/-- The `s`-th piece `CK(x^s M_{d−s})` of the degree-`d` CK-monogenic polynomials. -/
def ckPositionMonogenicPiece (n d : ℕ) (s : Fin (d + 1)) : Submodule ℝ (CKPolynomial n) :=
  (positionMonogenicPiece n d s).map ckExtensionRealLinearMap

/-- **The CK-monogenic Fischer pieces are independent**, for `0 < n`: the image of an independent
family under the injective CK extension. -/
theorem ckPositionMonogenicPiece_iSupIndep (hn : 0 < n) (d : ℕ) :
    iSupIndep (ckPositionMonogenicPiece n d) :=
  LinearMap.iSupIndep_map _ (ckExtensionRealLinearMap_injective n)
    (positionMonogenicPiece_iSupIndep hn d)

/-- **The CK-monogenic Fischer pieces span** the degree-`d` CK-monogenics, for `0 < n`
([DSS92, III.2.2, Theorem 2.2.3 (i), p. 315]). -/
theorem iSup_ckPositionMonogenicPiece (hn : 0 < n) (d : ℕ) :
    ⨆ s, ckPositionMonogenicPiece n d s = homogeneousCKMonogenicSubmodule n d := by
  simp only [ckPositionMonogenicPiece]
  rw [← Submodule.map_iSup, iSup_positionMonogenicPiece hn d]
  ext F
  simp only [Submodule.mem_map, Submodule.restrictScalars_mem, ckExtensionRealLinearMap_apply,
    mem_homogeneousCKMonogenicSubmodule]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨ckExtension_mem_homogeneous hf, ckDirac_ckExtension f⟩
  · rintro ⟨hh, hD⟩
    exact ⟨ckBoundaryEval F, ckBoundaryEval_mem_homogeneous hh,
      (eq_ckExtension_ckBoundaryEval_of_ckDirac_eq_zero F hD).symm⟩

/-! ### The Dirac iterates of `x^s M` -/

/-- **The Dirac iterates of `x^s M`**: `D^j(x^s M) = (−1)^j κ(s) κ(s−1) ⋯ κ(s−j+1) x^{s−j} M`
for `j ≤ s`. -/
theorem polynomialDiracIterate_polynomialPositionPower
    {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
    (hmono : PolynomialMonogenic M) {s j : ℕ} (hj : j ≤ s) :
    polynomialDiracIterate j (polynomialPositionPower s M) =
      ((-1) ^ j * ∏ i ∈ Finset.range j, positionPowerDiracConstant n k (s - i)) •
        polynomialPositionPower (s - j) M := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [polynomialDiracIterate_succ, ih (by omega), ← polynomialDiracLinearMap_apply, map_smul,
        polynomialDiracLinearMap_apply,
        show s - j = (s - (j + 1)) + 1 by omega,
        polynomialDirac_polynomialPositionPower_succ hM hmono, Finset.prod_range_succ,
        show s - (j + 1) + 1 = s - j by omega, smul_neg, smul_smul, pow_succ]
      rw [← neg_smul]
      congr 1
      ring

/-- `D^{s+1}(x^s M) = 0`. -/
theorem polynomialDiracIterate_succ_polynomialPositionPower
    {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
    (hmono : PolynomialMonogenic M) (s : ℕ) :
    polynomialDiracIterate (s + 1) (polynomialPositionPower s M) = 0 := by
  rw [polynomialDiracIterate_succ, polynomialDiracIterate_polynomialPositionPower hM hmono le_rfl,
    Nat.sub_self, polynomialPositionPower_zero, ← polynomialDiracLinearMap_apply, map_smul,
    polynomialDiracLinearMap_apply, hmono, smul_zero]

/-! ### The CK extension of `x^s M` -/

/-- The CK extension is the partial series through any order past which the Dirac iterates
vanish. -/
theorem ckExtension_eq_ckPartialSeries {f : CliffordPolynomial n} {N : ℕ}
    (h : polynomialDiracIterate (N + 1) f = 0) :
    ckExtension f = ckPartialSeries N f :=
  (ckExtension_unique f _ (ckDirac_partialSeries_eq_zero_of_iterate_succ_eq_zero N f h)
    (ckBoundaryEval_partialSeries N f)).symm

/-- A constant factor of the scalar multiplier comes out as a real multiple. -/
theorem ckScalarPolynomialMul_C_mul (c : ℝ) (q : MvPolynomial (Option (Fin n)) ℝ)
    (F : CKPolynomial n) :
    ckScalarPolynomialMul (MvPolynomial.C c * q) F = c • ckScalarPolynomialMul q F := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      change ckScalarPolynomialMul _ (CKPolynomial.tmul a p) =
        c • ckScalarPolynomialMul q (CKPolynomial.tmul a p)
      rw [ckScalarPolynomialMul_tmul, ckScalarPolynomialMul_tmul, mul_assoc, MvPolynomial.C_mul',
        CKPolynomial.tmul, CKPolynomial.tmul, TensorProduct.tmul_smul]
  | add F G hF hG => rw [map_add, map_add, hF, hG, smul_add]

/-- **The CK extension of `x^s P_k`** ([DSS92, III.2.2, Theorem 2.2.1, p. 312], in series form):
for `M` homogeneous monogenic of degree `k`,
`CK(x^s M) = ∑_{j ≤ s} (κ(s) ⋯ κ(s−j+1) / j!) x₀^j x^{s−j} M`. -/
theorem ckExtension_polynomialPositionPower
    {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
    (hmono : PolynomialMonogenic M) (s : ℕ) :
    ckExtension (polynomialPositionPower s M) =
      ∑ j ∈ Finset.range (s + 1),
        ((∏ i ∈ Finset.range j, positionPowerDiracConstant n k (s - i)) / (j.factorial : ℝ)) •
          ckScalarPolynomialMul (MvPolynomial.X none ^ j)
            (ckBoundaryLift (polynomialPositionPower (s - j) M)) := by
  rw [ckExtension_eq_ckPartialSeries
      (polynomialDiracIterate_succ_polynomialPositionPower hM hmono s), ckPartialSeries_eq_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ckSeriesTerm, ckSeriesScalar, ckScalarPolynomialMul_C_mul,
    polynomialDiracIterate_polynomialPositionPower hM hmono (by simpa [Nat.lt_succ_iff] using hj),
    LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, smul_smul, ckSeriesCoefficient_eq]
  congr 1
  have hf : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  have h1 : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h1, one_mul]

end CliffordAnalysis

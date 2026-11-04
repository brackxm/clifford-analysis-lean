/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HilbertRiesz

/-!
# The antipodal map and the inversion on `L²(S^{n−1}; Cl_{0,n})`

[DSS92, II.1.8.4, pp. 199–200]: the antipodal map `A f(ω) = f(−ω)` and the inversion
`I f(ω) = ω̄ f(ω̄)` of `L²(S^{n−1}; Cl_{0,n})`, with `A² = 1`, `I² = 1`, `I M² = M_{0,2}` and
`Q(k) = I P(k) I`, `P(k) = I Q(k) I`. Here `A` is the orthogonal action of `−1 ∈ O(n)`, and
`I = −Ω A` in terms of `Ω f = ω f` (`Spherical/OmegaMultiplication.lean`), since `ω̄ = −ω`.

## Main results

* `sphereAntipodalL2`, `sphereAntipodalL2_sphereAntipodalL2` — `A`, **`A² = 1`**.
* `sphereAntipodalL2_of_mem_sphericalMonogenicL2`, `sphereAntipodalL2_of_mem_sphericalMonogenicPositionL2`
  — **`A = (−1)ᵏ` on `M_k` and `(−1)^{k+1}` on `ω M_k`**: they consist of restrictions of
  homogeneous polynomials of degrees `k` and `k + 1`.
* `sphereAntipodalL2_spherePositionL2` — **`A Ω = −Ω A`**, checked on the pieces of the Hilbert sum.
* `sphereInversionL2`, `sphereInversionL2_sphereInversionL2`,
  `sphericalMonogenicPositionProjection_eq_sphereInversionL2`,
  `sphericalMonogenicProjection_eq_sphereInversionL2` — **`I = −Ω A`, `I² = 1`, `Q(k) = I P(k) I`,
  `P(k) = I Q(k) I`**, as in the source; `A` commutes with `P(k)` and `Q(k)`
  (`sphericalMonogenicProjection_sphereAntipodalL2`), and `I M² ⊆ M_{0,2}`
  (`sphereInversionL2_mem_hardyOuterL2`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-- **The antipodal map** `A f(ω) = f(−ω)` on `L²(S^{n−1}; Cl_{0,n})` [DSS92, II.1.8.4, p. 200]: the
action of `−1 ∈ O(n)`. -/
def sphereAntipodalL2 (n : ℕ) : CliffordSphereL2 n ≃ₗᵢ[ℝ] CliffordSphereL2 n :=
  sphereOrthogonalL2 (-1)

/-- **`A² = 1`.** -/
theorem sphereAntipodalL2_sphereAntipodalL2 (f : CliffordSphereL2 n) :
    sphereAntipodalL2 n (sphereAntipodalL2 n f) = f := by
  rw [sphereAntipodalL2, ← sphereOrthogonalL2_mul, neg_one_mul, neg_neg, sphereOrthogonalL2_one]

/-- `x ↦ −x` on polynomials: `P(−x) = (−1)ᵏ P(x)` for `P` homogeneous of degree `k`. -/
theorem orthogonalAction_neg_one_of_mem_homogeneous {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) :
    orthogonalAction (-1) P = ((-1 : ℝ) ^ k) • P := by
  apply cliffordPolynomialRealize_injective n
  funext x
  have hinv : (-1 : Matrix.orthogonalGroup (Fin n) ℝ)⁻¹ = -1 :=
    inv_eq_of_mul_eq_one_right (by rw [neg_one_mul, neg_neg])
  have hx : linearSubstMap (orthogonalMatrix (-1 : Matrix.orthogonalGroup (Fin n) ℝ)) x =
      (-1 : ℝ) • x := by
    funext j
    rw [linearSubstMap_apply]
    simp [orthogonalMatrix, Unitary.coe_neg, Matrix.neg_apply, Matrix.one_apply]
  rw [orthogonalAction_apply, hinv, cliffordPolynomialRealize_cliffordLinearSubst]
  simp only
  rw [hx, cliffordPolynomialRealize_smul_of_mem_homogeneous hP, map_smul]
  rfl

/-- **`A = (−1)ᵏ` on `M_k`.** -/
theorem sphereAntipodalL2_of_mem_sphericalMonogenicL2 {k : ℕ} {f : CliffordSphereL2 n}
    (hf : f ∈ sphericalMonogenicL2 n k) : sphereAntipodalL2 n f = ((-1 : ℝ) ^ k) • f := by
  obtain ⟨P, hP, rfl⟩ := hf
  rw [sphereAntipodalL2, sphereOrthogonalL2_sphereRestrictL2,
    orthogonalAction_neg_one_of_mem_homogeneous ((mem_homogeneousMonogenicSubmodule _).1 hP).1,
    map_smul]

/-- **`A = (−1)^{k+1}` on `ω M_k`.** -/
theorem sphereAntipodalL2_of_mem_sphericalMonogenicPositionL2 {k : ℕ} {f : CliffordSphereL2 n}
    (hf : f ∈ sphericalMonogenicPositionL2 n k) :
    sphereAntipodalL2 n f = ((-1 : ℝ) ^ (k + 1)) • f := by
  obtain ⟨P, ⟨M, hM, rfl⟩, rfl⟩ := hf
  change sphereOrthogonalL2 (-1) (sphereRestrictL2 n (polynomialPosition M)) =
    ((-1 : ℝ) ^ (k + 1)) • sphereRestrictL2 n (polynomialPosition M)
  rw [sphereOrthogonalL2_sphereRestrictL2,
    orthogonalAction_neg_one_of_mem_homogeneous
      (polynomialPosition_mem_homogeneous ((mem_homogeneousMonogenicSubmodule _).1 hM).1),
    map_smul]

/-- Two continuous linear maps agreeing on every piece `M_k`, `ω M_k` of the Hilbert sum agree. -/
theorem eq_of_forall_sphericalDiracPiece {F G : CliffordSphereL2 n →L[ℝ] CliffordSphereL2 n}
    (h : ∀ i, ∀ f ∈ sphericalDiracPiece n i, F f = G f) (f : CliffordSphereL2 n) : F f = G f := by
  have hH := sphericalDiracPiece_isHilbertSum (n := n)
  have hs := hasSum_starProjection_of_isHilbertSum hH f
  refine ((hs.mapL F).unique ?_)
  have hG := hs.mapL G
  exact hG.congr_fun fun i => h i _ (Submodule.starProjection_apply_mem _ _)

/-- **`A Ω = −Ω A`**: `(ω f)(−ω) = −ω f(−ω)`; on `M_k` both sides are `(−1)^{k+1} Ω f`, on `ω M_k`
both are `(−1)ᵏ Ω f`. -/
theorem sphereAntipodalL2_spherePositionL2 (f : CliffordSphereL2 n) :
    sphereAntipodalL2 n (spherePositionL2 n f) = -spherePositionL2 n (sphereAntipodalL2 n f) := by
  have h := eq_of_forall_sphericalDiracPiece
    (F := (sphereAntipodalL2 n).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (spherePositionL2 n).toContinuousLinearEquiv.toContinuousLinearMap)
    (G := -((spherePositionL2 n).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (sphereAntipodalL2 n).toContinuousLinearEquiv.toContinuousLinearMap)) (fun i g hg => ?_) f
  · simpa using h
  cases i with
  | inl k =>
    have hΩ : spherePositionL2 n g ∈ sphericalMonogenicPositionL2 n k := by
      rw [← map_spherePositionL2_sphericalMonogenicL2 k]; exact ⟨g, hg, rfl⟩
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, neg_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe]
    rw [sphereAntipodalL2_of_mem_sphericalMonogenicPositionL2 hΩ,
      sphereAntipodalL2_of_mem_sphericalMonogenicL2 hg, map_smul, pow_succ]
    module
  | inr k =>
    have hΩ : spherePositionL2 n g ∈ sphericalMonogenicL2 n k := by
      rw [← map_spherePositionL2_sphericalMonogenicPositionL2 k]; exact ⟨g, hg, rfl⟩
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, neg_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe]
    rw [sphereAntipodalL2_of_mem_sphericalMonogenicL2 hΩ,
      sphereAntipodalL2_of_mem_sphericalMonogenicPositionL2 hg, map_smul, pow_succ]
    module

/-- `A` commutes with `P(k)`: it maps `M_k` onto itself. -/
theorem sphericalMonogenicProjection_sphereAntipodalL2 (k : ℕ) (f : CliffordSphereL2 n) :
    sphericalMonogenicProjection n k (sphereAntipodalL2 n f) =
      sphereAntipodalL2 n (sphericalMonogenicProjection n k f) := by
  refine starProjection_linearIsometryEquiv_apply _ (le_antisymm ?_ fun g hg => ?_) f
  · rintro _ ⟨g, hg, rfl⟩
    change sphereAntipodalL2 n g ∈ _
    rw [sphereAntipodalL2_of_mem_sphericalMonogenicL2 hg]
    exact Submodule.smul_mem _ _ hg
  · refine ⟨sphereAntipodalL2 n g, ?_, sphereAntipodalL2_sphereAntipodalL2 g⟩
    rw [sphereAntipodalL2_of_mem_sphericalMonogenicL2 hg]
    exact Submodule.smul_mem _ _ hg

/-- `A` commutes with `Q(k)`: it maps `ω M_k` onto itself. -/
theorem sphericalMonogenicPositionProjection_sphereAntipodalL2 (k : ℕ) (f : CliffordSphereL2 n) :
    sphericalMonogenicPositionProjection n k (sphereAntipodalL2 n f) =
      sphereAntipodalL2 n (sphericalMonogenicPositionProjection n k f) := by
  refine starProjection_linearIsometryEquiv_apply _ (le_antisymm ?_ fun g hg => ?_) f
  · rintro _ ⟨g, hg, rfl⟩
    change sphereAntipodalL2 n g ∈ _
    rw [sphereAntipodalL2_of_mem_sphericalMonogenicPositionL2 hg]
    exact Submodule.smul_mem _ _ hg
  · refine ⟨sphereAntipodalL2 n g, ?_, sphereAntipodalL2_sphereAntipodalL2 g⟩
    rw [sphereAntipodalL2_of_mem_sphericalMonogenicPositionL2 hg]
    exact Submodule.smul_mem _ _ hg

/-- **The inversion on `L²(S^{n−1}; Cl_{0,n})`**, `I f(ω) = ω̄ f(ω̄) = −ω f(−ω)`
[DSS92, II.1.8.4, (1.30), p. 199]: `I = −Ω A`, a unitary operator. -/
def sphereInversionL2 (n : ℕ) : CliffordSphereL2 n ≃ₗᵢ[ℝ] CliffordSphereL2 n :=
  ((sphereAntipodalL2 n).trans (spherePositionL2 n)).trans (LinearIsometryEquiv.neg ℝ)

theorem sphereInversionL2_apply (f : CliffordSphereL2 n) :
    sphereInversionL2 n f = -spherePositionL2 n (sphereAntipodalL2 n f) :=
  rfl

/-- **`I² = 1`** [DSS92, II.1.8.4, p. 200]: `(Ω A)² = −Ω² A² = 1`. -/
theorem sphereInversionL2_sphereInversionL2 (f : CliffordSphereL2 n) :
    sphereInversionL2 n (sphereInversionL2 n f) = f := by
  rw [sphereInversionL2_apply, sphereInversionL2_apply, map_neg, map_neg, neg_neg,
    sphereAntipodalL2_spherePositionL2, map_neg, sphereAntipodalL2_sphereAntipodalL2,
    spherePositionL2_spherePositionL2, neg_neg]

/-- **`Q(k) = I P(k) I`** [DSS92, II.1.8.4, p. 200]. -/
theorem sphericalMonogenicPositionProjection_eq_sphereInversionL2 (k : ℕ) (f : CliffordSphereL2 n) :
    sphericalMonogenicPositionProjection n k f =
      sphereInversionL2 n (sphericalMonogenicProjection n k (sphereInversionL2 n f)) := by
  rw [sphereInversionL2_apply, sphereInversionL2_apply, map_neg, map_neg, map_neg, neg_neg,
    ← sphericalMonogenicProjection_sphereAntipodalL2, sphereAntipodalL2_spherePositionL2,
    sphereAntipodalL2_sphereAntipodalL2, map_neg, map_neg,
    sphericalMonogenicPositionProjection_eq_neg]

/-- **`P(k) = I Q(k) I`** [DSS92, II.1.8.4, p. 200]. -/
theorem sphericalMonogenicProjection_eq_sphereInversionL2 (k : ℕ) (f : CliffordSphereL2 n) :
    sphericalMonogenicProjection n k f =
      sphereInversionL2 n (sphericalMonogenicPositionProjection n k (sphereInversionL2 n f)) := by
  rw [sphereInversionL2_apply, sphereInversionL2_apply, map_neg, map_neg, map_neg, neg_neg,
    ← sphericalMonogenicPositionProjection_sphereAntipodalL2, sphereAntipodalL2_spherePositionL2,
    sphereAntipodalL2_sphereAntipodalL2, map_neg, map_neg, sphericalMonogenicProjection_eq_neg]

/-- **`I` exchanges the Hardy spaces**: `I M² = M_{0,2}` [DSS92, II.1.8.4, p. 199]; `A` preserves
`M²` and `Ω` maps it onto `M_{0,2}`. -/
theorem sphereInversionL2_mem_hardyOuterL2 {f : CliffordSphereL2 n} (hf : f ∈ hardyL2 n) :
    sphereInversionL2 n f ∈ hardyOuterL2 n := by
  rw [sphereInversionL2_apply]
  refine Submodule.neg_mem _ ?_
  rw [← map_spherePositionL2_hardyL2]
  refine ⟨sphereAntipodalL2 n f, ?_, rfl⟩
  have hclosed : IsClosed (SetLike.coe ((hardyL2 n).comap
      ((sphereAntipodalL2 n).toLinearEquiv : CliffordSphereL2 n →ₗ[ℝ] CliffordSphereL2 n))) :=
    isClosed_hardyL2.preimage (sphereAntipodalL2 n).continuous
  have hle : hardyL2 n ≤ (hardyL2 n).comap
      ((sphereAntipodalL2 n).toLinearEquiv : CliffordSphereL2 n →ₗ[ℝ] _) :=
    Submodule.topologicalClosure_minimal _ (iSup_le fun k g hg => by
      change sphereAntipodalL2 n g ∈ hardyL2 n
      rw [sphereAntipodalL2_of_mem_sphericalMonogenicL2 hg]
      exact Submodule.smul_mem _ _ (sphericalMonogenicL2_le_hardyL2 k hg)) hclosed
  exact hle hf

end CliffordAnalysis

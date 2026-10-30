/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.SphereFluxPairing
public import CliffordAnalysis.AnalyticFunctional.AnalyticFunctionalsSphere
public import CliffordAnalysis.AnalyticFunctional.SphereGermLimit

/-!
# The inner product on the analytic functions on the sphere

[BDS82, 28.10–28.11, pp. 222–224]: the inner product `(f, g)_S = ∫_{S^n} f̄ dσ g` on `a(S^n)`
(28.10), its representation as a flux of the Cauchy–Kowalewski extensions through a sphere about
`S^n` (28.11.1, (28.5)), its positivity (28.11.1), and its expansion through the surface spherical
monogenics (28.11.2); `ℝ^{n+1}` with `Cl_{0,n+1}`, the normalizing constant `−1/ω_{m+1}` dropped.

* `SmoothMonogenicAt.involute`, `SmoothMonogenicAt.cliffordConj` — the main involution keeps left
  monogenicity, and the Clifford conjugate of a left monogenic function is right monogenic.
* `ballFluxMul_conj_smoothInversion_eq_sphereInner` — **(28.5)** [BDS82, 28.11.1]: for `f`, `g`
  monogenic on `1 − ε < |x| < 1 + ε`, `∫_{|y| = R} f̃ dσ_y g = ∫_{S^n} f̄ g dS` for every
  `1/(1 + ε) < R < 1 + ε`, with `f̃ = (I* f)‾` the conjugate Kelvin inversion: right monogenic,
  and `f̄ ω̄` on `S^n`, the Cauchy–Kowalewski extension of the source's `f̃`. Cauchy's theorem on a
  shell (`ballFluxMul_eq_ballFluxMul_of_monogenicOnNhd`) moves the sphere to `R = 1`, where
  `ballFluxMul_conj_eq_smul_sphereInner` applies.
* `cliffordScalarCoord_sphereInner_self` — **positivity** [BDS82, 28.11.1]: `[(f, f)_S]₀ ≥ 0`,
  with equality only if `f` vanishes on the annulus (`eqOn_of_sphere_annulus`).
* `exists_hasSum_sphereRestrictL2_of_expansion` — a geometric expansion of 28.7 converges
  uniformly, hence in `L²(S^n; Cl_{0,n+1})`, to the class of its sum.
* `hasSum_sphereInner_of_expansion`, `exists_hasSum_sphereInner_of_isStereographicAnalytic` —
  **28.11.2**: `(f, g)_S = ∑ₖ (Pₖ f, Pₖ g)_S + ∑ₖ (Qₖ f, Qₖ g)_S`, Clifford-valued, through the
  Clifford-valued Parseval identity (`hasSum_cliffordSphereInnerL2_sphericalMonogenicProjection`)
  and the uniqueness of the monogenic expansion in `L²`
  (`sphericalMonogenicProjection_eq_of_hasSum`).

## Deviations from the source

(28.5) is stated on spheres `|y| = R` about the origin, not on the boundary of an arbitrary open
`Ω ∋ 0` with `C¹` boundary in the annulus; `f̃` is given explicitly as `(I* f)‾`. The orthogonality
relations of 28.11.2 enter through the `L²` theory rather than as the source's limits of fluxes
over large spheres. The constant `−1/ω_{m+1}` is dropped throughout, as in
`Hardy/SphereFluxPairing.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

/-- **The main involution preserves monogenicity**: `D(f̂) = −(D f)^`, since `êᵢ = −eᵢ`. -/
theorem SmoothMonogenicAt.involute {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hf : SmoothMonogenicAt f x) :
    SmoothMonogenicAt (fun y => CliffordAlgebra.involute (f y)) x := by
  have hd := hf.1.differentiableAt (by simp)
  refine ⟨?_, ?_⟩
  · change ContDiffAt ℝ ∞ (cliffordCoordinates fun y =>
      (CliffordAlgebra.involute (Q := euclideanQuadraticForm n)).toLinearMap (f y)) x
    rw [cliffordCoordinates_comp_linearMap]
    exact (cliffordCoordinateMap _).contDiff.contDiffAt.comp x hf.1
  · have hp : ∀ i, smoothPartial i (fun y => CliffordAlgebra.involute (f y)) x =
        CliffordAlgebra.involute (smoothPartial i f x) := fun i =>
      smoothPartial_comp_linearMap_apply i
        (CliffordAlgebra.involute (Q := euclideanQuadraticForm n)).toLinearMap hd
    have h2 := hf.2
    simp only [smoothDirac, smul_eq_mul] at h2 ⊢
    simp_rw [hp]
    have : ∀ i, CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
        CliffordAlgebra.involute (smoothPartial i f x) = -CliffordAlgebra.involute
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
            smoothPartial i f x) := fun i => by
      rw [map_mul, CliffordAlgebra.involute_ι, neg_mul, neg_neg]
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_neg_distrib, ← map_sum, h2, map_zero,
      neg_zero]

/-- **The Clifford conjugate of a left monogenic function is right monogenic**:
`f̄ = (f̂)~`, the reverse of the involute. -/
theorem SmoothMonogenicAt.cliffordConj {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hf : SmoothMonogenicAt f x) :
    SmoothRightMonogenicAt (fun y => cliffordConj (f y)) x := by
  have h := smoothRightMonogenicAt_smoothReverse_iff.2 hf.involute
  convert h using 1
  funext y
  rfl

/-- The norm of a point of the annulus `a < |x| < b`. -/
theorem euclideanNorm_of_mem_euclideanAnnulus {a b : ℝ} {x : EuclideanPoint (n + 1)}
    (hx : x ∈ euclideanAnnulus 0 a b) : a < euclideanNorm x ∧ euclideanNorm x < b := by
  simpa [euclideanAnnulus] using hx

/-- **The inner product on `a(S^n)` as a flux of the Cauchy–Kowalewski extensions**
[BDS82, 28.10–28.11.1, (28.5), pp. 222–223]: for `f`, `g` monogenic on
`1 − ε < |x| < 1 + ε`, `0 < ε < 1`, and every sphere `|y| = R`, `1/(1 + ε) < R < 1 + ε`,
`∫_{|y| = R} f̃ dσ_y g = ∫_{S^n} f̄ g dS`, where `f̃ = (I* f)‾` is the Clifford conjugate of the
Kelvin inversion of `f`, right monogenic, and equal to `f̄ ω̄` on `S^n`, i.e. the
Cauchy–Kowalewski extension of the source's `f̃`. -/
theorem ballFluxMul_conj_smoothInversion_eq_sphereInner {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f (euclideanAnnulus 0 (1 - ε) (1 + ε)))
    (hg : SmoothMonogenicOnNhd g (euclideanAnnulus 0 (1 - ε) (1 + ε)))
    {R : ℝ} (hR1 : (1 + ε)⁻¹ < R) (hR2 : R < 1 + ε) :
    ballFluxMul 0 R (fun y => cliffordConj (smoothInversion f y)) g =
      euclideanCliffordCoordinateEquiv (n + 1) (sphereInner
        (fun u : unitSphere (n + 1) => f (euclideanSpaceEquiv (n + 1) u))
        fun u => g (euclideanSpaceEquiv (n + 1) u)) := by
  have hεi : 1 - ε < (1 + ε)⁻¹ := by
    rw [lt_inv_comm₀ (by linarith) (by linarith)]
    rw [inv_eq_one_div, lt_div_iff₀ (by linarith)]
    nlinarith
  have hεi1 : (1 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hεi0 : 0 < (1 + ε)⁻¹ := inv_pos.2 (by linarith)
  obtain ⟨U, hUdef⟩ : ∃ U : Set (EuclideanPoint (n + 1)),
      U = euclideanAnnulus 0 (1 + ε)⁻¹ (1 + ε) := ⟨_, rfl⟩
  have hU : IsOpen U := hUdef ▸ isOpen_euclideanAnnulus _ _ _
  have hUA : U ⊆ euclideanAnnulus 0 (1 - ε) (1 + ε) := fun x hx => by
    rw [hUdef] at hx
    have := euclideanNorm_of_mem_euclideanAnnulus hx
    exact ⟨by rw [sub_zero]; linarith [this.1], by rw [sub_zero]; exact this.2⟩
  have hφ : SmoothRightMonogenicOnNhd (fun y => cliffordConj (smoothInversion f y)) U := by
    intro y hy
    rw [hUdef] at hy
    obtain ⟨hy1, hy2⟩ := euclideanNorm_of_mem_euclideanAnnulus hy
    have hy0 : y ≠ 0 := fun h => by
      rw [h] at hy1
      have : euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 := by
        simp [euclideanNorm, euclideanNormSq]
      linarith
    have hpos : 0 < euclideanNorm y := hεi0.trans hy1
    have hJ : inversionMap y ∈ euclideanAnnulus 0 (1 - ε) (1 + ε) := by
      show 1 - ε < euclideanNorm (inversionMap y - 0) ∧ euclideanNorm (inversionMap y - 0) < 1 + ε
      rw [sub_zero, euclideanNorm_inversionMap]
      constructor
      · rw [lt_inv_comm₀ (by linarith) hpos]
        calc euclideanNorm y < 1 + ε := hy2
          _ < (1 - ε)⁻¹ := by
            rw [lt_inv_comm₀ (by linarith) (by linarith)]
            exact hεi
      · rw [inv_lt_comm₀ hpos (by linarith)]
        exact hy1
    exact (hf.smoothInversion y ⟨hy0, hJ⟩).cliffordConj
  have hgU : SmoothMonogenicOnNhd g U := hg.mono hUA
  have hsub : ∀ {R₁ R₂ : ℝ}, (1 + ε)⁻¹ < R₁ → R₂ < 1 + ε →
      euclideanClosedAnnulus 0 R₁ R₂ ⊆ U := fun h1 h2 x hx => by
    rw [hUdef]
    exact ⟨lt_of_lt_of_le h1 hx.1, lt_of_le_of_lt hx.2 h2⟩
  have hR : ballFluxMul 0 R (fun y => cliffordConj (smoothInversion f y)) g =
      ballFluxMul 0 1 (fun y => cliffordConj (smoothInversion f y)) g := by
    rcases le_total R 1 with h | h
    · exact (ballFluxMul_eq_ballFluxMul_of_monogenicOnNhd hU (hεi0.trans hR1) h
        (hsub hR1 (by linarith)) hφ hgU).symm
    · exact ballFluxMul_eq_ballFluxMul_of_monogenicOnNhd hU one_pos h
        (hsub hεi1 hR2) hφ hgU
  have h1 : ballFluxMul 0 1 (fun y => cliffordConj (smoothInversion f y)) g =
      ballFluxMul 0 1 (fun y => cliffordConj (f y) *
        cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) y)) g := by
    unfold ballFluxMul
    congr 1
    funext u
    have hu : euclideanNormSq (euclideanSpaceEquiv (n + 1) u) = 1 :=
      euclideanNormSq_euclideanSpaceEquiv_unitSphere u
    have hJ : inversionMap (euclideanSpaceEquiv (n + 1) u) = euclideanSpaceEquiv (n + 1) u := by
      funext j; simp [inversionMap, hu]
    simp only [zero_add, one_smul, cliffordCoordinates_apply, smoothInversion, hJ,
      cauchyKernel_eq_ι_of_normSq_eq_one hu, cliffordConj_mul]
  rw [hR, h1, ballFluxMul_conj_eq_smul_sphereInner, one_pow, one_smul]
  simp only [one_smul]

/-- **A geometric expansion converges in `L²`** to the class of its sum: if
`f|_S = ∑ₖ (Aₖ|_S + (x Bₖ)|_S)` pointwise with `|Aₖ|_S|, |(x Bₖ)|_S| ≤ C rᵏ`, `r < 1`, then
`f|_S` is continuous and its class is `∑ₖ ([Aₖ|_S] + [(x Bₖ)|_S])` in `L²(S^n; Cl_{0,n+1})`. -/
theorem exists_hasSum_sphereRestrictL2_of_expansion
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {A B : ℕ → CliffordPolynomial (n + 1)} {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hb : ∀ k (u : unitSphere (n + 1)),
      ‖euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (A k) u)‖ ≤ C * r ^ k ∧
      ‖euclideanCliffordCoordinateEquiv (n + 1)
        (sphereRestrict (n + 1) (polynomialPosition (B k)) u)‖ ≤ C * r ^ k)
    (hsum : ∀ u : unitSphere (n + 1), HasSum (fun k =>
      euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (A k) u) +
      euclideanCliffordCoordinateEquiv (n + 1)
        (sphereRestrict (n + 1) (polynomialPosition (B k)) u))
      (cliffordCoordinates f (euclideanSpaceEquiv (n + 1) u))) :
    ∃ hc : Continuous (sphereCoordinates fun u : unitSphere (n + 1) =>
        f (euclideanSpaceEquiv (n + 1) u)),
      HasSum (fun k => sphereRestrictL2 (n + 1) (A k) +
          sphereRestrictL2 (n + 1) (polynomialPosition (B k)))
        (sphereContinuousL2 (n + 1) ⟨_, hc⟩) := by
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ → C(unitSphere (n + 1), EuclideanCliffordCoordinates (n + 1)),
      T = fun k => sphereRestrictCoord (n + 1) (A k + polynomialPosition (B k)) := ⟨_, rfl⟩
  have hu0 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1))) ∈ unitSphere (n + 1) := by
    simp
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hb 0 ⟨_, hu0⟩).1
    simpa using h
  have hTb : ∀ k, ‖T k‖ ≤ 2 * C * r ^ k := fun k => by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun u => ?_
    rw [hTdef, sphereRestrictCoord_apply, sphereCoordinates_apply, map_add, Pi.add_apply, map_add]
    linarith [norm_add_le
      (euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (A k) u))
      (euclideanCliffordCoordinateEquiv (n + 1)
        (sphereRestrict (n + 1) (polynomialPosition (B k)) u)), (hb k u).1, (hb k u).2]
  have hTs : Summable T := Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hr0 hr1).mul_left (2 * C)) fun k => by
      simpa [mul_assoc] using hTb k
  have hval : ∀ u, (∑' k, T k) u = cliffordCoordinates f (euclideanSpaceEquiv (n + 1) u) :=
    fun u => by
      have h := hTs.hasSum.map (ContinuousMap.evalCLM ℝ u) (ContinuousMap.evalCLM ℝ u).continuous
      refine h.unique ?_
      convert hsum u using 2 with k
      simp [hTdef, sphereRestrictCoord_apply, sphereCoordinates_apply, map_add]
  have hc : Continuous (sphereCoordinates fun u : unitSphere (n + 1) =>
      f (euclideanSpaceEquiv (n + 1) u)) := by
    convert (∑' k, T k).continuous using 1
    funext u
    rw [hval u]
    rfl
  refine ⟨hc, ?_⟩
  have h := hTs.hasSum.map (sphereContinuousL2 (n + 1)) (sphereContinuousL2 (n + 1)).continuous
  have hΦ : (∑' k, T k) = ⟨_, hc⟩ := ContinuousMap.ext fun u => by rw [hval u]; rfl
  rw [hΦ] at h
  convert h using 2 with k
  simp only [Function.comp_apply, hTdef, ← map_add]
  rfl

/-- The pairing of restricted polynomials through their classes. -/
theorem cliffordSphereInnerL2_sphereRestrictL2 (P Q : CliffordPolynomial n) :
    cliffordSphereInnerL2 (sphereRestrictL2 n P) (sphereRestrictL2 n Q) =
      sphereInner (sphereRestrict n P) (sphereRestrict n Q) :=
  cliffordSphereInnerL2_sphereContinuousL2 (continuous_sphereCoordinates_sphereRestrict P)
    (continuous_sphereCoordinates_sphereRestrict Q)

/-- **The inner product of analytic functions through their expansions** [BDS82, 28.11.2,
pp. 223–224]: if `f|_S = ∑ₖ (Pₖ f + Qₖ f)` and `g|_S = ∑ₖ (Pₖ g + Qₖ g)` with
`Pₖ = Aₖ|_S`, `Qₖ = (x Bₖ)|_S`, `Aₖ, Bₖ ∈ M_k`, and geometric bounds, then
`(f, g)_S = ∑ₖ (Pₖ f, Pₖ g)_S + ∑ₖ (Qₖ f, Qₖ g)_S`, Clifford-valued, the cross terms vanishing
by the orthogonality of spherical monogenics. -/
theorem hasSum_sphereInner_of_expansion
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {A B A' B' : ℕ → CliffordPolynomial (n + 1)}
    (hAB : ∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hAB' : ∀ k, A' k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B' k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    {C r C' r' : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hr0' : 0 ≤ r') (hr1' : r' < 1)
    (hb : ∀ k (u : unitSphere (n + 1)),
      ‖euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (A k) u)‖ ≤ C * r ^ k ∧
      ‖euclideanCliffordCoordinateEquiv (n + 1)
        (sphereRestrict (n + 1) (polynomialPosition (B k)) u)‖ ≤ C * r ^ k)
    (hb' : ∀ k (u : unitSphere (n + 1)),
      ‖euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (A' k) u)‖ ≤ C' * r' ^ k ∧
      ‖euclideanCliffordCoordinateEquiv (n + 1)
        (sphereRestrict (n + 1) (polynomialPosition (B' k)) u)‖ ≤ C' * r' ^ k)
    (hsum : ∀ u : unitSphere (n + 1), HasSum (fun k =>
      euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (A k) u) +
      euclideanCliffordCoordinateEquiv (n + 1)
        (sphereRestrict (n + 1) (polynomialPosition (B k)) u))
      (cliffordCoordinates f (euclideanSpaceEquiv (n + 1) u)))
    (hsum' : ∀ u : unitSphere (n + 1), HasSum (fun k =>
      euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (A' k) u) +
      euclideanCliffordCoordinateEquiv (n + 1)
        (sphereRestrict (n + 1) (polynomialPosition (B' k)) u))
      (cliffordCoordinates g (euclideanSpaceEquiv (n + 1) u))) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv (n + 1)
        (sphereInner (sphereRestrict (n + 1) (A k)) (sphereRestrict (n + 1) (A' k)) +
          sphereInner (sphereRestrict (n + 1) (polynomialPosition (B k)))
            (sphereRestrict (n + 1) (polynomialPosition (B' k)))))
      (euclideanCliffordCoordinateEquiv (n + 1) (sphereInner
        (fun u : unitSphere (n + 1) => f (euclideanSpaceEquiv (n + 1) u))
        fun u => g (euclideanSpaceEquiv (n + 1) u))) := by
  obtain ⟨hcf, hF⟩ := exists_hasSum_sphereRestrictL2_of_expansion hr0 hr1 hb hsum
  obtain ⟨hcg, hG⟩ := exists_hasSum_sphereRestrictL2_of_expansion hr0' hr1' hb' hsum'
  have hmem : ∀ (A B : ℕ → CliffordPolynomial (n + 1)),
      (∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
        B k ∈ homogeneousMonogenicSubmodule (n + 1) k) →
      (∀ k, sphereRestrictL2 (n + 1) (A k) ∈ sphericalMonogenicL2 (n + 1) k) ∧
        ∀ k, sphereRestrictL2 (n + 1) (polynomialPosition (B k)) ∈
          sphericalMonogenicPositionL2 (n + 1) k := fun A B h =>
    ⟨fun k => Submodule.mem_map_of_mem (h k).1,
      fun k => Submodule.mem_map_of_mem (Submodule.mem_map_of_mem (h k).2)⟩
  obtain ⟨ha, hb₂⟩ := hmem A B hAB
  obtain ⟨ha', hb₂'⟩ := hmem A' B' hAB'
  have hP := hasSum_cliffordSphereInnerL2_sphericalMonogenicProjection
    (sphereContinuousL2 (n + 1) ⟨_, hcf⟩) (sphereContinuousL2 (n + 1) ⟨_, hcg⟩)
  rw [cliffordSphereInnerL2_sphereContinuousL2] at hP
  convert hP using 2 with k
  rw [(sphericalMonogenicProjection_eq_of_hasSum ha hb₂ hF k).1,
    (sphericalMonogenicProjection_eq_of_hasSum ha hb₂ hF k).2,
    (sphericalMonogenicProjection_eq_of_hasSum ha' hb₂' hG k).1,
    (sphericalMonogenicProjection_eq_of_hasSum ha' hb₂' hG k).2,
    cliffordSphereInnerL2_sphereRestrictL2, cliffordSphereInnerL2_sphereRestrictL2]

/-- The trace on the sphere of a function monogenic on an open set containing it is continuous. -/
theorem continuous_sphereCoordinates_of_smoothMonogenicOnNhd
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))}
    (hSU : ∀ x, euclideanNormSq x = 1 → x ∈ U) (hf : SmoothMonogenicOnNhd f U) :
    Continuous (sphereCoordinates fun u : unitSphere (n + 1) =>
      f (euclideanSpaceEquiv (n + 1) u)) :=
  continuous_iff_continuousAt.2 fun u =>
    ContinuousAt.comp (g := cliffordCoordinates f)
      ((hf _ (hSU _ (euclideanNormSq_euclideanSpaceEquiv_unitSphere u))).1.continuousAt)
      ((euclideanSpaceEquiv (n + 1)).continuous.comp continuous_subtype_val).continuousAt

/-- **The inner product on `a(S^n)` is positive definite** [BDS82, 28.11.1, p. 223], `n ≥ 1`:
for `f` monogenic on `1 − ε < |x| < 1 + ε`, `0 < ε ≤ 1`, the scalar part of `(f, f)_S` is
`∫_{S^n} |f|² dS ≥ 0`, and it vanishes only if `f` vanishes on the whole annulus. -/
theorem cliffordScalarCoord_sphereInner_self (hn : n ≠ 0) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f (euclideanAnnulus 0 (1 - ε) (1 + ε))) :
    0 ≤ cliffordScalarCoord (n + 1) (sphereInner
        (fun u : unitSphere (n + 1) => f (euclideanSpaceEquiv (n + 1) u))
        fun u => f (euclideanSpaceEquiv (n + 1) u)) ∧
      (cliffordScalarCoord (n + 1) (sphereInner
        (fun u : unitSphere (n + 1) => f (euclideanSpaceEquiv (n + 1) u))
        fun u => f (euclideanSpaceEquiv (n + 1) u)) = 0 ↔
        EqOn f 0 (euclideanAnnulus 0 (1 - ε) (1 + ε))) := by
  have hc := continuous_sphereCoordinates_of_smoothMonogenicOnNhd
    (fun x hx => mem_euclideanAnnulus_of_euclideanNormSq_eq_one hε0 hx) hf
  rw [← sphereScalarInner_eq_cliffordScalarCoord_sphereInner hc hc]
  refine ⟨sphereScalarInner_self_nonneg _, ?_⟩
  rw [sphereScalarInner_self_eq_zero_iff hc]
  constructor
  · intro h0
    have h := eqOn_of_sphere_annulus (by omega) (g := fun _ => 0) (R₁ := 1 - ε) (R₂ := 1 + ε)
      (R₁' := 1 - ε) (R₂' := 1 + ε) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) hf (fun _ _ => smoothMonogenicAt_zero)
      (fun x hx => by
        obtain ⟨v, rfl⟩ := exists_euclideanSpaceEquiv_sphere_eq hx
        exact congrFun h0 ⟨v.1, v.2⟩)
    simp only [max_self, min_self] at h
    exact h
  · intro h0
    funext u
    exact h0 (mem_euclideanAnnulus_of_euclideanNormSq_eq_one hε0
      (euclideanNormSq_euclideanSpaceEquiv_unitSphere u))

/-- **28.11.2 for analytic functions** [BDS82, 28.11.2, pp. 223–224], `n + 1 ≥ 3`: for `f`, `g`
analytic on the sphere there are expansions `f|_S = ∑ₖ (Aₖ + x Bₖ)|_S`, `g|_S = ∑ₖ (A'ₖ + x B'ₖ)|_S`
of 28.7 for which `(f, g)_S = ∑ₖ ((Aₖ|_S, A'ₖ|_S)_S + ((x Bₖ)|_S, (x B'ₖ)|_S)_S)`. -/
theorem exists_hasSum_sphereInner_of_isStereographicAnalytic (hn : 2 ≤ n)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsStereographicAnalytic f) (hg : IsStereographicAnalytic g) :
    ∃ A B A' B' : ℕ → CliffordPolynomial (n + 1),
      (∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
        B k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
        A' k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
        B' k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      HasSum (fun k => euclideanCliffordCoordinateEquiv (n + 1)
          (sphereInner (sphereRestrict (n + 1) (A k)) (sphereRestrict (n + 1) (A' k)) +
            sphereInner (sphereRestrict (n + 1) (polynomialPosition (B k)))
              (sphereRestrict (n + 1) (polynomialPosition (B' k)))))
        (euclideanCliffordCoordinateEquiv (n + 1) (sphereInner
          (fun u : unitSphere (n + 1) => f (euclideanSpaceEquiv (n + 1) u))
          fun u => g (euclideanSpaceEquiv (n + 1) u))) := by
  obtain ⟨A, B, hAB, ⟨C, r, hr0, hr1, hb⟩, hsum⟩ :=
    exists_hasSum_sphereRestrict_of_isStereographicAnalytic hn hf
  obtain ⟨A', B', hAB', ⟨C', r', hr0', hr1', hb'⟩, hsum'⟩ :=
    exists_hasSum_sphereRestrict_of_isStereographicAnalytic hn hg
  exact ⟨A, B, A', B', fun k => ⟨(hAB k).1, (hAB k).2, (hAB' k).1, (hAB' k).2⟩,
    hasSum_sphereInner_of_expansion hAB hAB' hr0.le hr1 hr0'.le hr1' hb hb' hsum hsum'⟩

end CliffordAnalysis

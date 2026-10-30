/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierBorelCoefficients
public import CliffordAnalysis.FunctionTheory.OuterBasis
public import CliffordAnalysis.Transform.FourierBorelAnnulus
public import CliffordAnalysis.FunctionTheory.TaylorCoefficientFlux
public import CliffordAnalysis.Harmonic.SphericalExpansion

/-!
# The residue at a point through Taylor and Laurent coefficients

[DSS92, IV.6.3, Theorem 6.3.1, p. 385]: for `g` monogenic near a point and `f` monogenic near it except at
the point, the residue `∫_{|y|=r} g dσ f` is `∑ d_α c_α`, the Taylor coefficients of `g` paired with the
Laurent coefficients of `f` in dual bases, "by the orthogonality relations for spherical monogenics". Here,
about the origin of `ℝ^{n+1}`, first with `g` right and `f` left monogenic:

* `hasSum_ballFluxMul_of_hasSum_right` — a flux term by term in its second argument.
* `ballFluxMul_inner_outer_eq_ite` — **the orthogonality relations**: for `G` entire right monogenic,
  homogeneous of degree `j`, and `Q` an outer spherical monogenic of order `k`,
  `∫_{|y|=R} G dσ Q = 0` for `j ≠ k`, and does not depend on `R` for `j = k`; for `A` entire left monogenic,
  `∫_{|y|=R} G dσ A = 0` (Cauchy's theorem).
* `hasSum_ballFluxMul_residue` — **the residue as a sum of pairings**: if `g = ∑_j G_j` and
  `f = ∑_k (A_k + Q_k)` on the sphere `|y| = r`, normally, then `∫_{|y|=r} g dσ f = ∑_k ∫_{|y|=1} G_k dσ Q_k`.
* `hasSum_ballFluxMul_residue_laurent` — the same with the Laurent series of `f` monogenic on
  `0 < |x| < R` (`exists_hasSum_laurent_punctured_ball`): `Q_k = I* B_k`, the singular part.

* `hasSum_ballFluxMul_residue_coeff` — **the source's `∑ d_α c_α`**: with `I* B_k = ∑ᵢ ∂_{i₁} ⋯ ∂_{iₖ} E c_{k,i}`
  ([BDS82, 12.1.6], `exists_eq_sum_cauchyKernelPartial_of_isOuterSphericalMonogenic`), the pairings are
  `ballFluxMul_cauchyKernelPartial_right_eq_ite`, and
  `∫_{|y|=r} g dσ f = ∑_k ∑ᵢ (−1)^{k+1} σ(Sⁿ) ∂_{i₁} ⋯ ∂_{iₖ} G_k(0) c_{k,i}`: the Taylor coefficients of `g`
  (its derivatives at `0`) paired with the Laurent coefficients `c_{k,i}` of `f`
  (`ballFluxMul_mul_const_right`, `ballFluxMul_sum_right`).
* `hasSum_ballFluxMul_residue_right` — **the source's orientation, with both series derived**: for `f` right
  monogenic on `0 < |x| < R` and `g` left monogenic near `|x| < R`, `∫_{|y|=r} f dσ g = ∑_k ∫_{|y|=1} Q_k dσ g_k`,
  `g_k` the Taylor terms of `g` (`hasSum_cliffordTaylorTerm_of_ball_subset`,
  `exists_summable_norm_cliffordTaylorTerm_le`) and `Q_k` the singular Laurent terms of `f`, by reversion
  (`ballFluxMul_smoothReverse_smoothReverse`).

## Deviations from the source

The source pairs a right monogenic `f` with singularity and a left monogenic `g`, `res_{p} f dσ g`; the theorems
above `hasSum_ballFluxMul_residue_right` are the mirror image, `g` right monogenic without singularity and `f` left
monogenic with it, the side on which the library's Laurent series live, with the Taylor expansion of `g` a
hypothesis (normal convergence on the sphere); `hasSum_ballFluxMul_residue_right` returns to the source's
orientation and derives both expansions. The source's dual bases are, on the
outer side, the derivatives `∂_{i₁} ⋯ ∂_{iₖ} E` over all index tuples `i` (a spanning family; the sorted spatial
ones are a basis, `outerCauchyKernelBasis`), and on the inner side the functionals `G ↦ ∂_{i₁} ⋯ ∂_{iₖ} G(0)`,
dual to them up to `(−1)^{k+1} σ(Sⁿ)`. The source's residue is the Leray–Norguet class evaluated on a point,
which for a point is the flux through a small sphere (p. 385); the flux is used directly.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set Real

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-- **A flux term by term in its second argument**: if `∑ₖ Fₖ = f` on the sphere `|u| = ρ`, the terms
continuous there and dominated by a summable `mₖ`, then `∑ₖ ∫_{|u|=ρ} g dσ Fₖ = ∫_{|u|=ρ} g dσ f` for `g`
continuous on the sphere. -/
theorem hasSum_ballFluxMul_of_hasSum_right {ρ : ℝ} (hρ : 0 ≤ ρ)
    {F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hF : ∀ k, ContinuousOn (cliffordCoordinates (F k)) {y | euclideanNorm (y - 0) = ρ})
    (hg : ContinuousOn (cliffordCoordinates g) {y | euclideanNorm (y - 0) = ρ})
    (hsum : ∀ w : unitSphere (n + 1),
      HasSum (fun k => cliffordCoordinates (F k) ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w))
        (cliffordCoordinates f ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w)))
    {m : ℕ → ℝ} (hm : Summable m)
    (hFm : ∀ k (w : unitSphere (n + 1)),
      ‖cliffordCoordinates (F k) ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w)‖ ≤ m k) :
    HasSum (fun k => ballFluxMul 0 ρ g (F k)) (ballFluxMul 0 ρ g f) := by
  have hv : Continuous fun w : unitSphere (n + 1) => cliffordVectorCoord (n + 1) (𝔢 w) :=
    (cliffordVectorCoord (n + 1)).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)
  obtain ⟨BV, hBV⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hp : Continuous fun w : unitSphere (n + 1) => (0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w := by
    fun_prop
  have hpS : ∀ w : unitSphere (n + 1),
      (0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w ∈ {y | euclideanNorm (y - 0) = ρ} := fun w =>
    show euclideanNorm _ = ρ by
      rw [add_sub_cancel_left, euclideanNorm_smul_euclideanSpaceEquiv hρ]
  obtain ⟨BG, hBG⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hg.comp_continuous hp hpS).continuousOn
  obtain ⟨K, hKdef⟩ : ∃ K, K = ‖ρ ^ n‖ * (‖𝕄‖ * (‖𝕄‖ * max BG 0 * max BV 0)) := ⟨_, rfl⟩
  have hFm' : ∀ k (w : unitSphere (n + 1)),
      ‖ρ ^ n • 𝕄 (𝕄 (cliffordCoordinates g ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w))
        (cliffordVectorCoord (n + 1) (𝔢 w)))
          (cliffordCoordinates (F k) ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w))‖ ≤ K * m k :=
      fun k w => by
    set a := cliffordCoordinates g ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w)
    set b := cliffordVectorCoord (n + 1) (𝔢 w)
    set c := cliffordCoordinates (F k) ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w)
    have h1 := (𝕄).le_opNorm₂ (𝕄 a b) c
    have h2 := (𝕄).le_opNorm₂ a b
    have h3 : ‖c‖ ≤ m k := hFm k w
    have h4 : ‖b‖ ≤ max BV 0 := (hBV w (mem_univ _)).trans (le_max_left _ _)
    have h5 : ‖a‖ ≤ max BG 0 := (hBG w (mem_univ _)).trans (le_max_left _ _)
    have h2' : ‖𝕄 a b‖ ≤ ‖𝕄‖ * max BG 0 * max BV 0 :=
      h2.trans (mul_le_mul (mul_le_mul_of_nonneg_left h5 (by positivity)) h4 (by positivity)
        (by positivity))
    have h6 : ‖𝕄 (𝕄 a b) c‖ ≤ ‖𝕄‖ * (‖𝕄‖ * max BG 0 * max BV 0) * m k :=
      h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2' (by positivity)) h3 (norm_nonneg _)
        (by positivity))
    rw [norm_smul, hKdef]
    calc ‖ρ ^ n‖ * ‖𝕄 (𝕄 a b) c‖
        ≤ ‖ρ ^ n‖ * (‖𝕄‖ * (‖𝕄‖ * max BG 0 * max BV 0) * m k) :=
          mul_le_mul_of_nonneg_left h6 (norm_nonneg _)
      _ = ‖ρ ^ n‖ * (‖𝕄‖ * (‖𝕄‖ * max BG 0 * max BV 0)) * m k := by ring
  have hsn : ∀ w : unitSphere (n + 1), Summable fun k =>
      ‖ρ ^ n • 𝕄 (𝕄 (cliffordCoordinates g ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w))
        (cliffordVectorCoord (n + 1) (𝔢 w)))
          (cliffordCoordinates (F k) ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w))‖ := fun w =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hFm' k w) (hm.mul_left K)
  unfold ballFluxMul
  simp only [ballFluxMul_integrand_eq]
  refine (hasSum_integral_of_tsum_norm_le (fun k => ?_) (fun w => ?_) hsn
    (B := ∑' k, K * m k) (fun w => ?_)).1
  · simpa only [ballFluxMul_integrand_eq] using continuous_ballFluxMul_integrand hρ hg (hF k)
  · exact ((hsum w).mapL (𝕄 (𝕄 (cliffordCoordinates g ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w))
      (cliffordVectorCoord (n + 1) (𝔢 w))))).const_smul (ρ ^ n)
  · exact (hsn w).tsum_le_tsum (fun k => hFm' k w) (hm.mul_left K)

theorem euclideanClosedAnnulus_subset_compl_zero {R₁ R₂ : ℝ} (h1 : 0 < R₁) :
    euclideanClosedAnnulus (0 : EuclideanPoint (n + 1)) R₁ R₂ ⊆ {0}ᶜ := fun x hx h0 => by
  have := hx.1
  rw [Set.mem_singleton_iff.mp h0, sub_zero,
    show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by simp [euclideanNorm, euclideanNormSq]] at this
  linarith

/-- **The orthogonality relations for inner and outer spherical monogenics**: for `G` entire right
monogenic, homogeneous of degree `j`, and `Q` an outer spherical monogenic of order `k`, the flux
`∫_{|y|=R} G dσ Q` is `0` for `j ≠ k` and does not depend on `R` for `j = k`: by Cauchy's theorem on annuli it
does not depend on `R`, while by homogeneity it is `R^{j−k}` times its value at `R = 1`. -/
theorem ballFluxMul_inner_outer_eq_ite
    {G Q : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hGc : CliffordContDiffOn 1 G univ) (hGD : ∀ x, smoothRightDirac G x = 0) {j k : ℕ}
    (hGh : ∀ s : ℝ, 0 < s → ∀ y, G (s • y) = s ^ j • G y) (hQ : IsOuterSphericalMonogenic k Q)
    {R : ℝ} (hR : 0 < R) :
    ballFluxMul 0 R G Q = if j = k then ballFluxMul 0 1 G Q else 0 := by
  obtain ⟨hQs, hQD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen isOpen_compl_singleton).1 hQ.1
  have hQc : CliffordContDiffOn 1 Q {0}ᶜ := hQs.cliffordContDiffOn 1
  have hGc' : CliffordContDiffOn 1 G {0}ᶜ := hGc.mono (subset_univ _)
  have hGD' : EqOn (smoothRightDirac G) 0 {0}ᶜ := fun x _ => hGD x
  have hconst : ∀ R : ℝ, 0 < R → ballFluxMul 0 R G Q = ballFluxMul 0 1 G Q := fun R hR => by
    rcases lt_trichotomy R 1 with h | rfl | h
    · exact (ballFluxMul_eq_ballFluxMul_of_annulus hR h isOpen_compl_singleton
        (euclideanClosedAnnulus_subset_compl_zero hR) hGc' hQc hGD' hQD).symm
    · rfl
    · exact ballFluxMul_eq_ballFluxMul_of_annulus one_pos h isOpen_compl_singleton
        (euclideanClosedAnnulus_subset_compl_zero one_pos) hGc' hQc hGD' hQD
  have hGh' : ∀ s : ℝ, 0 < s → ∀ y, G (s • y) = s ^ (j : ℝ) • G y := fun s hs y => by
    rw [Real.rpow_natCast]; exact hGh s hs y
  split_ifs with hjk
  · exact hconst R hR
  · have h2 := hconst 2 two_pos
    rw [ballFluxMul_zero_eq_smul_of_homogeneous hGh' hQ.2 two_pos] at h2
    have hc : (2 : ℝ) ^ n * (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (-((k : ℝ) + (n + 1 : ℕ) - 1)) ≠ 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      have he : ((n : ℝ) + (j : ℝ) + -((k : ℝ) + (n + 1 : ℕ) - 1)) ≠ 0 := by
        push_cast
        intro h
        exact hjk (by exact_mod_cast (by linarith : (j : ℝ) = k))
      rcases lt_or_gt_of_ne he with h | h
      · exact (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two h).ne
      · exact (Real.one_lt_rpow one_lt_two h).ne'
    have h1 : ballFluxMul 0 1 G Q = 0 := by
      have h' : ((2 : ℝ) ^ n * (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (-((k : ℝ) + (n + 1 : ℕ) - 1)) - 1) •
          ballFluxMul 0 1 G Q = 0 := by
        rw [sub_smul, h2, one_smul, sub_self]
      exact (smul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hc)
    rw [hconst R hR, h1]

/-- **The residue as a sum of pairings** [DSS92, IV.6.3, Theorem 6.3.1, p. 385]: if
`g = ∑_j G_j` with `G_j` entire right monogenic, homogeneous of degree `j`, and `f = ∑_k (A_k + Q_k)` with
`A_k` entire left monogenic and `Q_k` outer spherical monogenics of order `k`, both normally on the sphere
`|y| = r`, then `∫_{|y|=r} g dσ f = ∑_k ∫_{|y|=1} G_k dσ Q_k`. -/
theorem hasSum_ballFluxMul_residue {r : ℝ} (hr : 0 < r)
    {G : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hGc : ∀ j, CliffordContDiffOn 1 (G j) univ) (hGD : ∀ j x, smoothRightDirac (G j) x = 0)
    (hGh : ∀ j, ∀ s : ℝ, 0 < s → ∀ y, G j (s • y) = s ^ j • G j y)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hgsum : ∀ w : unitSphere (n + 1),
      HasSum (fun j => cliffordCoordinates (G j) ((0 : EuclideanPoint (n + 1)) + r • 𝔢 w))
        (cliffordCoordinates g ((0 : EuclideanPoint (n + 1)) + r • 𝔢 w)))
    {mg : ℕ → ℝ} (hmg : Summable mg)
    (hGm : ∀ j (w : unitSphere (n + 1)),
      ‖cliffordCoordinates (G j) ((0 : EuclideanPoint (n + 1)) + r • 𝔢 w)‖ ≤ mg j)
    {A Q : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hAc : ∀ k, CliffordContDiffOn 1 (A k) univ) (hAD : ∀ k x, smoothDirac (A k) x = 0)
    (hQ : ∀ k, IsOuterSphericalMonogenic k (Q k))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hfc : ContinuousOn (cliffordCoordinates f) {y | euclideanNorm (y - 0) = r})
    (hfsum : ∀ w : unitSphere (n + 1),
      HasSum (fun k => cliffordCoordinates (fun y => A k y + Q k y) ((0 : EuclideanPoint (n + 1)) + r • 𝔢 w))
        (cliffordCoordinates f ((0 : EuclideanPoint (n + 1)) + r • 𝔢 w)))
    {mf : ℕ → ℝ} (hmf : Summable mf)
    (hFm : ∀ k (w : unitSphere (n + 1)),
      ‖cliffordCoordinates (fun y => A k y + Q k y) ((0 : EuclideanPoint (n + 1)) + r • 𝔢 w)‖ ≤ mf k) :
    HasSum (fun k => ballFluxMul 0 1 (G k) (Q k)) (ballFluxMul 0 r g f) := by
  have hS : ∀ y ∈ {y : EuclideanPoint (n + 1) | euclideanNorm (y - 0) = r}, y ∈ ({0}ᶜ : Set _) :=
    fun y hy h0 => by
      have : euclideanNorm (y - 0) = r := hy
      rw [Set.mem_singleton_iff.mp h0, sub_zero,
        show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by simp [euclideanNorm, euclideanNormSq]] at this
      linarith
  have hQcont : ∀ k, ContinuousOn (cliffordCoordinates (Q k)) {y | euclideanNorm (y - 0) = r} := fun k =>
    ((smoothMonogenicOnNhd_iff_of_isOpen isOpen_compl_singleton).1 (hQ k).1).1.continuousOn.mono hS
  have hAcont : ∀ k, ContinuousOn (cliffordCoordinates (A k)) {y | euclideanNorm (y - 0) = r} := fun k =>
    ((show ContDiffOn ℝ 1 _ _ from hAc k).continuousOn).mono (subset_univ _)
  have hGcont : ∀ j, ContinuousOn (cliffordCoordinates (G j)) {y | euclideanNorm (y - 0) = r} := fun j =>
    ((show ContDiffOn ℝ 1 _ _ from hGc j).continuousOn).mono (subset_univ _)
  -- the sum over `j`
  have h1 := hasSum_ballFluxMul_of_hasSum hr.le hGcont hfc hgsum hmg hGm
  -- each `j`: the sum over `k`
  have h2 : ∀ j, ballFluxMul 0 r (G j) f = ballFluxMul 0 1 (G j) (Q j) := fun j => by
    have hAQc : ∀ k, ContinuousOn (cliffordCoordinates (fun y => A k y + Q k y))
        {y | euclideanNorm (y - 0) = r} := fun k => by
      have : cliffordCoordinates (fun y => A k y + Q k y) =
          fun y => cliffordCoordinates (A k) y + cliffordCoordinates (Q k) y := by
        funext y; simp [cliffordCoordinates_apply, map_add]
      rw [this]; exact (hAcont k).add (hQcont k)
    have h := hasSum_ballFluxMul_of_hasSum_right hr.le hAQc (hGcont j) hfsum hmf hFm
    have hterm : ∀ k, ballFluxMul 0 r (G j) (fun y => A k y + Q k y) =
        if k = j then ballFluxMul 0 1 (G j) (Q j) else 0 := fun k => by
      have hsplit := ballFluxMul_smul_add_right hr.le (hGcont j) (hAcont k) (hQcont k) 1
      simp only [one_smul] at hsplit
      rw [hsplit, ballFluxMul_eq_zero hr isOpen_univ (subset_univ _) (hGc j) (hAc k)
        (fun x _ => hGD j x) (fun x _ => hAD k x), zero_add,
        ballFluxMul_inner_outer_eq_ite (hGc j) (hGD j) (hGh j) (hQ k) hr]
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    simp only [hterm] at h
    exact h.unique (hasSum_ite_eq j _)
  simp only [h2] at h1
  exact h1

/-- **The residue through the Laurent series** [DSS92, IV.6.3, Theorem 6.3.1, p. 385], `n + 1 ≥ 3`: for `f`
monogenic of class `C¹` on `0 < |x| < R`, with Laurent series `∑ A_k + ∑ I* B_k`
(`exists_hasSum_laurent_punctured_ball`), and `g = ∑_j G_j` normally on `|y| = r`, `0 < r < R`, with `G_j`
entire right monogenic and homogeneous of degree `j`, `∫_{|y|=r} g dσ f = ∑_k ∫_{|y|=1} G_k dσ I* B_k`. -/
theorem hasSum_ballFluxMul_residue_laurent (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {R : ℝ} (hR : 0 < R)
    (hf : CliffordContDiffOn 1 f (euclideanAnnulus 0 0 R))
    (hD : EqOn (smoothDirac f) 0 (euclideanAnnulus 0 0 R)) :
    ∃ B : ℕ → CliffordPolynomial (n + 1), (∀ k, B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      ∀ r ∈ Ioo 0 R, ∀ {G : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
        {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {mg : ℕ → ℝ},
        (∀ j, CliffordContDiffOn 1 (G j) univ) → (∀ j x, smoothRightDirac (G j) x = 0) →
        (∀ j, ∀ s : ℝ, 0 < s → ∀ y, G j (s • y) = s ^ j • G j y) →
        (∀ w : unitSphere (n + 1),
          HasSum (fun j => cliffordCoordinates (G j) ((0 : EuclideanPoint (n + 1)) + r • 𝔢 w))
            (cliffordCoordinates g ((0 : EuclideanPoint (n + 1)) + r • 𝔢 w))) →
        Summable mg →
        (∀ j (w : unitSphere (n + 1)),
          ‖cliffordCoordinates (G j) ((0 : EuclideanPoint (n + 1)) + r • 𝔢 w)‖ ≤ mg j) →
        HasSum (fun k => ballFluxMul 0 1 (G k) (smoothInversion (cliffordPolynomialRealize (n + 1) (B k))))
          (ballFluxMul 0 r g f) := by
  obtain ⟨A, B, hAB, hC, hsum⟩ := exists_hasSum_laurent_punctured_ball hn hR hf hD
  refine ⟨B, fun k => (hAB k).2, fun r hr G g mg hGc hGD hGh hgsum hmg hGm => ?_⟩
  obtain ⟨C, hCs, hCb⟩ := hC r hr
  have hQ : ∀ k, IsOuterSphericalMonogenic k (smoothInversion (cliffordPolynomialRealize (n + 1) (B k))) :=
    fun k => isOuterSphericalMonogenic_smoothInversion (hAB k).2
  have hAm : ∀ k, SmoothMonogenic (cliffordPolynomialRealize (n + 1) (A k)) := fun k =>
    polynomialMonogenic_realize_smoothMonogenic ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).1).2
  have hsphere : ∀ w : unitSphere (n + 1),
      (0 : EuclideanPoint (n + 1)) + r • 𝔢 w ∈ euclideanAnnulus 0 0 R := fun w => by
    have h := euclideanNorm_smul_euclideanSpaceEquiv hr.1.le w
    refine ⟨?_, ?_⟩ <;> rw [sub_zero, zero_add, h]
    · exact hr.1
    · exact hr.2
  have hQeq : ∀ k (x : EuclideanPoint (n + 1)),
      𝔈 (smoothInversion (cliffordPolynomialRealize (n + 1) (B k)) x) =
        𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ • (ι x * cliffordPolynomialRealize (n + 1) (B k) x)) :=
    fun k x => by
      rw [smoothInversion_realize_eq ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).2).1 x]
  have hsplit : ∀ k (x : EuclideanPoint (n + 1)),
      cliffordCoordinates (fun y => cliffordPolynomialRealize (n + 1) (A k) y +
        smoothInversion (cliffordPolynomialRealize (n + 1) (B k)) y) x =
        𝔈 (cliffordPolynomialRealize (n + 1) (A k) x) +
          𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ • (ι x * cliffordPolynomialRealize (n + 1) (B k) x)) :=
    fun k x => by rw [cliffordCoordinates_apply, map_add, hQeq]
  have hS : {y : EuclideanPoint (n + 1) | euclideanNorm (y - 0) = r} ⊆ euclideanAnnulus 0 0 R :=
    fun y hy => ⟨by rw [show euclideanNorm (y - 0) = r from hy]; exact hr.1,
      by rw [show euclideanNorm (y - 0) = r from hy]; exact hr.2⟩
  refine hasSum_ballFluxMul_residue hr.1 hGc hGD hGh hgsum hmg hGm
    (fun k => ((hAm k).1.cliffordContDiff 1).contDiffOn) (fun k x => congrFun (hAm k).2 x) hQ
    ((show ContDiffOn ℝ 1 _ _ from hf).continuousOn.mono hS) (fun w => ?_)
    ((hCs.add hCs)) (fun k w => ?_)
  · obtain ⟨a, b, ha, hb, hab⟩ := hsum _ (hsphere w)
    rw [← hab]
    simp only [hsplit]
    exact ha.add hb
  · rw [hsplit]
    obtain ⟨h1, h2⟩ := hCb k w
    rw [zero_add]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-! ### The coefficients `∑ d_α c_α` -/

/-- A constant factor on the right leaves the flux: `∫ g dσ (F V) = (∫ g dσ F) V`. -/
theorem ballFluxMul_mul_const_right {R : ℝ} (hR : 0 ≤ R)
    {g F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : ContinuousOn (cliffordCoordinates g) {y | euclideanNorm (y - 0) = R})
    (hF : ContinuousOn (cliffordCoordinates F) {y | euclideanNorm (y - 0) = R}) (V : EuclideanCliffordAlgebra (n + 1)) :
    ballFluxMul 0 R g (fun y => F y * V) = 𝕄 (ballFluxMul 0 R g F) (𝔈 V) := by
  unfold ballFluxMul
  rw [← ContinuousLinearMap.flip_apply (𝕄), ← ((𝕄).flip (𝔈 V)).integral_comp_comm
    (integrable_sphereMeasure_of_continuous (continuous_ballFluxMul_integrand hR hg hF))]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [ContinuousLinearMap.flip_apply, map_smul,
    cliffordCoordinates_apply, cliffordMulCoord_apply, mul_assoc]

/-- The flux is additive in its second argument over a finite sum. -/
theorem ballFluxMul_sum_right {R : ℝ} (hR : 0 ≤ R) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : ContinuousOn (cliffordCoordinates g) {y | euclideanNorm (y - 0) = R}) {κ : Type*} (s : Finset κ)
    {F : κ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hF : ∀ i, ContinuousOn (cliffordCoordinates (F i)) {y | euclideanNorm (y - 0) = R}) :
    ballFluxMul 0 R g (fun y => ∑ i ∈ s, F i y) = ∑ i ∈ s, ballFluxMul 0 R g (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ballFluxMul, cliffordCoordinates_apply]
  | insert a s ha ih =>
    have hS : ContinuousOn (cliffordCoordinates fun y => ∑ i ∈ s, F i y) {y | euclideanNorm (y - 0) = R} := by
      have : (cliffordCoordinates fun y => ∑ i ∈ s, F i y) = fun y => ∑ i ∈ s, cliffordCoordinates (F i) y := by
        funext y; simp [cliffordCoordinates_apply, map_sum]
      rw [this]; exact continuousOn_finsetSum _ fun i _ => hF i
    have h := ballFluxMul_smul_add_right hR hg (hF a) hS 1
    simp only [one_smul] at h
    simp only [Finset.sum_insert ha]
    rw [h, ih]

theorem cauchyKernelPartial_eq_mul (k : ℕ) (i : Fin k → Fin (n + 1)) (c : EuclideanCliffordAlgebra (n + 1)) :
    cauchyKernelPartial k i 0 c = fun y => cauchyKernelPartial k i 0 1 y * c := by
  funext y
  simp only [cauchyKernelPartial]
  split_ifs <;> simp

/-- **The residue through Taylor and Laurent coefficients** [DSS92, IV.6.3, Theorem 6.3.1, p. 385],
`n + 1 ≥ 3`: for `f` monogenic of class `C¹` on `0 < |x| < R`, with singular Laurent terms
`I* B_k = ∑ᵢ ∂_{i₁} ⋯ ∂_{iₖ} E c_{k,i}` ([BDS82, 12.1.6]), and `g = ∑_j G_j` normally on `|y| = r`, `0 < r < R`,
with `G_j` entire right monogenic and homogeneous of degree `j`,
`∫_{|y|=r} g dσ f = ∑_k ∑ᵢ (−1)^{k+1} σ(Sⁿ) ∂_{i₁} ⋯ ∂_{iₖ} G_k(0) c_{k,i}`: the source's `∑ d_α c_α`, the
Taylor coefficients of `g` paired with the Laurent coefficients of `f`. -/
theorem hasSum_ballFluxMul_residue_coeff (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {R : ℝ} (hR : 0 < R)
    (hf : CliffordContDiffOn 1 f (euclideanAnnulus 0 0 R))
    (hD : EqOn (smoothDirac f) 0 (euclideanAnnulus 0 0 R)) :
    ∃ (B : ℕ → CliffordPolynomial (n + 1)) (c : (k : ℕ) → (Fin k → Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)),
      (∀ k, B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      (∀ k x, x ≠ 0 → smoothInversion (cliffordPolynomialRealize (n + 1) (B k)) x =
        ∑ i, cauchyKernelPartial k i 0 (c k i) x) ∧
      ∀ r ∈ Ioo 0 R, ∀ {G : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
        {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {mg : ℕ → ℝ},
        (∀ j, CliffordContDiffOn 1 (G j) univ) → (∀ j x, smoothRightDirac (G j) x = 0) →
        (∀ j, ∀ s : ℝ, 0 < s → ∀ y, G j (s • y) = s ^ j • G j y) →
        (∀ w : unitSphere (n + 1),
          HasSum (fun j => cliffordCoordinates (G j) ((0 : EuclideanPoint (n + 1)) + r • 𝔢 w))
            (cliffordCoordinates g ((0 : EuclideanPoint (n + 1)) + r • 𝔢 w))) →
        Summable mg →
        (∀ j (w : unitSphere (n + 1)),
          ‖cliffordCoordinates (G j) ((0 : EuclideanPoint (n + 1)) + r • 𝔢 w)‖ ≤ mg j) →
        HasSum (fun k => ∑ i : Fin k → Fin (n + 1),
          𝕄 (((-1) ^ (k + 1) * (sphereMeasure (n + 1)).real univ) •
            iteratedFDeriv ℝ k (cliffordCoordinates (G k)) 0
              (fun j => (Pi.single (i j) 1 : EuclideanPoint (n + 1)))) (𝔈 (c k i)))
          (ballFluxMul 0 r g f) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨B, hB, hres⟩ := hasSum_ballFluxMul_residue_laurent hn hR hf hD
  have hcex : ∀ k, ∃ c : (Fin k → Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1),
      ∀ x, x ≠ 0 → smoothInversion (cliffordPolynomialRealize (n + 1) (B k)) x =
        ∑ i, cauchyKernelPartial k i 0 (c i) x := fun k =>
    exists_eq_sum_cauchyKernelPartial_of_isOuterSphericalMonogenic hn1
      (isOuterSphericalMonogenic_smoothInversion (hB k))
  choose c hc using hcex
  refine ⟨B, c, hB, hc, fun r hr G g mg hGc hGD hGh hgsum hmg hGm => ?_⟩
  have h := hres r hr hGc hGD hGh hgsum hmg hGm
  have hS1 : ∀ y ∈ {y : EuclideanPoint (n + 1) | euclideanNorm (y - 0) = 1}, y ∈ ({0}ᶜ : Set _) :=
    fun y hy h0 => by
      have : euclideanNorm (y - 0) = 1 := hy
      rw [Set.mem_singleton_iff.mp h0, sub_zero,
        show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by simp [euclideanNorm, euclideanNormSq]] at this
      exact zero_ne_one this
  have hGcont : ∀ k, ContinuousOn (cliffordCoordinates (G k)) {y | euclideanNorm (y - 0) = 1} := fun k =>
    ((show ContDiffOn ℝ 1 _ _ from hGc k).continuousOn).mono (subset_univ _)
  have hKcont : ∀ k (i : Fin k → Fin (n + 1)),
      ContinuousOn (cliffordCoordinates (cauchyKernelPartial k i 0 1)) {y | euclideanNorm (y - 0) = 1} :=
    fun k i => ((smoothMonogenicOnNhd_iff_of_isOpen isOpen_compl_singleton).1
      (isOuterSphericalMonogenic_cauchyKernelPartial hn1 i 1).1).1.continuousOn.mono hS1
  have hterm : ∀ k, ballFluxMul 0 1 (G k) (smoothInversion (cliffordPolynomialRealize (n + 1) (B k))) =
      ∑ i : Fin k → Fin (n + 1),
        𝕄 (((-1) ^ (k + 1) * (sphereMeasure (n + 1)).real univ) •
          iteratedFDeriv ℝ k (cliffordCoordinates (G k)) 0
            (fun j => (Pi.single (i j) 1 : EuclideanPoint (n + 1)))) (𝔈 (c k i)) := fun k => by
    have hcongr : ballFluxMul 0 1 (G k) (smoothInversion (cliffordPolynomialRealize (n + 1) (B k))) =
        ballFluxMul 0 1 (G k) (fun y => ∑ i, cauchyKernelPartial k i 0 1 y * c k i) := by
      refine ballFluxMul_congr fun u => ⟨rfl, ?_⟩
      rw [hc k _ (hS1 _ (show euclideanNorm (0 + (1 : ℝ) • 𝔢 u - 0) = 1 by
        rw [add_sub_cancel_left, euclideanNorm_smul_euclideanSpaceEquiv zero_le_one]))]
      simp only [cauchyKernelPartial_eq_mul k _ (c k _)]
    rw [hcongr, ballFluxMul_sum_right zero_le_one (hGcont k) _ fun i =>
      (show ContinuousOn (cliffordCoordinates fun y => cauchyKernelPartial k i 0 1 y * c k i) _ from by
        have : (cliffordCoordinates fun y => cauchyKernelPartial k i 0 1 y * c k i) =
            fun y => ((𝕄).flip (𝔈 (c k i))) (cliffordCoordinates (cauchyKernelPartial k i 0 1) y) := by
          funext y; simp [cliffordCoordinates_apply, cliffordMulCoord_apply]
        rw [this]; exact ((𝕄).flip (𝔈 (c k i))).continuous.comp_continuousOn (hKcont k i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ballFluxMul_mul_const_right zero_le_one (hGcont k) (hKcont k i),
      ballFluxMul_cauchyKernelPartial_right_eq_ite hn1 (hGc k) (hGD k) (hGh k) i one_pos]
    simp
  simp only [hterm] at h
  exact h

/-! ### The source's orientation, without hypotheses on the expansions -/

/-- **The residue at a point, Taylor and Laurent series both derived** [DSS92, IV.6.3, Theorem 6.3.1,
p. 385], `n + 1 ≥ 3`: for `f` right monogenic on `0 < |x| < R` and `g` left monogenic (`C²`) on a
neighbourhood of `|x| < R`, `∫_{|y|=r} f dσ g = ∑_k ∫_{|y|=1} Q_k dσ g_k` for `0 < r < R`, `g_k` the
Taylor terms `D^k g(0)(x, …, x)/k!` and `Q_k = (I* B_k)~` the singular Laurent terms of `f`, the reverses of
those of the left monogenic `f̃` (`exists_hasSum_laurent_punctured_ball`). The source's orientation; the
mirror image `hasSum_ballFluxMul_residue_laurent` applied to `g̃` and `f̃`. -/
theorem hasSum_ballFluxMul_residue_right (hn : 2 ≤ n)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {R : ℝ} (hR : 0 < R)
    (hf : SmoothRightMonogenicOnNhd f (euclideanAnnulus 0 0 R))
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) (hg : CliffordContDiffOn 2 g Ω)
    (hgD : EqOn (smoothDirac g) 0 Ω) (hB : ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R ⊆ 𝔢 ⁻¹' Ω) :
    ∃ B : ℕ → CliffordPolynomial (n + 1), (∀ k, B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      ∀ r ∈ Ioo 0 R,
        HasSum (fun k => ballFluxMul 0 1 (smoothReverse (smoothInversion (cliffordPolynomialRealize (n + 1) (B k))))
            (fun x => ((k.factorial : ℝ))⁻¹ • cliffordTaylorTerm g 0 k x))
          (ballFluxMul 0 r f g) := by
  have hn' : 2 ≤ n + 1 := by omega
  -- the left monogenic `f̃`
  have hfr := (smoothRightMonogenicOnNhd_iff_smoothMonogenicOnNhd_smoothReverse).1 hf
  obtain ⟨hfs, hfD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen (isOpen_euclideanAnnulus 0 0 R)).1 hfr
  obtain ⟨B, hBm, hres⟩ := hasSum_ballFluxMul_residue_laurent hn hR (hfs.cliffordContDiffOn 1) hfD
  refine ⟨B, hBm, fun r hr => ?_⟩
  -- the Taylor terms of `g` and their reverses
  set T : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
    fun k x => ((k.factorial : ℝ))⁻¹ • cliffordTaylorTerm g 0 k x with hTdef
  have h0 : 𝔢 (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ Ω := hB (mem_ball_self hR)
  have hTc : ∀ k, cliffordCoordinates (T k) = fun x => ((k.factorial : ℝ))⁻¹ •
      cliffordCoordinates (cliffordTaylorTerm g 0 k) x := fun k => by
    funext x; simp [hTdef, cliffordCoordinates_apply, map_smul]
  have hTs : ∀ k, ContDiff ℝ ⊤ (cliffordCoordinates (T k)) := fun k => by
    rw [hTc k]; exact (contDiff_cliffordTaylorTerm g 0 k).const_smul _
  have hTD : ∀ k x, smoothDirac (T k) x = 0 := fun k x => by
    rw [hTdef, smoothDirac_const_smul_apply (((contDiff_cliffordTaylorTerm g 0 k).differentiable (by simp)) x),
      congrFun (smoothDirac_cliffordTaylorTerm hn' hΩ hg hgD h0 k) x, Pi.zero_apply, smul_zero]
  set G : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun k => smoothReverse (T k) with hGdef
  have hGc : ∀ k, CliffordContDiffOn 1 (G k) univ := fun k => by
    show ContDiffOn ℝ 1 (cliffordCoordinates (smoothReverse (T k))) univ
    rw [cliffordCoordinates_smoothReverse]
    exact ((reverseCoordEquiv (n + 1)).contDiff.comp ((hTs k).of_le le_top)).contDiffOn
  have hGD : ∀ k x, smoothRightDirac (G k) x = 0 := fun k x =>
    (smoothRightMonogenicAt_smoothReverse_iff.2 ⟨(hTs k).contDiffAt.of_le le_top, hTD k x⟩).2
  have hGh : ∀ k, ∀ s : ℝ, 0 < s → ∀ y, G k (s • y) = s ^ k • G k y := fun k s _ y => by
    simp only [hGdef, hTdef, smoothReverse, cliffordTaylorTerm_smul, smul_comm _ (s ^ k), map_smul]
  -- the Taylor series on the sphere `|y| = r`
  have hpt : ∀ w : unitSphere (n + 1), (0 : EuclideanPoint (n + 1)) + r • 𝔢 w =
      𝔢 (r • (w : EuclideanSpace ℝ (Fin (n + 1)))) := fun w => by rw [zero_add, map_smul]
  have hwb : ∀ w : unitSphere (n + 1), r • (w : EuclideanSpace ℝ (Fin (n + 1))) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r := fun w => by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le,
      show ‖(w : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 from mem_sphere_zero_iff_norm.1 w.2, mul_one]
  have hGcoord : ∀ k (w : unitSphere (n + 1)),
      cliffordCoordinates (G k) ((0 : EuclideanPoint (n + 1)) + r • 𝔢 w) =
        reverseCoordEquiv (n + 1) (((k.factorial : ℝ))⁻¹ • cliffordCoordinatesL2 (cliffordTaylorTerm g 0 k)
          (r • (w : EuclideanSpace ℝ (Fin (n + 1))) - 0)) := fun k w => by
    rw [cliffordCoordinates_smoothReverse, Function.comp_apply, hTc k, hpt w, sub_zero]; rfl
  have hgsum : ∀ w : unitSphere (n + 1),
      HasSum (fun j => cliffordCoordinates (G j) ((0 : EuclideanPoint (n + 1)) + r • 𝔢 w))
        (cliffordCoordinates (smoothReverse g) ((0 : EuclideanPoint (n + 1)) + r • 𝔢 w)) := fun w => by
    have hv : r • (w : EuclideanSpace ℝ (Fin (n + 1))) ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R :=
      closedBall_subset_ball hr.2 (hwb w)
    have h := (hasSum_cliffordTaylorTerm_of_ball_subset hn' hΩ hg hgD hB hv).mapL
      (reverseCoordEquiv (n + 1) : EuclideanCliffordCoordinates (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1))
    simp only [hGcoord]
    rw [cliffordCoordinates_smoothReverse, Function.comp_apply, hpt w]
    exact h
  obtain ⟨C, hCs, hCb⟩ := exists_summable_norm_cliffordTaylorTerm_le hn' hΩ hg hgD hB hr.2
  have hGm : ∀ k (w : unitSphere (n + 1)),
      ‖cliffordCoordinates (G k) ((0 : EuclideanPoint (n + 1)) + r • 𝔢 w)‖ ≤
        ‖(reverseCoordEquiv (n + 1) : EuclideanCliffordCoordinates (n + 1) →L[ℝ]
          EuclideanCliffordCoordinates (n + 1))‖ * C k := fun k w => by
    rw [hGcoord]
    exact ((reverseCoordEquiv (n + 1) : EuclideanCliffordCoordinates (n + 1) →L[ℝ]
      EuclideanCliffordCoordinates (n + 1)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hCb k _ (hwb w)) (norm_nonneg _))
  have h := (hres r hr hGc hGD hGh hgsum (hCs.mul_left _) hGm).mapL
    (reverseCoordEquiv (n + 1) : EuclideanCliffordCoordinates (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1))
  simp only [ContinuousLinearEquiv.coe_coe, ← ballFluxMul_smoothReverse_smoothReverse,
    smoothReverse_smoothReverse, hGdef] at h
  exact h

end CliffordAnalysis

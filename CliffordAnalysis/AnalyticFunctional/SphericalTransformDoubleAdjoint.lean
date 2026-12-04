/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.SphericalTransformAdjoint

/-!
# The adjoint of the adjoint

[BDS82, 13.13, p. 108]: for `f ∈ M_(r)(B̊(0, R₂) ∖ B̄(0, R₁); A)`, `0 < R₁ < R₂`, the adjoint
`f̃ ∈ M_(l)(B̊(0, R₁⁻¹) ∖ B̄(0, R₂⁻¹); A)` and `f̃̃ = f`. In the source's notation `M_(r)(Ω; A)`
is the right module of the left monogenic functions in `Ω` and `M_(l)(Ω; A)` the left module of
the right monogenic ones [BDS82, list of symbols]: `f` is left monogenic, `f̃` right monogenic. The
adjoint of 13.12 is defined for left monogenic functions only; `f̃̃` is the adjoint of the right
monogenic `f̃`, the right-handed definition the source leaves to the reader. Here it is the mirror
image of 13.12 under reversion `a ↦ a~`, which exchanges left and right monogenic functions
(`smoothRightMonogenicAt_iff_smoothMonogenicAt_smoothReverse`): the right printed transform
`s_r g = (s(g~))~` (`rightSphericalTransformDirac`), the right Taylor and Laurent terms
`(Pₖ(g~))~`, `(Qₖ(g~))~`, and the right adjoint
`g̃ = ∑ₖ ((m − 1)/(m + 2k − 1)) s_r(Pₖ g)(x) + ∑ₖ ((1 − m)/(m + 2k + 1)) s_r(Qₖ g)(x)`.

As in `AnalyticFunctional/SphericalTransformAdjoint.lean` (`ℝⁿ` with `Cl_{0,n}`, `n = m + 1`, `D̄_u`
read as `−D_r`), the weights cancel the factors of the printed transform: `f̃ = (I* f)‾`
(`sphericalTransform`), and the right adjoint is `g̃(x) = (g(1/x̄) K(x))‾`
(`rightSphericalTransform`, `rightSphericalTransform_apply`), `K(x) = x/|x|ⁿ`. Then `f̃̃(x) =
(K(x))‾ K(1/x̄) f(x) = −K(x) K(1/x̄) f(x) = f(x)`, the identity `I* I* = −1` read on the kernel
(`cauchyKernel_mul_cauchyKernel_inversionMap`).

## Main results

* `rightSphericalTransform_sphericalTransform` — `(I* f)‾` has right adjoint `f` off `0`, for
  any `f`: the pointwise identity behind `f̃̃ = f`.
* `SmoothRightMonogenicOnNhd.rightSphericalTransform` — the right conjugated inversion of a right
  monogenic function is left monogenic on the inverse image of the domain, off `0`.
* `exists_hasSum_rightAdjoint_annulus` — **the right adjoint** [BDS82, 13.12, Definition, mirrored,
  pp. 107–108]: for `g` right monogenic in `ρ₁ < |u| < ρ₂`, split `g = g₁ + g₂` into its right
  Laurent parts, the series of the right adjoint converges on `1/ρ₂ < |x| < 1/ρ₁` to
  `(g(1/x̄) K(x))‾`, left monogenic there; `s_r g` is left monogenic there (13.9 mirrored).
* `sphericalTransform_adjoint_adjoint` — **13.13** [BDS82, 13.13, p. 108]: for `f` left monogenic
  in `R₁ < |x| < R₂`, `f̃ = (I* f)‾` is right monogenic in `1/R₂ < |u| < 1/R₁` (the sum of the
  series of 13.12 there, `exists_hasSum_adjoint_sphericalTransformDirac_annulus`), and the series
  of its right adjoint converges at every `x` with `R₁ < |x| < R₂` to `f(x)`: `f̃̃ = f`.

## Not covered

The normal convergence of the series of the right adjoint; the series converge pointwise, the sums
being monogenic (for the series of 13.10–13.12, see
`AnalyticFunctional/SphericalTransformNormal.lean`). The right printed transform is defined as the
reversion mirror of the printed one, not by a separate formula `D̄_u(|u|^{1−m} ḡ(1/ū))/(1 − m)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The right-handed transforms -/

/-- **The right printed spherical transform**, the mirror image under reversion of the printed
transform of [BDS82, 13.9, p. 107] (`sphericalTransformDirac`): `s_r g = (s(g~))~`, defined for the
right monogenic `g`, for which `g~` is left monogenic. -/
def rightSphericalTransformDirac (g : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  smoothReverse (sphericalTransformDirac (smoothReverse g))

/-- **The right conjugated inversion** `((I* (g~))‾)~`, the mirror image under reversion of
`sphericalTransform`; it is `(g(1/x̄) K(x))‾` (`rightSphericalTransform_apply`), the conjugate of
the right inversion of `g`. -/
def rightSphericalTransform (g : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  smoothReverse (sphericalTransform (smoothReverse g))

/-- Conjugation negates the Cauchy kernel, a vector. -/
theorem cliffordConj_cauchyKernel (x : EuclideanPoint n) :
    cliffordConj (cauchyKernel n x) = -cauchyKernel n x := by
  rw [cauchyKernel_eq_smul_ι, map_smul, cliffordConj_ι, smul_neg]

/-- Reversion fixes the Cauchy kernel, a vector. -/
theorem reverse_cauchyKernel (x : EuclideanPoint n) :
    CliffordAlgebra.reverse (cauchyKernel n x) = cauchyKernel n x := by
  rw [cauchyKernel_eq_smul_ι, map_smul, CliffordAlgebra.reverse_ι]

/-- **The right conjugated inversion** `x ↦ (g(1/x̄) K(x))‾`, `1/x̄ = x/|x|²`, `K(x) = x/|x|ⁿ`:
reversion turns `K(x) g~(1/x̄)` into `g(1/x̄) K(x)` and commutes with the conjugation. -/
theorem rightSphericalTransform_apply (g : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint n) :
    rightSphericalTransform g x = cliffordConj (g (inversionMap x) * cauchyKernel n x) := by
  simp only [rightSphericalTransform, sphericalTransform, smoothReverse, smoothConj,
    smoothInversion, cliffordConj_apply, CliffordAlgebra.reverse_reverse]
  rw [map_mul, map_mul, CliffordAlgebra.reverse.map_mul,
    CliffordAlgebra.reverse_involute (cauchyKernel n x), reverse_cauchyKernel,
    CliffordAlgebra.reverse_involute]

/-- **The double adjoint, pointwise** [BDS82, 13.13, p. 108]: for any `f` and `x ≠ 0`, the right
conjugated inversion of `(I* f)‾` is `f`,
`((K(x') f(x))‾ K(x))‾ = K(x)‾ K(x') f(x) = −K(x) K(x') f(x) = f(x)`, `x' = x/|x|²`. -/
theorem rightSphericalTransform_sphericalTransform
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) {x : EuclideanPoint n} (hx : x ≠ 0) :
    rightSphericalTransform (sphericalTransform f) x = f x := by
  rw [rightSphericalTransform_apply]
  simp only [sphericalTransform, smoothConj, smoothInversion, inversionMap_inversionMap hx]
  rw [cliffordConj_mul, cliffordConj_cliffordConj, cliffordConj_cauchyKernel, ← mul_assoc,
    neg_mul, cauchyKernel_mul_cauchyKernel_inversionMap hx, neg_neg, one_mul]

/-- **The right conjugated inversion of a right monogenic function is left monogenic** off the
origin, on the inverse image of the domain: the mirror image of
`SmoothMonogenicOnNhd.sphericalTransform` [BDS82, 13.3, p. 103]. -/
theorem SmoothRightMonogenicOnNhd.rightSphericalTransform
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hg : SmoothRightMonogenicOnNhd g Ω) :
    SmoothMonogenicOnNhd (rightSphericalTransform g) ({0}ᶜ ∩ inversionMap ⁻¹' Ω) := fun x hx =>
  smoothRightMonogenicAt_iff_smoothMonogenicAt_smoothReverse.1
    ((smoothRightMonogenicOnNhd_iff_smoothMonogenicOnNhd_smoothReverse.1 hg).sphericalTransform
      x hx)

/-! ## The right adjoint -/

/-- Reversion on coordinates. -/
theorem reverseCoordEquiv_cliffordCoordinates (h : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint n) :
    reverseCoordEquiv n (cliffordCoordinates h x) = cliffordCoordinates (smoothReverse h) x := by
  rw [cliffordCoordinates_smoothReverse]
  rfl

/-- Reversion commutes with real scalars. -/
theorem smoothReverse_smul (c : ℝ) (h : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    smoothReverse (c • h) = c • smoothReverse h := by
  funext x
  simp [smoothReverse, map_smul]

/-- The annulus about `0` as a set of norms. -/
theorem euclideanAnnulus_zero (R₁ R₂ : ℝ) :
    euclideanAnnulus (0 : EuclideanPoint n) R₁ R₂ =
      {x | R₁ < euclideanNorm x ∧ euclideanNorm x < R₂} := by
  ext x
  simp [euclideanAnnulus]

/-- **The right adjoint of a right monogenic function in an annulus** [BDS82, 13.9, 13.12,
pp. 107–108, mirrored], `n + 1 ≥ 3`: for `g` right monogenic in `ρ₁ < |u| < ρ₂`, `0 < ρ₁`, split
`g = g₁ + g₂` into its right Laurent parts, `(Pₖ)~` the right Taylor terms of `g₁` and
`(Qₖ)~ = (I* Bₖ)~` the right Laurent terms of `g₂`, `Pₖ, Bₖ ∈ M⁺(k)`; the right adjoint
`∑ₖ ((m − 1)/(m + 2k − 1)) s_r((Pₖ)~)(x) + ∑ₖ ((1 − m)/(m + 2k + 1)) s_r((Qₖ)~)(x)`,
`s_r` the right printed transform, `m = n`, converges on `1/ρ₂ < |x| < 1/ρ₁` to the right
conjugated inversion `(g(1/x̄) K(x))‾`, left monogenic there; and `s_r g` is left monogenic there.
The reversion mirror of `exists_hasSum_adjoint_sphericalTransformDirac_annulus`. -/
theorem exists_hasSum_rightAdjoint_annulus (hn : 2 ≤ n)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {ρ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁)
    (h12 : ρ₁ < ρ₂) (hg : SmoothRightMonogenicOnNhd g (euclideanAnnulus 0 ρ₁ ρ₂)) :
    SmoothMonogenicOnNhd (rightSphericalTransformDirac g)
      {x | ρ₂⁻¹ < euclideanNorm x ∧ euclideanNorm x < ρ₁⁻¹} ∧
    ∃ g₁ g₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      EqOn g (fun u => g₁ u + g₂ u) (euclideanAnnulus 0 ρ₁ ρ₂) ∧
      ∃ P B : ℕ → CliffordPolynomial (n + 1),
        (∀ k, P k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
          B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
        (∀ k, smoothReverse (cliffordPolynomialRealize (n + 1) (P k)) =
          ((k.factorial : ℝ))⁻¹ • cliffordTaylorTerm g₁ 0 k) ∧
        (∀ y, ρ₁ < euclideanNorm y → HasSum (fun k => euclideanCliffordCoordinateEquiv (n + 1)
          (smoothReverse (smoothInversion (cliffordPolynomialRealize (n + 1) (B k))) y))
          (cliffordCoordinates g₂ y)) ∧
        SmoothMonogenicOnNhd (rightSphericalTransform g)
          {x | ρ₂⁻¹ < euclideanNorm x ∧ euclideanNorm x < ρ₁⁻¹} ∧
        ∀ x : EuclideanPoint (n + 1), ρ₂⁻¹ < euclideanNorm x → euclideanNorm x < ρ₁⁻¹ →
          HasSum (fun k : ℕ =>
            ((((n + 1 : ℕ) : ℝ) - 2) / (((n + 1 : ℕ) : ℝ) - 2 + 2 * k)) • cliffordCoordinates
                (rightSphericalTransformDirac
                  (smoothReverse (cliffordPolynomialRealize (n + 1) (P k)))) x +
              ((2 - ((n + 1 : ℕ) : ℝ)) / (((n + 1 : ℕ) : ℝ) + 2 * k)) • cliffordCoordinates
                (rightSphericalTransformDirac (smoothReverse
                  (smoothInversion (cliffordPolynomialRealize (n + 1) (B k))))) x)
            (cliffordCoordinates (rightSphericalTransform g) x) := by
  have hA := isOpen_euclideanAnnulus (0 : EuclideanPoint (n + 1)) ρ₁ ρ₂
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hA).1
    (smoothRightMonogenicOnNhd_iff_smoothMonogenicOnNhd_smoothReverse.1 hg)
  obtain ⟨hsd, f₁, f₂, heq, P, B, hPB, hPr, hBsum, hmon, hsum⟩ :=
    exists_hasSum_adjoint_sphericalTransformDirac_annulus hn h1 h12 (hs.cliffordContDiffOn 1) hD
  refine ⟨fun x hx => smoothRightMonogenicAt_iff_smoothMonogenicAt_smoothReverse.1 (hsd x hx),
    smoothReverse f₁, smoothReverse f₂, fun u hu => ?_, P, B, hPB, fun k => ?_, fun y hy => ?_,
    fun x hx => smoothRightMonogenicAt_iff_smoothMonogenicAt_smoothReverse.1 (hmon x hx),
    fun x hx₂ hx₁ => ?_⟩
  · have h := congrArg CliffordAlgebra.reverse (heq hu)
    simpa [smoothReverse, map_add] using h
  · rw [hPr k, smoothReverse_smul, cliffordTaylorTerm_smoothReverse]
  · have h := (hBsum y hy).mapL (reverseCoordEquiv (n + 1)).toContinuousLinearMap
    convert h using 1
    · funext k
      simp only [ContinuousLinearEquiv.coe_coe, ← cliffordCoordinates_apply,
        reverseCoordEquiv_cliffordCoordinates]
    · simp only [ContinuousLinearEquiv.coe_coe, reverseCoordEquiv_cliffordCoordinates]
  · have h := (hsum x hx₂ hx₁).mapL (reverseCoordEquiv (n + 1)).toContinuousLinearMap
    convert h using 1
    · funext k
      simp only [ContinuousLinearEquiv.coe_coe, map_add, map_smul,
        reverseCoordEquiv_cliffordCoordinates, rightSphericalTransformDirac,
        smoothReverse_smoothReverse]
    · simp only [ContinuousLinearEquiv.coe_coe, reverseCoordEquiv_cliffordCoordinates,
        rightSphericalTransform]

/-! ## 13.13 -/

/-- **The adjoint of the adjoint** [BDS82, 13.13, p. 108], `n + 1 ≥ 3`: for `f` left monogenic
of class `C¹` in `R₁ < |x| < R₂`, `0 < R₁ < R₂`, its adjoint `f̃ = (I* f)‾`, the sum of the series
of 13.12 (`exists_hasSum_adjoint_sphericalTransformDirac_annulus`), is right monogenic in
`1/R₂ < |u| < 1/R₁`, `f̃ ∈ M_(l)`; split `f̃ = g₁ + g₂` into its right Laurent parts, with right
Taylor terms `(Pₖ)~` of `g₁` and right Laurent terms `(I* Bₖ)~` of `g₂`, the series of the right
adjoint of `f̃`,
`∑ₖ ((m − 1)/(m + 2k − 1)) s_r((Pₖ)~)(x) + ∑ₖ ((1 − m)/(m + 2k + 1)) s_r((I* Bₖ)~)(x)`, `m = n`,
converges to `f(x)` for every `R₁ < |x| < R₂`: `f̃̃ = f`. -/
theorem sphericalTransform_adjoint_adjoint (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {R₁ R₂ : ℝ} (h1 : 0 < R₁)
    (h12 : R₁ < R₂) (hf : CliffordContDiffOn 1 f (euclideanAnnulus 0 R₁ R₂))
    (hD : EqOn (smoothDirac f) 0 (euclideanAnnulus 0 R₁ R₂)) :
    SmoothRightMonogenicOnNhd (sphericalTransform f) (euclideanAnnulus 0 R₂⁻¹ R₁⁻¹) ∧
    ∃ g₁ g₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      EqOn (sphericalTransform f) (fun u => g₁ u + g₂ u) (euclideanAnnulus 0 R₂⁻¹ R₁⁻¹) ∧
      ∃ P B : ℕ → CliffordPolynomial (n + 1),
        (∀ k, P k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
          B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
        (∀ k, smoothReverse (cliffordPolynomialRealize (n + 1) (P k)) =
          ((k.factorial : ℝ))⁻¹ • cliffordTaylorTerm g₁ 0 k) ∧
        (∀ y, R₂⁻¹ < euclideanNorm y → HasSum (fun k => euclideanCliffordCoordinateEquiv (n + 1)
          (smoothReverse (smoothInversion (cliffordPolynomialRealize (n + 1) (B k))) y))
          (cliffordCoordinates g₂ y)) ∧
        ∀ x ∈ euclideanAnnulus 0 R₁ R₂,
          HasSum (fun k : ℕ =>
            ((((n + 1 : ℕ) : ℝ) - 2) / (((n + 1 : ℕ) : ℝ) - 2 + 2 * k)) • cliffordCoordinates
                (rightSphericalTransformDirac
                  (smoothReverse (cliffordPolynomialRealize (n + 1) (P k)))) x +
              ((2 - ((n + 1 : ℕ) : ℝ)) / (((n + 1 : ℕ) : ℝ) + 2 * k)) • cliffordCoordinates
                (rightSphericalTransformDirac (smoothReverse
                  (smoothInversion (cliffordPolynomialRealize (n + 1) (B k))))) x)
            (cliffordCoordinates f x) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hmon, -⟩ :=
    exists_hasSum_adjoint_sphericalTransformDirac_annulus hn h1 h12 hf hD
  have hmon' : SmoothRightMonogenicOnNhd (sphericalTransform f)
      (euclideanAnnulus 0 R₂⁻¹ R₁⁻¹) := by
    rw [euclideanAnnulus_zero]
    exact hmon
  have hR₂ : 0 < R₂⁻¹ := inv_pos.2 (h1.trans h12)
  have hR : R₂⁻¹ < R₁⁻¹ := (inv_lt_inv₀ (h1.trans h12) h1).2 h12
  obtain ⟨-, g₁, g₂, heq, P, B, hPB, hPr, hBsum, -, hsum⟩ :=
    exists_hasSum_rightAdjoint_annulus hn hR₂ hR hmon'
  refine ⟨hmon', g₁, g₂, heq, P, B, hPB, hPr, hBsum, fun x hx => ?_⟩
  rw [euclideanAnnulus_zero] at hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := h1.trans hx.1
    simp [euclideanNorm, euclideanNormSq] at this
  have h := hsum x (by rw [inv_inv]; exact hx.1) (by rw [inv_inv]; exact hx.2)
  rwa [cliffordCoordinates_apply, rightSphericalTransform_sphericalTransform f hx0,
    ← cliffordCoordinates_apply] at h

end CliffordAnalysis

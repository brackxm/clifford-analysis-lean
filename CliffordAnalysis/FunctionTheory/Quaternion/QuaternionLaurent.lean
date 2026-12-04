/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionOuterSeries
public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicAnnulusCauchy

/-!
# Laurent's expansion for `Dᵏ`

[Bra76b, Theorem 3.1, p. 142]: a left-`(k)`-monogenic `f : ℝ⁴ → ℍ` near the closed annulus
`r₁ ≤ |y| ≤ R₁` is, in the open annulus, the sum
`∑ₙ ∑_{m<k} ∑_s ((x₀ᵐ/m!)/(n−m)!) (z_s(x) a^{(m)}_s + Q_s(x) b^{(m)}_s)` of its inner series in Fueter's
polynomials and its outer series in the outer functions (`hasSum_quaternionLaurent`).

## The argument

Cauchy's formula on the annulus writes `f = F₂ − F₁`, the Cauchy-type integrals over the two
spheres (`eq_sum_quaternionBallFlux_sub_annulus`); `F₂` is left-`(k)`-monogenic in `|x| < R₁`
and so its second Taylor series there (`hasSum_fueterSeries_of_euclideanBall_subset`), and `F₁` is
its outer series for `|x| > r₁` (`hasSum_quaternionCauchyTypeIntegral_outer`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

open ClassicalAnalysis

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ

/-- **Laurent's expansion** [Bra76b, Theorem 3.1]: for `f` left-`(k)`-monogenic near the closed
annulus `r₁ ≤ |y| ≤ R₁`, `k ≥ 1`, at every `x` with `r₁ < |x| < R₁`,
`f(x) = ∑ₙ ∑_{m<min(k,n+1)} ∑_s ((x₀ᵐ/m!)/(n−m)!) (z_s(x) ∂_s DᵐF₂(0) − Q_s(x) ∫_{|u|=r₁} z_s(u) dσ_u G^{(m)}(u))`,
`F₂` the Cauchy-type integral of `f` over `|u| = R₁` and `G^{(m)}` the data of the outer integral
over `|u| = r₁`. -/
theorem hasSum_quaternionLaurent {k : ℕ} (hk : 0 < k) {r₁ R₁ : ℝ} (h1 : 0 < r₁) (h12 : r₁ < R₁)
    {f : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    (hsub : euclideanClosedAnnulus 0 r₁ R₁ ⊆ U) (hf : ContDiffOn ℝ k f U)
    (hD : EqOn (quaternionDirac^[k] f) 0 U) {x : EuclideanPoint 4}
    (hx : x ∈ euclideanAnnulus 0 r₁ R₁) :
    HasSum (fun n => ∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
      (x 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) •
        (fueterProduct s x * quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m]
          (quaternionCauchyTypeIntegral k 0 R₁ fun j => quaternionDirac^[j] f)) 0 -
        quaternionOuterFunction s x * quaternionBallFlux 0 r₁ (fueterProduct s)
          (quaternionOuterData k (fun j => quaternionDirac^[j] f) m)))
      (f x) := by
  have hg : ContDiffOn ℝ (k - 1 : ℕ) f U := hf.of_le (by exact_mod_cast Nat.sub_le k 1)
  have hsph : ∀ R, r₁ ≤ R → R ≤ R₁ → ∀ u, euclideanNorm u = R → u ∈ U :=
    fun R hR1 hR2 u hu => hsub ⟨by simpa [hu] using hR1, by simpa [hu] using hR2⟩
  -- the inner part
  obtain ⟨h2s, h2D⟩ := quaternionCauchyTypeIntegral_dirac_spec (c := 0) (h1.trans h12) hU
    (fun u hu => hsph R₁ h12.le le_rfl u (by simpa using hu)) hg
  set F₂ := quaternionCauchyTypeIntegral k 0 R₁ fun j => quaternionDirac^[j] f
  set B : Set (EuclideanPoint 4) := {y | euclideanNorm (y - 0) ≠ R₁}
  have hBo : IsOpen B := isOpen_ne_fun (continuous_euclideanNorm.comp (by fun_prop)) continuous_const
  have hball : euclideanBall 0 R₁ ⊆ B := fun y hy => ne_of_lt hy
  have hxb : x ∈ euclideanBall 0 R₁ := hx.2
  have hin := hasSum_fueterSeries_of_euclideanBall_subset hBo (h2s.of_le (by exact_mod_cast le_top))
    h2D hball hxb
  simp only [sub_zero, Pi.zero_apply] at hin
  -- the outer part
  have hout := hasSum_quaternionCauchyTypeIntegral_outer h1
    (continuous_quaternionDirac_iterate_sphere h1 hU
      (fun u hu => hsph r₁ le_rfl h12.le u hu) hg) (by simpa using hx.1)
  have hfx : f x = F₂ x - quaternionCauchyTypeIntegral k 0 r₁ (fun j => quaternionDirac^[j] f) x := by
    rw [eq_sum_quaternionBallFlux_sub_annulus hk h1 hx hU hsub hf hD]
    simp only [F₂, quaternionCauchyTypeIntegral, smul_sub, Finset.sum_sub_distrib]
  rw [hfx]
  refine (hin.sub hout).congr_fun fun n => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_sub]

/-- The Laurent domain of conditions (S): `r < r₁`, `R₁ < R`, `(√2 + 1)r₁ < (√2 − 1)R₁` give
`0 < r₁ < R₁`, `r₁ ≤ |y| ≤ R₁` inside `r < |y| < R`, and the Laurent domain inside
`r₁ < |x| < R₁`. -/
theorem laurentDomain_spec {r R r₁ R₁ : ℝ} (hr : 0 < r) (hrr : r < r₁) (hRR : R₁ < R)
    (hS : (Real.sqrt 2 + 1) * r₁ < (Real.sqrt 2 - 1) * R₁) {x : EuclideanPoint 4}
    (hx : x ∈ euclideanAnnulus 0 ((Real.sqrt 2 + 1) * r₁) ((Real.sqrt 2 - 1) * R₁)) :
    0 < r₁ ∧ r₁ < R₁ ∧ IsOpen (euclideanAnnulus (0 : EuclideanPoint 4) r R) ∧
      euclideanClosedAnnulus (0 : EuclideanPoint 4) r₁ R₁ ⊆ euclideanAnnulus 0 r R ∧
      x ∈ euclideanAnnulus (0 : EuclideanPoint 4) r₁ R₁ := by
  have h2 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3 : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hr₁ : 0 < r₁ := hr.trans hrr
  have hR₁ : 0 < R₁ := by
    by_contra h
    have h' : R₁ ≤ 0 := not_lt.1 h
    nlinarith
  have hU : IsOpen (euclideanAnnulus (0 : EuclideanPoint 4) r R) :=
    (isOpen_lt continuous_const (continuous_euclideanNorm.comp (by fun_prop))).inter
      (isOpen_lt (continuous_euclideanNorm.comp (by fun_prop)) continuous_const)
  have hx' : x ∈ euclideanAnnulus (0 : EuclideanPoint 4) r₁ R₁ :=
    ⟨lt_of_le_of_lt (by nlinarith) hx.1, lt_of_lt_of_le hx.2 (by nlinarith)⟩
  exact ⟨hr₁, lt_trans hx'.1 hx'.2, hU,
    fun y hy => ⟨lt_of_lt_of_le hrr hy.1, lt_of_le_of_lt hy.2 hRR⟩, hx'⟩

/-- **Laurent's expansion in a Laurent domain** [Bra76b, Theorem 3.1]: `f` left-`(k)`-monogenic in
the open annulus `r < |x| < R`, the conditions (S), `r < r₁`, `R₁ < R`,
`(√2 + 1)r₁ < (√2 − 1)R₁`, and `x` in the associated Laurent domain
`(√2 + 1)r₁ < |x| < (√2 − 1)R₁`. -/
theorem hasSum_quaternionLaurent_laurentDomain {k : ℕ} (hk : 0 < k) {r R r₁ R₁ : ℝ} (hr : 0 < r)
    (hrr : r < r₁) (hRR : R₁ < R) (hS : (Real.sqrt 2 + 1) * r₁ < (Real.sqrt 2 - 1) * R₁)
    {f : EuclideanPoint 4 → ℍ} (hf : ContDiffOn ℝ k f (euclideanAnnulus 0 r R))
    (hD : EqOn (quaternionDirac^[k] f) 0 (euclideanAnnulus 0 r R)) {x : EuclideanPoint 4}
    (hx : x ∈ euclideanAnnulus 0 ((Real.sqrt 2 + 1) * r₁) ((Real.sqrt 2 - 1) * R₁)) :
    HasSum (fun n => ∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
      (x 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) •
        (fueterProduct s x * quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m]
          (quaternionCauchyTypeIntegral k 0 R₁ fun j => quaternionDirac^[j] f)) 0 -
        quaternionOuterFunction s x * quaternionBallFlux 0 r₁ (fueterProduct s)
          (quaternionOuterData k (fun j => quaternionDirac^[j] f) m)))
      (f x) :=
  have ⟨hr₁, h12, hU, hsub, hx'⟩ := laurentDomain_spec hr hrr hRR hS hx
  hasSum_quaternionLaurent hk hr₁ h12 hU hsub hf hD hx'

end CliffordAnalysis

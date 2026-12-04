/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.Cauchy
public import CliffordAnalysis.Harmonic.SphericalMonogenicSeries
public import CliffordAnalysis.Distribution.FundamentalSolution
public import CliffordAnalysis.Spherical.SphericalTransform

/-!
# The Taylor series of a spherical transform

[BDS82, 13.8, p. 106]: for `g` monogenic outside a ball and vanishing at infinity, with Laurent
series `g = ∑ₖ I* Bₖ`, `Bₖ ∈ M⁺(k)` (`exists_hasSum_outerMonogenic`), the spherical transform is `s
g(u) = −∑ₖ B̄ₖ(u)` in the punctured inverted ball, a series of right inner spherical monogenics
(`exists_hasSum_sphericalTransform`), since `I* I* = −1`. Conversely [BDS82, 13.10, p. 107], for `f`
monogenic in `B(0, R)`, `n ≥ 3`, the weighted series `∑ₖ (n − 2)/(n + 2k − 2) s(Pₖ f)` converges on
`|u| > 1/R` to a right monogenic function vanishing at infinity
(`exists_hasSum_weighted_sphericalTransform`): the weighted Taylor series is monogenic by 11.3.6
(`monogenic_and_taylor_of_tendstoLocallyUniformlyOn`), and its spherical transform decays like
`|u|^{1−n}`. Outside a ball [BDS82, 13.11, p. 107], the weighted series of the `s(I* Bₖ)` converges
on `0 < |u| < 1/ρ` to a function right monogenic on `B(0, 1/ρ)`
(`exists_hasSum_weighted_sphericalTransform_outer`), `Bₖ(x) = −K(x) (I* Bₖ)(x/|x|²)` carrying the
bounds of the Laurent series inside (`exists_summable_norm_realize_le_of_outer`); the argument
works for any weights `0 ≤ cₖ ≤ 1` (`exists_hasSum_smul_sphericalTransform_outer`). Together
[BDS82, 13.12, pp. 107–108]: for `f = f₁ + f₂` split into a part monogenic in `B(0, R₂)` and one
monogenic outside `B(0, R₁)` vanishing at infinity, the sum of the two weighted series is right
monogenic in `1/R₂ < |u| < 1/R₁` (`exists_hasSum_adjoint`).
These weights are applied to `(I* ·)‾`; the source applies them to its printed transform, `1 + 2a/(m
− 1)` times this one on degree `a`, where they cancel exactly
(`AnalyticFunctional/SphericalTransformDirac.lean`), and its adjoint `f̃` is `(I* f)‾`
(`AnalyticFunctional/SphericalTransformAdjoint.lean`); the sum here is a weighted variant of it.
That the Laurent series of a monogenic function in the annulus give such a splitting is in
`FunctionTheory/LaurentSplitting.lean`. For `f` monogenic in `B(0, R)` itself [BDS82, 13.5, pp.
104–105], `s f = ∑ₖ s(Pₖ f)` on `|u| > 1/R`, the Laurent series of `s f` in right outer spherical
monogenics (`hasSum_sphericalTransform_cliffordTaylorTerm`): `s` acts pointwise on the Taylor
series.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- **The Taylor series of a spherical transform** [BDS82, 13.8, p. 106], `n ≥ 3`: for `g` monogenic
on `|y| > ρ` and vanishing at infinity there are `Bₖ ∈ M⁺(k)` with `g = ∑ₖ I* Bₖ` there and
`s g(u) = −∑ₖ B̄ₖ(u)` for `0 < |u| < 1/ρ`, in coordinates. -/
theorem exists_hasSum_sphericalTransform (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hD : Set.EqOn (smoothDirac g) 0 {y | ρ < euclideanNorm y})
    (hlim : Tendsto (cliffordCoordinates g) (Filter.cocompact _) (𝓝 0)) :
    ∃ B : ℕ → CliffordPolynomial n, (∀ k, B k ∈ homogeneousMonogenicSubmodule n k) ∧
      ∀ u : EuclideanPoint n, u ≠ 0 → euclideanNorm u < ρ⁻¹ →
        HasSum (fun k => euclideanCliffordCoordinateEquiv n
          (-cliffordConj (cliffordPolynomialRealize n (B k) u)))
          (euclideanCliffordCoordinateEquiv n (sphericalTransform g u)) := by
  obtain ⟨B, hB, hsum, -⟩ := exists_hasSum_outerMonogenic hn hρ hg hD hlim
  refine ⟨B, hB, fun u hu0 hu => ?_⟩
  set y := inversionMap u
  have hNu : 0 < euclideanNormSq u :=
    lt_of_le_of_ne (euclideanNormSq_nonneg u) (euclideanNormSq_ne_zero hu0).symm
  have hy : ρ < euclideanNorm y := by
    have hn' : euclideanNorm y = (euclideanNorm u)⁻¹ := by
      simp only [euclideanNorm, y, euclideanNormSq_inversionMap, Real.sqrt_inv]
    have hpos : 0 < euclideanNorm u := Real.sqrt_pos.2 hNu
    rw [hn']
    exact (lt_inv_comm₀ hpos hρ).1 hu
  set Φ : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
    sphericalTransformCoordCLM n u
  have h := (hsum y hy).mapL Φ
  convert h using 1
  · funext k
    simp only [Φ, sphericalTransformCoordCLM_apply, LinearEquiv.symm_apply_apply]
    rw [← smoothInversion_realize_eq ((mem_homogeneousMonogenicSubmodule _).1 (hB k)).1]
    have := smoothInversion_smoothInversion (f := cliffordPolynomialRealize n (B k)) hu0
    simp only [smoothInversion] at this ⊢
    rw [this, map_neg]
    simp only [map_neg]
  · simp [Φ, sphericalTransform, smoothConj, smoothInversion, cliffordCoordinates_apply, y]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **Weighted Taylor terms as spherical monogenics**: for `f` monogenic of class `C²` on an open
`Ω ∋ 0` and any weights `aₖ`, there are `Pₖ ∈ M⁺(k)` realizing `aₖ T_k f`, `T_k f` the Taylor
terms at `0` (`exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm`). -/
theorem exists_homogeneousMonogenic_realize_eq_smul_cliffordTaylorTerm (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω)
    (h0 : euclideanSpaceEquiv n 0 ∈ Ω) (a : ℕ → ℝ) :
    ∃ P : ℕ → CliffordPolynomial n, (∀ k, P k ∈ homogeneousMonogenicSubmodule n k) ∧
      ∀ k, cliffordPolynomialRealize n (P k) = a k • cliffordTaylorTerm f 0 k := by
  choose Q hQ hQeq using fun k =>
    exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm hn hΩ hf hD (y₀ := 0) h0 k
  exact ⟨fun k => a k • Q k, fun k => Submodule.smul_mem _ _ (hQ k), fun k => by
    simp only [map_smul, hQeq k]⟩

/-- **The weighted series of spherical transforms** [BDS82, 13.10, p. 107], `n ≥ 3`: for `f` monogenic on
`B(0, R)`, with Taylor terms `Pₖ f`, the series `∑ₖ (n − 2)/(n + 2k − 2) s(Pₖ f)(u)` converges on
`|u| > 1/R` to a right monogenic function vanishing at infinity: the spherical transform of the
monogenic `∑ₖ (n − 2)/(n + 2k − 2) Pₖ f` (11.3.6). -/
theorem exists_hasSum_weighted_sphericalTransform (hn : 3 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ} (hR : 0 < R)
    (hB : ball (0 : 𝔼) R ⊆ euclideanSpaceEquiv n ⁻¹' Ω) :
    ∃ P : ℕ → CliffordPolynomial n, (∀ k, P k ∈ homogeneousMonogenicSubmodule n k) ∧
      (∀ k, cliffordPolynomialRealize n (P k) =
        (((n : ℝ) - 2) / (n + 2 * k - 2) * ((k.factorial : ℝ))⁻¹) • cliffordTaylorTerm f 0 k) ∧
      ∃ g : EuclideanPoint n → EuclideanCliffordAlgebra n,
        SmoothRightMonogenicOnNhd g {u | u ≠ 0 ∧ R⁻¹ < euclideanNorm u} ∧
        Tendsto (cliffordCoordinates g) (Filter.cocompact _) (𝓝 0) ∧
        ∀ u : EuclideanPoint n, u ≠ 0 → R⁻¹ < euclideanNorm u →
          HasSum (fun k => euclideanCliffordCoordinateEquiv n
            (sphericalTransform (cliffordPolynomialRealize n (P k)) u))
            (euclideanCliffordCoordinateEquiv n (g u)) := by
  set e := euclideanSpaceEquiv n
  set E := euclideanCliffordCoordinateEquiv n
  have hn2 : 2 ≤ n := by omega
  have h0 : e 0 ∈ Ω := hB (mem_ball_self hR)
  set c : ℕ → ℝ := fun k => ((n : ℝ) - 2) / (n + 2 * k - 2)
  have hc0 : ∀ k, 0 ≤ c k := fun k => by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact div_nonneg (by linarith) (by linarith)
  have hc1 : ∀ k, c k ≤ 1 := fun k => by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [div_le_one (by linarith)]; linarith
  obtain ⟨P, hP, hPr⟩ := exists_homogeneousMonogenic_realize_eq_smul_cliffordTaylorTerm hn2 hΩ hf
    hD h0 fun k => c k * ((k.factorial : ℝ))⁻¹
  -- the bounds
  have hbd : ∀ ρ, ρ < R → ∃ C : ℕ → ℝ, Summable C ∧ ∀ k, ∀ x ∈ closedBall (0 : 𝔼) ρ,
      ‖cliffordCoordinatesL2 (cliffordPolynomialRealize n (P k)) x‖ ≤ C k := by
    intro ρ hρ
    obtain ⟨C, hC, hCb⟩ := exists_summable_norm_cliffordTaylorTerm_le hn2 hΩ hf hD hB hρ
    refine ⟨C, hC, fun k x hx => ?_⟩
    have := hCb k x hx
    rw [sub_zero] at this
    rw [hPr, show cliffordCoordinatesL2 ((c k * ((k.factorial : ℝ))⁻¹) • cliffordTaylorTerm f 0 k) x =
        c k • (((k.factorial : ℝ))⁻¹ • cliffordCoordinatesL2 (cliffordTaylorTerm f 0 k) x) by
      simp [cliffordCoordinatesL2, cliffordCoordinates, smul_smul], norm_smul,
      Real.norm_of_nonneg (hc0 k)]
    calc c k * _ ≤ 1 * C k := mul_le_mul (hc1 k) this (norm_nonneg _) zero_le_one
      _ = C k := one_mul _
  -- the monogenic sum
  set F : EuclideanPoint n → EuclideanCliffordAlgebra n := fun y =>
    E.symm (∑' k, cliffordCoordinatesL2 (cliffordPolynomialRealize n (P k)) (e.symm y))
  have hFL2 : cliffordCoordinatesL2 F =
      fun x => ∑' k, cliffordCoordinatesL2 (cliffordPolynomialRealize n (P k)) x := by
    funext x; simp [F, cliffordCoordinatesL2, cliffordCoordinates, e, E]
  have hconv : TendstoLocallyUniformlyOn (fun N x => ∑ k ∈ Finset.range N,
      cliffordCoordinatesL2 (cliffordPolynomialRealize n (P k)) x) (cliffordCoordinatesL2 F) atTop
      (ball 0 R) := by
    rw [hFL2]
    refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx => ?_
    have hxR : ‖x‖ < R := by simpa using hx
    obtain ⟨C, hC, hCb⟩ := hbd ((‖x‖ + R) / 2) (by linarith)
    refine ⟨closedBall 0 ((‖x‖ + R) / 2), mem_nhdsWithin_of_mem_nhds (mem_of_superset
      (isOpen_ball.mem_nhds (by rw [mem_ball, dist_zero_right]; linarith)) ball_subset_closedBall),
      tendstoUniformlyOn_tsum_nat hC fun k y hy => hCb k y hy⟩
  obtain ⟨⟨hFc, hFD⟩, -⟩ := monogenic_and_taylor_of_tendstoLocallyUniformlyOn hn2 hP hR hconv
  have hΩ' : IsOpen (e.symm ⁻¹' ball (0 : 𝔼) R) := isOpen_ball.preimage e.symm.continuous
  have hFm := smoothMonogenicOnNhd_of_cliffordContDiffOn hn2 hΩ' hFc hFD
  have hsT := hFm.sphericalTransform
  have hinv : ∀ u : EuclideanPoint n, u ≠ 0 → R⁻¹ < euclideanNorm u →
      e.symm (inversionMap u) ∈ ball (0 : 𝔼) R := fun u hu0 hu => by
    have hpos : 0 < euclideanNorm u := lt_trans (inv_pos.2 hR) hu
    rw [mem_ball, dist_zero_right, ← euclideanNorm_euclideanSpaceEquiv,
      ContinuousLinearEquiv.apply_symm_apply, euclideanNorm_inversionMap]
    exact (inv_lt_comm₀ hR hpos).1 hu
  refine ⟨P, hP, hPr, sphericalTransform F, fun u hu => hsT u ⟨hu.1, hinv u hu.1 hu.2⟩, ?_, ?_⟩
  · obtain ⟨C, hC, hCb⟩ := hbd (R / 2) (by linarith)
    obtain ⟨CE, hCE0, hCE⟩ := exists_norm_cliffordCoordinates_cauchyKernel_le n
    set M := ‖cliffordConjCoord n‖ * ‖cliffordMulCoord n‖ * CE * ∑' k, C k
    have hEn : Tendsto (fun u : EuclideanPoint n => euclideanNorm u) (Filter.cocompact _) atTop := by
      refine tendsto_atTop_mono (fun u => ?_) tendsto_norm_cocompact_atTop
      rw [euclideanNorm, ← Real.sqrt_sq (norm_nonneg u)]
      exact Real.sqrt_le_sqrt (sq_norm_le_euclideanNormSq u)
    have hpow : Tendsto (fun u : EuclideanPoint n => euclideanNorm u ^ (1 - (n : ℝ)))
        (Filter.cocompact _) (𝓝 0) := by
      rw [show (1 : ℝ) - n = -((n : ℝ) - 1) by ring]
      exact (tendsto_rpow_neg_atTop (by
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn
        linarith)).comp hEn
    have hlim := hpow.const_mul M
    rw [mul_zero] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hEn.eventually (eventually_ge_atTop (2 / R))] with u hu
    have hpos : 0 < euclideanNorm u := lt_of_lt_of_le (by positivity) hu
    have hu0 : u ≠ 0 := fun h => by simp [h, euclideanNorm, euclideanNormSq] at hpos
    have hy : e.symm (inversionMap u) ∈ closedBall (0 : 𝔼) (R / 2) := by
      rw [mem_closedBall, dist_zero_right, ← euclideanNorm_euclideanSpaceEquiv,
        ContinuousLinearEquiv.apply_symm_apply, euclideanNorm_inversionMap]
      rw [inv_le_comm₀ hpos (by positivity)]
      calc (R / 2)⁻¹ = 2 / R := by rw [inv_div]
        _ ≤ euclideanNorm u := hu
    have hF : ‖E (F (inversionMap u))‖ ≤ ∑' k, C k := by
      simp only [F, E, LinearEquiv.apply_symm_apply]
      exact tsum_of_norm_bounded hC.hasSum fun k => hCb k _ hy
    have heq : cliffordCoordinates (sphericalTransform F) u = cliffordConjCoord n
        (cliffordMulCoord n (E (cauchyKernel n u)) (E (F (inversionMap u)))) := by
      simp [E, sphericalTransform, smoothConj, smoothInversion, cliffordCoordinates_apply,
        cliffordConjCoord_apply, cliffordMulCoord_apply]
    rw [heq]
    have hK : ‖E (cauchyKernel n u)‖ ≤ CE * euclideanNorm u ^ (1 - (n : ℝ)) := hCE u
    calc _ ≤ ‖cliffordConjCoord n‖ * ‖cliffordMulCoord n (E (cauchyKernel n u))
            (E (F (inversionMap u)))‖ := (cliffordConjCoord n).le_opNorm _
      _ ≤ ‖cliffordConjCoord n‖ * (‖cliffordMulCoord n‖ * ‖E (cauchyKernel n u)‖ *
            ‖E (F (inversionMap u))‖) :=
          mul_le_mul_of_nonneg_left ((cliffordMulCoord n).le_opNorm₂ _ _) (norm_nonneg _)
      _ ≤ ‖cliffordConjCoord n‖ * (‖cliffordMulCoord n‖ * (CE * euclideanNorm u ^ (1 - (n : ℝ))) *
            ∑' k, C k) := by gcongr
      _ = M * euclideanNorm u ^ (1 - (n : ℝ)) := by simp only [M]; ring
  · intro u hu0 hu
    obtain ⟨C, hC, hCb⟩ := hbd ((‖e.symm (inversionMap u)‖ + R) / 2) (by
      have := hinv u hu0 hu; rw [mem_ball, dist_zero_right] at this; linarith)
    have hsumm : Summable fun k =>
        cliffordCoordinatesL2 (cliffordPolynomialRealize n (P k)) (e.symm (inversionMap u)) :=
      Summable.of_norm_bounded hC fun k => hCb k _ (by
        rw [mem_closedBall, dist_zero_right]
        have := hinv u hu0 hu; rw [mem_ball, dist_zero_right] at this; linarith)
    set Φ : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
      sphericalTransformCoordCLM n u
    have h := hsumm.hasSum.mapL Φ
    convert h using 1
    · funext k
      simp [Φ, E, sphericalTransform, smoothConj, smoothInversion, cliffordCoordinatesL2,
        cliffordCoordinates, e]
    · simp [Φ, E, F, sphericalTransform, smoothConj, smoothInversion, cliffordCoordinatesL2,
        cliffordCoordinates, e]

/-- **The inner bound from the Laurent bound outside a ball**, `n ≥ 2`: for `Bₖ ∈ M⁺(k)` whose
outer terms `I* Bₖ` are bounded on every `|y| ≥ ρ' > ρ` by a summable sequence
(`exists_hasSum_outerMonogenic`), and `r < 1/ρ`, the `Bₖ` are bounded on `|x| ≤ r` by a summable
sequence: by homogeneity `|Bₖ(x)| ≤ |Bₖ(z)|` for some `|z| = r`, and `Bₖ(z) = −E(z) (I* Bₖ)(z/|z|²)`
with `|z/|z|²| = 1/r > ρ`. -/
theorem exists_summable_norm_realize_le_of_outer (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ)
    {B : ℕ → CliffordPolynomial n} (hB : ∀ k, B k ∈ homogeneousMonogenicSubmodule n k)
    (hnorm : ∀ ρ', ρ < ρ' → ∃ C : ℕ → ℝ, Summable C ∧ ∀ j (y : EuclideanPoint n),
      ρ' ≤ euclideanNorm y → ‖euclideanCliffordCoordinateEquiv n
        ((euclideanNorm y ^ (n + 2 * j))⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm n) y *
          cliffordPolynomialRealize n (B j) y))‖ ≤ C j)
    {r₀ : ℝ} (hr₀ : r₀ < ρ⁻¹) :
    ∃ C : ℕ → ℝ, Summable C ∧ ∀ (k : ℕ) (x : EuclideanPoint n), euclideanNorm x ≤ r₀ →
      ‖euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n (B k) x)‖ ≤ C k := by
  set E := euclideanCliffordCoordinateEquiv n
  set r := max r₀ (ρ⁻¹ / 2)
  have hr : 0 < r := lt_max_of_lt_right (by positivity)
  have hrρ : r < ρ⁻¹ := max_lt hr₀ (by linarith [inv_pos.2 hρ])
  have hI : ∀ k y, smoothInversion (cliffordPolynomialRealize n (B k)) y =
      (euclideanNorm y ^ (n + 2 * k))⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm n) y *
        cliffordPolynomialRealize n (B k) y) := fun k y =>
    smoothInversion_realize_eq ((mem_homogeneousMonogenicSubmodule _).1 (hB k)).1 y
  obtain ⟨CE, hCE0, hCE⟩ := exists_norm_cliffordCoordinates_cauchyKernel_le n
  obtain ⟨C, hC, hCb⟩ := hnorm r⁻¹ (by rwa [lt_inv_comm₀ hρ hr])
  refine ⟨fun k => ‖cliffordMulCoord n‖ * (CE * r ^ (1 - (n : ℝ))) * C k,
    (hC.mul_left _), fun k x hx₀ => ?_⟩
  have hx : euclideanNorm x ≤ r := hx₀.trans (le_max_left _ _)
  -- a point `z` on the sphere `|z| = r` with `x = t z`, `0 ≤ t ≤ 1`
  obtain ⟨z, t, hz, ht0, ht1, hxz⟩ : ∃ z : EuclideanPoint n, ∃ t : ℝ, euclideanNorm z = r ∧
      0 ≤ t ∧ t ≤ 1 ∧ x = t • z := by
    rcases eq_or_ne x 0 with rfl | hx0
    · refine ⟨r • standardBasisVector ⟨0, by omega⟩, 0, ?_, le_rfl, zero_le_one, by simp⟩
      rw [euclideanNorm, euclideanNormSq_smul, show euclideanNormSq
        (standardBasisVector (⟨0, by omega⟩ : Fin n)) = 1 by
          simp [euclideanNormSq, standardBasisVector, Pi.single_apply], mul_one,
        Real.sqrt_sq hr.le]
    · have hxp : 0 < euclideanNorm x := by
        rw [euclideanNorm, Real.sqrt_pos]
        exact lt_of_le_of_ne (euclideanNormSq_nonneg x) (euclideanNormSq_ne_zero hx0).symm
      refine ⟨(r / euclideanNorm x) • x, euclideanNorm x / r, ?_, by positivity,
        (div_le_one hr).2 hx, ?_⟩
      · rw [euclideanNorm, euclideanNormSq_smul, ← sq_euclideanNorm, ← mul_pow,
          Real.sqrt_sq (by positivity), div_mul_cancel₀ _ hxp.ne']
      · rw [smul_smul, div_mul_div_cancel₀ hr.ne', div_self hxp.ne', one_smul]
  have hz0 : z ≠ 0 := fun h => by
    rw [h] at hz; simp [euclideanNorm, euclideanNormSq] at hz; linarith
  have hhom := cliffordPolynomialRealize_smul_of_mem_homogeneous
    ((mem_homogeneousMonogenicSubmodule _).1 (hB k)).1 t z
  rw [hxz, hhom, map_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg ht0 k)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht0 ht1)).trans ?_
  -- `B(z) = −K(z) (I* B)(z')`, `z'` the inverse point
  have hKK := cauchyKernel_mul_cauchyKernel_inversionMap hz0
  have hzz : inversionMap (inversionMap z) = z := inversionMap_inversionMap hz0
  have hrel : cliffordPolynomialRealize n (B k) z =
      -(cauchyKernel n z *
        smoothInversion (cliffordPolynomialRealize n (B k)) (inversionMap z)) := by
    simp only [smoothInversion, hzz, ← mul_assoc, hKK, neg_one_mul, neg_neg]
  have hy : r⁻¹ ≤ euclideanNorm (inversionMap z) := by rw [euclideanNorm_inversionMap, hz]
  have hCk := hCb k (inversionMap z) hy
  rw [← hI] at hCk
  rw [hrel, map_neg, norm_neg, ← cliffordMulCoord_apply]
  refine ((cliffordMulCoord n).le_opNorm₂ _ _).trans ?_
  have hKz := hCE z
  rw [hz] at hKz
  have h1 : ‖E (cauchyKernel n z)‖ ≤ CE * r ^ (1 - (n : ℝ)) := by
    simpa [cliffordCoordinates_apply] using hKz
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (cliffordMulCoord n).opNorm_nonneg) hCk
    (norm_nonneg _)
    (mul_nonneg (cliffordMulCoord n).opNorm_nonneg (mul_nonneg hCE0 (Real.rpow_nonneg hr.le _)))

/-- **Weighted series of spherical transforms outside a ball**, `n ≥ 3`, for any weights
`0 ≤ cₖ ≤ 1`: for `g` monogenic on `|y| > ρ` and vanishing at infinity, with Laurent series
`g = ∑ₖ I* Bₖ`, the series `∑ₖ cₖ s(I* Bₖ)(u)` converges on `0 < |u| < 1/ρ` to a function right
monogenic on `B(0, 1/ρ)`: the conjugate of the monogenic `−∑ₖ cₖ Bₖ`,
`Bₖ(x) = −K(x) (I* Bₖ)(x/|x|²)` carrying the bounds of the Laurent series inside
(`exists_summable_norm_realize_le_of_outer`). -/
theorem exists_hasSum_smul_sphericalTransform_outer (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hD : Set.EqOn (smoothDirac g) 0 {y | ρ < euclideanNorm y})
    (hlim : Tendsto (cliffordCoordinates g) (Filter.cocompact _) (𝓝 0)) {c : ℕ → ℝ}
    (hc0 : ∀ k, 0 ≤ c k) (hc1 : ∀ k, c k ≤ 1) :
    ∃ B : ℕ → CliffordPolynomial n, (∀ k, B k ∈ homogeneousMonogenicSubmodule n k) ∧
      (∀ y, ρ < euclideanNorm y → HasSum (fun k => euclideanCliffordCoordinateEquiv n
        (smoothInversion (cliffordPolynomialRealize n (B k)) y)) (cliffordCoordinates g y)) ∧
      ∃ h : EuclideanPoint n → EuclideanCliffordAlgebra n,
        SmoothRightMonogenicOnNhd h {u | euclideanNorm u < ρ⁻¹} ∧
        ∀ u : EuclideanPoint n, u ≠ 0 → euclideanNorm u < ρ⁻¹ →
          HasSum (fun k : ℕ => euclideanCliffordCoordinateEquiv n (c k •
            sphericalTransform (smoothInversion (cliffordPolynomialRealize n (B k))) u))
            (euclideanCliffordCoordinateEquiv n (h u)) := by
  set e := euclideanSpaceEquiv n
  set E := euclideanCliffordCoordinateEquiv n
  have hn2 : 2 ≤ n := by omega
  obtain ⟨B, hB, hsum, hnorm⟩ := exists_hasSum_outerMonogenic hn hρ hg hD hlim
  have hI : ∀ k y, smoothInversion (cliffordPolynomialRealize n (B k)) y =
      (euclideanNorm y ^ (n + 2 * k))⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm n) y *
        cliffordPolynomialRealize n (B k) y) := fun k y =>
    smoothInversion_realize_eq ((mem_homogeneousMonogenicSubmodule _).1 (hB k)).1 y
  set P : ℕ → CliffordPolynomial n := fun k => (-c k) • B k
  have hP : ∀ k, P k ∈ homogeneousMonogenicSubmodule n k := fun k => Submodule.smul_mem _ _ (hB k)
  -- bounds on balls `|x| ≤ r < 1/ρ`
  have hbd : ∀ r, 0 < r → r < ρ⁻¹ → ∃ C : ℕ → ℝ, Summable C ∧ ∀ k, ∀ x : EuclideanPoint n,
      euclideanNorm x ≤ r → ‖E (cliffordPolynomialRealize n (P k) x)‖ ≤ C k := by
    intro r _ hrρ
    obtain ⟨C, hC, hCb⟩ := exists_summable_norm_realize_le_of_outer hn2 hρ hB hnorm hrρ
    refine ⟨C, hC, fun k x hx => ?_⟩
    simp only [P, map_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (hc0 k)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc1 k)).trans (hCb k x hx)
  -- the monogenic sum
  set F : EuclideanPoint n → EuclideanCliffordAlgebra n := fun y =>
    E.symm (∑' k, cliffordCoordinatesL2 (cliffordPolynomialRealize n (P k)) (e.symm y))
  have hFL2 : cliffordCoordinatesL2 F =
      fun x => ∑' k, cliffordCoordinatesL2 (cliffordPolynomialRealize n (P k)) x := by
    funext x; simp [F, cliffordCoordinatesL2, cliffordCoordinates, e, E]
  have hbdL2 : ∀ r, 0 < r → r < ρ⁻¹ → ∃ C : ℕ → ℝ, Summable C ∧ ∀ k, ∀ x ∈ closedBall (0 : 𝔼) r,
      ‖cliffordCoordinatesL2 (cliffordPolynomialRealize n (P k)) x‖ ≤ C k := by
    intro r hr hrρ
    obtain ⟨C, hC, hCb⟩ := hbd r hr hrρ
    refine ⟨C, hC, fun k x hx => hCb k (e x) ?_⟩
    rw [euclideanNorm_euclideanSpaceEquiv]
    simpa using hx
  have hconv : TendstoLocallyUniformlyOn (fun N x => ∑ k ∈ Finset.range N,
      cliffordCoordinatesL2 (cliffordPolynomialRealize n (P k)) x) (cliffordCoordinatesL2 F) atTop
      (ball 0 ρ⁻¹) := by
    rw [hFL2]
    refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx => ?_
    have hxR : ‖x‖ < ρ⁻¹ := by simpa using hx
    obtain ⟨C, hC, hCb⟩ := hbdL2 ((‖x‖ + ρ⁻¹) / 2) (by positivity) (by linarith)
    refine ⟨closedBall 0 ((‖x‖ + ρ⁻¹) / 2), mem_nhdsWithin_of_mem_nhds (mem_of_superset
      (isOpen_ball.mem_nhds (by rw [mem_ball, dist_zero_right]; linarith)) ball_subset_closedBall),
      tendstoUniformlyOn_tsum_nat hC fun k y hy => hCb k y hy⟩
  obtain ⟨⟨hFc, hFD⟩, -⟩ := monogenic_and_taylor_of_tendstoLocallyUniformlyOn hn2 hP
    (inv_pos.2 hρ) hconv
  have hΩ' : IsOpen (e.symm ⁻¹' ball (0 : 𝔼) ρ⁻¹) := isOpen_ball.preimage e.symm.continuous
  have hFm := smoothMonogenicOnNhd_of_cliffordContDiffOn hn2 hΩ' hFc hFD
  have hset : ∀ u : EuclideanPoint n, euclideanNorm u < ρ⁻¹ → u ∈ e.symm ⁻¹' ball (0 : 𝔼) ρ⁻¹ :=
    fun u hu => by
      rw [Set.mem_preimage, mem_ball, dist_zero_right, ← euclideanNorm_euclideanSpaceEquiv,
        ContinuousLinearEquiv.apply_symm_apply]
      exact hu
  refine ⟨B, hB, fun y hy => by simpa only [hI] using hsum y hy, smoothConj F,
    fun u hu => (hFm u (hset u hu)).smoothRightMonogenicAt_smoothConj, fun u hu0 hu => ?_⟩
  obtain ⟨C, hC, hCb⟩ := hbdL2 ((euclideanNorm u + ρ⁻¹) / 2)
    (by have := euclideanNorm_nonneg u; positivity) (by linarith)
  have hsumm : Summable fun k => cliffordCoordinatesL2 (cliffordPolynomialRealize n (P k)) (e.symm u) :=
    Summable.of_norm_bounded hC fun k => hCb k _ (by
      rw [mem_closedBall, dist_zero_right, ← euclideanNorm_euclideanSpaceEquiv,
        ContinuousLinearEquiv.apply_symm_apply]
      linarith)
  have h := hsumm.hasSum.mapL (cliffordConjCoord n)
  convert h using 1
  · funext k
    have hinv := smoothInversion_smoothInversion (f := cliffordPolynomialRealize n (B k)) hu0
    simp only [sphericalTransform, smoothConj] at hinv ⊢
    rw [hinv]
    simp [P, E, e, cliffordCoordinatesL2, cliffordCoordinates, cliffordConjCoord_apply, map_smul]
  · simp only [smoothConj, F]
    rw [← cliffordConjCoord_apply, LinearEquiv.apply_symm_apply]

/-- **The weighted series of spherical transforms outside a ball** [BDS82, 13.11, p. 107],
`n ≥ 3`: for `g` monogenic on `|y| > ρ` and vanishing at infinity, with Laurent series
`g = ∑ₖ I* Bₖ`, the series `∑ₖ (n − 2)/(n + 2k − 2) s(I* Bₖ)(u)` converges on `0 < |u| < 1/ρ` to a
function right monogenic on `B(0, 1/ρ)`: the conjugate of the monogenic
`−∑ₖ (n − 2)/(n + 2k − 2) Bₖ`. -/
theorem exists_hasSum_weighted_sphericalTransform_outer (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hD : Set.EqOn (smoothDirac g) 0 {y | ρ < euclideanNorm y})
    (hlim : Tendsto (cliffordCoordinates g) (Filter.cocompact _) (𝓝 0)) :
    ∃ B : ℕ → CliffordPolynomial n, (∀ k, B k ∈ homogeneousMonogenicSubmodule n k) ∧
      (∀ y, ρ < euclideanNorm y → HasSum (fun k => euclideanCliffordCoordinateEquiv n
        (smoothInversion (cliffordPolynomialRealize n (B k)) y)) (cliffordCoordinates g y)) ∧
      ∃ h : EuclideanPoint n → EuclideanCliffordAlgebra n,
        SmoothRightMonogenicOnNhd h {u | euclideanNorm u < ρ⁻¹} ∧
        ∀ u : EuclideanPoint n, u ≠ 0 → euclideanNorm u < ρ⁻¹ →
          HasSum (fun k : ℕ => euclideanCliffordCoordinateEquiv n
            ((((n : ℝ) - 2) / (n + 2 * k - 2)) •
              sphericalTransform (smoothInversion (cliffordPolynomialRealize n (B k))) u))
            (euclideanCliffordCoordinateEquiv n (h u)) := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine exists_hasSum_smul_sphericalTransform_outer hn hρ hg hD hlim
    (c := fun k => ((n : ℝ) - 2) / (n + 2 * k - 2)) (fun k => ?_) (fun k => ?_)
  · have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact div_nonneg (by linarith) (by linarith)
  · have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [div_le_one (by linarith)]; linarith

/-- **The adjoint in an annulus** [BDS82, 13.12, Definition, pp. 107–108], `n ≥ 3`, given the
splitting `f = f₁ + f₂` of a monogenic function in `R₁ < |x| < R₂` into a part `f₁` monogenic in
`B(0, R₂)` and a part `f₂` monogenic outside `B(0, R₁)` vanishing at infinity: the weighted sum
`∑ₖ (n − 2)/(n + 2k − 2) s(Pₖ f₁) + ∑ₖ (n − 2)/(n + 2k − 2) s(I* Bₖ)`, `f₂ = ∑ₖ I* Bₖ`, with
`s = (I* ·)‾` — a variant of the source's adjoint `f̃`, which is `(I* f)‾`
(`exists_hasSum_adjoint_sphericalTransformDirac`) —
converges on the inverted annulus `1/R₂ < |u| < 1/R₁` to a right monogenic function — by 13.10 and 13.11, as in
the source. -/
theorem exists_hasSum_adjoint (hn : 3 ≤ n)
    {f₁ f₂ : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf₁ : CliffordContDiffOn 2 f₁ Ω) (hD₁ : Set.EqOn (smoothDirac f₁) 0 Ω)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hB : ball (0 : EuclideanSpace ℝ (Fin n)) R₂ ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    (hf₂ : CliffordContDiffOn 2 f₂ {y | R₁ < euclideanNorm y})
    (hD₂ : Set.EqOn (smoothDirac f₂) 0 {y | R₁ < euclideanNorm y})
    (hlim : Tendsto (cliffordCoordinates f₂) (Filter.cocompact _) (𝓝 0)) :
    ∃ P B : ℕ → CliffordPolynomial n, (∀ k, P k ∈ homogeneousMonogenicSubmodule n k ∧
      B k ∈ homogeneousMonogenicSubmodule n k) ∧
      (∀ k, cliffordPolynomialRealize n (P k) =
        (((n : ℝ) - 2) / (n + 2 * k - 2) * ((k.factorial : ℝ))⁻¹) • cliffordTaylorTerm f₁ 0 k) ∧
      (∀ y, R₁ < euclideanNorm y → HasSum (fun k => euclideanCliffordCoordinateEquiv n
        (smoothInversion (cliffordPolynomialRealize n (B k)) y)) (cliffordCoordinates f₂ y)) ∧
      ∃ F : EuclideanPoint n → EuclideanCliffordAlgebra n,
        SmoothRightMonogenicOnNhd F {u | R₂⁻¹ < euclideanNorm u ∧ euclideanNorm u < R₁⁻¹} ∧
        ∀ u : EuclideanPoint n, R₂⁻¹ < euclideanNorm u → euclideanNorm u < R₁⁻¹ →
          HasSum (fun k : ℕ => euclideanCliffordCoordinateEquiv n
            (sphericalTransform (cliffordPolynomialRealize n (P k)) u +
              (((n : ℝ) - 2) / (n + 2 * k - 2)) •
                sphericalTransform (smoothInversion (cliffordPolynomialRealize n (B k))) u))
            (euclideanCliffordCoordinateEquiv n (F u)) := by
  obtain ⟨P, hP, hPt, g, hg, -, hgsum⟩ :=
    exists_hasSum_weighted_sphericalTransform hn hΩ hf₁ hD₁ hR₂ hB
  obtain ⟨B, hBm, hBsum, h, hh, hhsum⟩ :=
    exists_hasSum_weighted_sphericalTransform_outer hn hR₁ hf₂ hD₂ hlim
  have hne : ∀ u : EuclideanPoint n, R₂⁻¹ < euclideanNorm u → u ≠ 0 := fun u hu h0 => by
    rw [h0, show euclideanNorm (0 : EuclideanPoint n) = 0 by
      simp [euclideanNorm, euclideanNormSq]] at hu
    exact absurd hu (not_lt.mpr (inv_nonneg.mpr hR₂.le))
  refine ⟨P, B, fun k => ⟨hP k, hBm k⟩, hPt, hBsum, fun u => g u + h u, fun u hu => ?_,
    fun u hu₂ hu₁ => ?_⟩
  · exact (hg u ⟨hne u hu.1, hu.1⟩).add (hh u hu.2)
  · simp only [map_add]
    exact (hgsum u (hne u hu₂) hu₂).add (hhsum u (hne u hu₂) hu₁)

/-- **The Laurent series of a spherical transform** [BDS82, 13.5, pp. 104–105], `n ≥ 2`: for `f`
monogenic of class `C²` on an open set containing `B(0, R)`, `s f(u) = ∑ₖ s(Pₖ f)(u)` for `|u| > 1/R`,
`Pₖ f = T_k/k!` the Taylor terms of `f` at `0`; each `s(Pₖ f)` is a right outer spherical monogenic of
order `k` (`sphericalTransform_of_mem_homogeneousMonogenic`), `Pₖ f` being an inner one
(`exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm`). The spherical transform acts pointwise,
`s g(u) = (E(u) g(u/|u|²))‾`, linearly in `g(u/|u|²)`, on the Taylor series at `u/|u|²`. -/
theorem hasSum_sphericalTransform_cliffordTaylorTerm (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
    (hR : 0 < R) (hB : ball (0 : 𝔼) R ⊆ euclideanSpaceEquiv n ⁻¹' Ω) {u : EuclideanPoint n}
    (hu : u ≠ 0) (huR : R⁻¹ < euclideanNorm u) :
    HasSum (fun k => ((k.factorial : ℝ))⁻¹ •
        cliffordCoordinates (sphericalTransform (cliffordTaylorTerm f 0 k)) u)
      (cliffordCoordinates (sphericalTransform f) u) := by
  set e := euclideanCliffordCoordinateEquiv n
  set x : 𝔼 := (euclideanSpaceEquiv n).symm (inversionMap u)
  have hu0 : 0 < euclideanNorm u := by
    rw [euclideanNorm]
    refine Real.sqrt_pos.2 ?_
    by_contra h
    exact hu (funext fun i => by
      have h0 := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (u j)) |>.1
        (le_antisymm (not_lt.1 h) (Finset.sum_nonneg fun j _ => sq_nonneg (u j))) i
        (Finset.mem_univ i)
      simpa using h0)
  have hx : x ∈ ball (0 : 𝔼) R := by
    rw [mem_ball_zero_iff, ← euclideanNorm_euclideanSpaceEquiv]
    simp only [x, ContinuousLinearEquiv.apply_symm_apply, euclideanNorm_inversionMap]
    rw [inv_lt_comm₀ hu0 hR]
    exact huR
  have h := hasSum_cliffordTaylorTerm_of_ball_subset hn hΩ hf hD hB hx
  rw [sub_zero] at h
  set L : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
    sphericalTransformCoordCLM n u
  have hL := L.hasSum h
  have hLg : ∀ g : EuclideanPoint n → EuclideanCliffordAlgebra n,
      L (cliffordCoordinatesL2 g x) = cliffordCoordinates (sphericalTransform g) u := fun g => by
    simp [L, cliffordCoordinatesL2, cliffordCoordinates_apply, sphericalTransform, smoothConj,
      smoothInversion, x]
  rw [hLg] at hL
  convert hL using 1
  funext k
  rw [map_smul, hLg]

end CliffordAnalysis

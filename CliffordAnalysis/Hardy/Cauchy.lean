/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.Boundary
public import CliffordAnalysis.Spherical.CauchyKernel

/-!
# The Cauchy integral formula for monogenic functions with `L²` boundary values

A monogenic function in the unit ball is the Cauchy transform of its `L²` boundary values: if `g`
is monogenic on a neighbourhood of `B(0, 1)`, `n ≥ 3`, and its traces `ω ↦ g(rω)` converge in
`L²(S^{n−1}; Cl_{0,n})` to `f` as `r → 1⁻`, then for `|x| < 1`

`g(x) = ∫ (1 + x η) f(η) / (σ(S^{n−1}) |x − η|ⁿ) dσ(η)`,

the Cauchy integral formula [DSS92, II.0.2.2, Theorem 1, p. 147] with the boundary values in the
sense of [DSS92, II.1.8.2, Theorem 2, p. 197]. Outside the ball, for `g` monogenic on `|y| > ρ`,
`ρ ≤ 1`, vanishing at infinity, with traces converging to `f` as `r → 1⁺`, `g(x)` is minus the
same integral for `|x| > 1` [DSS92, II.1.8.2, Theorem 3, p. 198]: the terms are the Laurent terms,
`Q(k) f = (x Bₖ)|_S`, and the Cauchy transform outside is `∑ x |x|^{−n−2k} Nₖ(x)` with
`(ω Nₖ)|_S = −Q(k) f` (`exists_hasSum_sphereIntegral_cauchyKernel_mul_outer`).

So for any `f ∈ L²` the Cauchy transform has the inner boundary value `Π₊ f` and the outer boundary
value `−Π₋ f` [DSS92, II.1.8.1, Theorem 1, p. 197]: inside the ball it is the transform of `Π₊ f ∈ M²`,
the monogenic function of `Hardy/Boundary.lean` with boundary value `Π₊ f`, and outside
minus that of the one with boundary value `Π₋ f`.

## The argument

The trace of `g` at radius `r < 1` is the `L²`-limit of the restrictions of the partial sums
`∑_{k<N} (rᵏ/k!) Qₖ` of its Taylor series, `Qₖ ∈ M_k` (`tendsto_sphereRestrictL2_sum_cliffordTaylorTerm`),
so its projection onto `M_k` is `(rᵏ/k!) Qₖ|_S`; letting `r → 1`, `P(k) f = (Qₖ/k!)|_S`. The Cauchy
transform of `f` at `rω` is `∑ M_k(rω)` with `M_k|_S = P(k) f`
(`exists_hasSum_sphereIntegral_cauchyKernel_mul`), so `M_k = Qₖ/k!` on the sphere and hence, both
homogeneous of degree `k`, at `rω`; and `∑ (rᵏ/k!) Qₖ(ω)` is the Taylor series of `g` at `rω`.

## Main results

* `sphericalMonogenicProjection_sphereContinuousL2_trace` — `P(k)` of the trace at radius `r` is
  `(rᵏ/k!) Qₖ|_S`.
* `sphericalMonogenicProjection_eq_of_tendsto` — `P(k) f = (Qₖ/k!)|_S` for the boundary value `f`.
* `cliffordCoordinatesL2_eq_sphereIntegral_cauchyKernel` — **the Cauchy integral formula** for
  monogenic functions in the ball with `L²` boundary values, `n ≥ 3`.
* `sphericalMonogenicPositionProjection_eq_of_tendsto_outer`,
  `cliffordCoordinatesL2_eq_neg_sphereIntegral_cauchyKernel_outer` — outside the ball: `Q(k) f = (x Bₖ)|_S`
  for the Laurent coefficients `Bₖ`, and `g(x) = −∫ (1 + x η) f(η)/(σ |x − η|ⁿ) dσ(η)` for `|x| > 1`,
  `g` vanishing at infinity [DSS92, II.1.6.2, (1.22)–(1.23); II.1.8.2, Theorem 3].
* `sphereIntegral_cauchyKernel_mul_hardyProjection`, `sphereIntegral_cauchyKernel_mul_hardyOuterProjection`,
  `exists_tendsto_cauchyTransform` — **the boundary values of the Cauchy transform**
  [DSS92, II.1.8.1, Theorem 1]: `Π₊ f` from inside, `−Π₋ f` from outside, so `f = Bv⁺ − Bv⁻`.
* `cauchyTransform`, `cauchyTransform_monogenic_ball`, `cauchyTransform_monogenic_outer` — **the Cauchy
  transform `f̂(x) = ∫ (1 + x η) f(η)/(σ |x − η|ⁿ) dσ(η)` is monogenic off the sphere** and vanishes at
  infinity [DSS92, II.1.6.2, (1.19)].
* `exists_tendsto_cauchyTransform_add` — **`H f = −(Bv⁺ f̂ + Bv⁻ f̂)`** [DSS92, II.1.8.3].
* `cliffordPolynomialRealize_eq_pow_smul_sphereIntegral` — **the Taylor terms of a monogenic function
  as kernel integrals** over any sphere inside the ball [DSS92, II.1.6.3, Theorem 1].
* `outerMonogenicTerm_eq_pow_smul_sphereIntegral` — **the Laurent terms outside a ball as kernel
  integrals** over any sphere in the domain [DSS92, II.1.6.4, Theorems 1–2].
* `hasSum_pow_smul_sphereIntegral_sphericalMonogenicKernel`,
  `hasSum_neg_pow_smul_sphereIntegral_sphericalMonogenicKernel` — the Taylor and Laurent expansions
  with these terms [DSS92, II.1.6.3, Theorem 1; II.1.6.4, Theorem 2].
* `cliffordConj_sphericalMonogenicKernel`, `sphereContinuousL2_szegoKernel_mem_hardyL2` —
  `K_k(ω, η)‾ = K_k(η, ω)`, and **the conjugate Cauchy kernel is the Szegő kernel of `M²`**
  [BDS82, 29.6.4].
* `cauchyTransform_eq_zero_of_mem_hardyOuterL2`, `cauchyTransform_eq_zero_of_mem_hardyL2` — the
  Cauchy transform of `f ∈ M_{0,2}` vanishes in the ball, that of `f ∈ M²` outside it [DSS92, II.1.8.2].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- Two polynomials with the same class in `L²(S^{n−1}; Cl_{0,n})` agree on the sphere. -/
theorem sphereRestrict_eq_of_sphereRestrictL2_eq {P Q : CliffordPolynomial n}
    (h : sphereRestrictL2 n P = sphereRestrictL2 n Q) : sphereRestrict n P = sphereRestrict n Q := by
  have h0 : sphereRestrictL2 n (P - Q) = 0 := by rw [map_sub, h, sub_self]
  have h' := inner_sphereRestrictL2 (P - Q) (P - Q)
  rw [h0, inner_zero_left] at h'
  have h1 := (sphereScalarInner_self_eq_zero_iff
    (continuous_sphereCoordinates_sphereRestrict _)).1 h'.symm
  rw [map_sub] at h1
  exact sub_eq_zero.1 h1

/-- **`P(k)` of the trace of a monogenic function** at radius `0 ≤ r < 1` is `(rᵏ/k!) Qₖ|_S`, `Qₖ`
realizing the `k`-th Taylor term at `0`: the partial Taylor sums converge to the trace in `L²`, and
`P(k)` keeps the degree-`k` term. -/
theorem sphericalMonogenicProjection_sphereContinuousL2_trace (hn : 2 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hg : CliffordContDiffOn 2 g Ω) (hD : Set.EqOn (smoothDirac g) 0 Ω)
    (hB : ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' Ω) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (F : C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ ω : unitSphere n, F ω = cliffordCoordinatesL2 g (r • (ω : 𝔼)))
    {Q : ℕ → CliffordPolynomial n} (hQ : ∀ k, Q k ∈ homogeneousMonogenicSubmodule n k)
    (hQT : ∀ k, cliffordPolynomialRealize n (Q k) = cliffordTaylorTerm g 0 k) (k : ℕ) :
    sphericalMonogenicProjection n k (sphereContinuousL2 n F) =
      (((k.factorial : ℝ))⁻¹ * r ^ k) • sphereRestrictL2 n (Q k) := by
  have hlim := ((sphericalMonogenicProjection n k).continuous.tendsto _).comp
    (tendsto_sphereRestrictL2_sum_cliffordTaylorTerm hn hΩ hg hD hB hr0 hr F hF hQ hQT)
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop k] with N hN
  symm
  simp only [Function.comp_apply, map_sum, map_smul]
  rw [Finset.sum_eq_single k]
  · rw [sphericalMonogenicProjection, Submodule.starProjection_eq_self_iff.2
      (show sphereRestrictL2 n (Q k) ∈ sphericalMonogenicL2 n k from Submodule.mem_map_of_mem (hQ k))]
  · intro j _ hjk
    rw [sphericalMonogenicProjection, (Submodule.starProjection_apply_eq_zero_iff _).2
      (Submodule.isOrtho_iff_le.1 (sphericalMonogenicL2_isOrtho hjk)
        (show sphereRestrictL2 n (Q j) ∈ sphericalMonogenicL2 n j from Submodule.mem_map_of_mem (hQ j))),
      smul_zero]
  · intro hk
    exact absurd (Finset.mem_range.2 hN) hk

/-- **The spherical monogenic components of the boundary value** are the Taylor terms:
`P(k) f = (Qₖ/k!)|_S` when the traces of `g` converge to `f` in `L²`. -/
theorem sphericalMonogenicProjection_eq_of_tendsto (hn : 2 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hg : CliffordContDiffOn 2 g Ω) (hD : Set.EqOn (smoothDirac g) 0 Ω)
    (hB : ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    (F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n, F r ω = cliffordCoordinatesL2 g (r • (ω : 𝔼)))
    {f : CliffordSphereL2 n} (hlim : Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[<] 1) (𝓝 f))
    {Q : ℕ → CliffordPolynomial n} (hQ : ∀ k, Q k ∈ homogeneousMonogenicSubmodule n k)
    (hQT : ∀ k, cliffordPolynomialRealize n (Q k) = cliffordTaylorTerm g 0 k) (k : ℕ) :
    sphericalMonogenicProjection n k f = sphereRestrictL2 n (((k.factorial : ℝ))⁻¹ • Q k) := by
  have h1 := ((sphericalMonogenicProjection n k).continuous.tendsto f).comp hlim
  have h2 : Tendsto (fun r : ℝ => (((k.factorial : ℝ))⁻¹ * r ^ k) • sphereRestrictL2 n (Q k))
      (𝓝[<] 1) (𝓝 (sphereRestrictL2 n (((k.factorial : ℝ))⁻¹ • Q k))) := by
    have hc : Continuous fun r : ℝ => (((k.factorial : ℝ))⁻¹ * r ^ k) • sphereRestrictL2 n (Q k) := by
      fun_prop
    have h := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    rwa [one_pow, mul_one, ← map_smul] at h
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  exact (sphericalMonogenicProjection_sphereContinuousL2_trace hn hΩ hg hD hB hr.1.le hr.2 (F r)
    (hF r hr.1 hr.2) hQ hQT k).symm

/-- **The Cauchy integral formula for monogenic functions with `L²` boundary values**
[DSS92, II.0.2.2, Theorem 1, p. 147; II.1.8.2, Theorem 2, p. 197], `n ≥ 3`: if `g` is `C²` and
monogenic on an open `Ω ⊇ B(0, 1)` and its traces `ω ↦ g(rω)` converge in `L²` to `f` as `r → 1⁻`,
then `g(rω) = ∫ (1 + r ω η) f(η) / (σ(S^{n−1}) |rω − η|ⁿ) dσ(η)` for `ω ∈ S^{n−1}` and `|r| < 1`,
in coordinates. -/
theorem cliffordCoordinatesL2_eq_sphereIntegral_cauchyKernel (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hg : CliffordContDiffOn 2 g Ω) (hD : Set.EqOn (smoothDirac g) 0 Ω)
    (hB : ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    (F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n, F r ω = cliffordCoordinatesL2 g (r • (ω : 𝔼)))
    {f : CliffordSphereL2 n} (hlim : Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[<] 1) (𝓝 f))
    (ω : unitSphere n) {r : ℝ} (hr : |r| < 1) :
    cliffordCoordinatesL2 g (r • (ω : 𝔼)) = euclideanCliffordCoordinateEquiv n
      (sphereIntegral fun η : unitSphere n =>
        (((sphereMeasure n).real Set.univ * ‖r • (ω : 𝔼) - η‖ ^ n)⁻¹ •
          (1 + r • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
            CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))) *
          sphereL2Clifford f η) := by
  have hn2 : 2 ≤ n := by omega
  have h0 : euclideanSpaceEquiv n (0 : 𝔼) ∈ Ω := hB (mem_ball_self one_pos)
  choose Q hQ hQT using fun k =>
    exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm hn2 hΩ hg hD h0 k
  have hPf := sphericalMonogenicProjection_eq_of_tendsto hn2 hΩ hg hD hB F hF hlim hQ hQT
  obtain ⟨M, hM, hsum⟩ := exists_hasSum_sphereIntegral_cauchyKernel_mul hn f
  have hTaylor := hasSum_cliffordTaylorTerm_of_ball_subset hn2 hΩ hg hD hB (x := r • (ω : 𝔼))
    (by rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, mem_unitSphere_iff.1 ω.2,
      mul_one]; exact hr)
  refine hTaylor.unique ?_
  convert hsum ω hr using 1
  funext k
  have hMk : sphereRestrict n (M k) = sphereRestrict n (((k.factorial : ℝ))⁻¹ • Q k) :=
    sphereRestrict_eq_of_sphereRestrictL2_eq ((hM k).2.trans (hPf k))
  have hhomM := ((mem_homogeneousMonogenicSubmodule _).1 (hM k).1).1
  have hhomQ := ((mem_homogeneousMonogenicSubmodule _).1 (hQ k)).1
  have hQ' : ((k.factorial : ℝ))⁻¹ • Q k ∈ homogeneousCliffordSubmodule n k :=
    Submodule.smul_of_tower_mem _ _ hhomQ
  have hR : cliffordPolynomialRealize n (M k) (euclideanSpaceEquiv n (r • (ω : 𝔼))) =
      ((k.factorial : ℝ))⁻¹ • cliffordTaylorTerm g 0 k (euclideanSpaceEquiv n (r • (ω : 𝔼))) := by
    rw [map_smul (euclideanSpaceEquiv n), cliffordPolynomialRealize_smul_of_mem_homogeneous hhomM,
      ← sphereRestrict_apply, hMk, sphereRestrict_apply,
      ← cliffordPolynomialRealize_smul_of_mem_homogeneous hQ', map_smul, Pi.smul_apply, hQT k]
  rw [hR, map_smul]
  simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, sub_zero]

/-! ## Outside the ball -/

/-- **`Q(k)` of the trace of a monogenic function outside the ball** at radius `r > ρ` is
`r^{−(n−1+k)} (x Bₖ)|_S`, `Bₖ` the Laurent coefficients. -/
theorem sphericalMonogenicPositionProjection_sphereContinuousL2_outerTrace
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ)
    {B : ℕ → CliffordPolynomial n} (hB : ∀ j, B j ∈ homogeneousMonogenicSubmodule n j)
    (hsum : ∀ y, ρ < euclideanNorm y → HasSum (fun j => euclideanCliffordCoordinateEquiv n
        ((euclideanNorm y ^ (n + 2 * j))⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm n) y *
          cliffordPolynomialRealize n (B j) y))) (cliffordCoordinates g y))
    (hbd : ∀ ρ', ρ < ρ' → ∃ C : ℕ → ℝ, Summable C ∧ ∀ j (y : EuclideanPoint n),
      ρ' ≤ euclideanNorm y → ‖euclideanCliffordCoordinateEquiv n ((euclideanNorm y ^ (n + 2 * j))⁻¹ •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) y * cliffordPolynomialRealize n (B j) y))‖ ≤ C j)
    (hn : 1 ≤ n) {r : ℝ} (hr : ρ < r) (F : C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ ω : unitSphere n, F ω = cliffordCoordinatesL2 g (r • (ω : 𝔼))) (k : ℕ) :
    sphericalMonogenicPositionProjection n k (sphereContinuousL2 n F) =
      (r ^ (n - 1 + k))⁻¹ • sphereRestrictL2 n (polynomialPosition (B k)) := by
  have hmem : ∀ j, sphereRestrictL2 n (polynomialPosition (B j)) ∈
      sphericalMonogenicPositionL2 n j := fun j =>
    ⟨polynomialPosition (B j), ⟨B j, hB j, rfl⟩, rfl⟩
  have hlim := ((sphericalMonogenicPositionProjection n k).continuous.tendsto _).comp
    (tendsto_sphereRestrictL2_sum_outerMonogenic hρ hB hsum hbd hn hr F hF)
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop k] with N hN
  symm
  simp only [Function.comp_apply, map_sum, map_smul]
  rw [Finset.sum_eq_single k]
  · rw [sphericalMonogenicPositionProjection, Submodule.starProjection_eq_self_iff.2 (hmem k)]
  · intro j _ hjk
    rw [sphericalMonogenicPositionProjection, (Submodule.starProjection_apply_eq_zero_iff _).2
      (Submodule.isOrtho_iff_le.1 (sphericalMonogenicPositionL2_isOrtho hjk) (hmem j)), smul_zero]
  · intro hk
    exact absurd (Finset.mem_range.2 hN) hk

/-- **The outer spherical monogenic components of the boundary value** are the Laurent terms:
`Q(k) f = (x Bₖ)|_S` when the traces of `g` outside the ball converge to `f` in `L²` as `r → 1⁺`. -/
theorem sphericalMonogenicPositionProjection_eq_of_tendsto_outer
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {B : ℕ → CliffordPolynomial n} (hB : ∀ j, B j ∈ homogeneousMonogenicSubmodule n j)
    (hsum : ∀ y, ρ < euclideanNorm y → HasSum (fun j => euclideanCliffordCoordinateEquiv n
        ((euclideanNorm y ^ (n + 2 * j))⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm n) y *
          cliffordPolynomialRealize n (B j) y))) (cliffordCoordinates g y))
    (hbd : ∀ ρ', ρ < ρ' → ∃ C : ℕ → ℝ, Summable C ∧ ∀ j (y : EuclideanPoint n),
      ρ' ≤ euclideanNorm y → ‖euclideanCliffordCoordinateEquiv n ((euclideanNorm y ^ (n + 2 * j))⁻¹ •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) y * cliffordPolynomialRealize n (B j) y))‖ ≤ C j)
    (hn : 1 ≤ n) (F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ r, 1 < r → ∀ ω : unitSphere n, F r ω = cliffordCoordinatesL2 g (r • (ω : 𝔼)))
    {f : CliffordSphereL2 n} (hlim : Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[>] 1) (𝓝 f))
    (k : ℕ) :
    sphericalMonogenicPositionProjection n k f = sphereRestrictL2 n (polynomialPosition (B k)) := by
  have h1 := ((sphericalMonogenicPositionProjection n k).continuous.tendsto f).comp hlim
  have h2 : Tendsto (fun r : ℝ => (r ^ (n - 1 + k))⁻¹ • sphereRestrictL2 n (polynomialPosition (B k)))
      (𝓝[>] 1) (𝓝 (sphereRestrictL2 n (polynomialPosition (B k)))) := by
    have hc : ContinuousAt (fun r : ℝ => (r ^ (n - 1 + k))⁻¹ •
        sphereRestrictL2 n (polynomialPosition (B k))) 1 :=
      ((continuousAt_id.pow _).inv₀ (by simp)).smul continuousAt_const
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    rwa [one_pow, inv_one, one_smul] at h
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (sphericalMonogenicPositionProjection_sphereContinuousL2_outerTrace hρ hB hsum hbd hn
    (hρ1.trans_lt hr) (F r) (hF r hr) k).symm

/-- **The Cauchy integral formula outside the ball for `L²` boundary values**
[DSS92, II.1.6.2, (1.22)–(1.23), p. 186; II.1.8.2, Theorem 3, p. 198], `n ≥ 3`: if `g` is `C²` and
monogenic on `|y| > ρ`, `ρ ≤ 1`, vanishes at infinity, and its traces `ω ↦ g(rω)` converge in `L²`
to `f` as `r → 1⁺`, then at `x = ω/s`, `0 < s < 1`,
`g(x) = −∫ (1 + x η) f(η) / (σ(S^{n−1}) |x − η|ⁿ) dσ(η)`, in coordinates — the sign of the inward
normal of the exterior domain. -/
theorem cliffordCoordinatesL2_eq_neg_sphereIntegral_cauchyKernel_outer (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hD : Set.EqOn (smoothDirac g) 0 {y | ρ < euclideanNorm y})
    (hlimg : Tendsto (cliffordCoordinates g) (Filter.cocompact _) (𝓝 0))
    (F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ r, 1 < r → ∀ ω : unitSphere n, F r ω = cliffordCoordinatesL2 g (r • (ω : 𝔼)))
    {f : CliffordSphereL2 n} (hlim : Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[>] 1) (𝓝 f))
    (ω : unitSphere n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    cliffordCoordinatesL2 g (s⁻¹ • (ω : 𝔼)) = -euclideanCliffordCoordinateEquiv n
      (sphereIntegral fun η : unitSphere n =>
        (((sphereMeasure n).real Set.univ * ‖s⁻¹ • (ω : 𝔼) - η‖ ^ n)⁻¹ •
          (1 + s⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
            CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))) *
          sphereL2Clifford f η) := by
  obtain ⟨B, hB, hsum, hbd⟩ := exists_hasSum_outerMonogenic hn hρ hg hD hlimg
  have hQf := sphericalMonogenicPositionProjection_eq_of_tendsto_outer hρ hρ1 hB hsum hbd
    (by omega) F hF hlim
  obtain ⟨N, hN, hsumN⟩ := exists_hasSum_sphereIntegral_cauchyKernel_mul_outer hn f
  have hNB : ∀ k, CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
      sphereRestrict n (N k) ω = -(CliffordAlgebra.ι (euclideanQuadraticForm n)
        (euclideanSpaceEquiv n ω) * cliffordPolynomialRealize n (B k) (euclideanSpaceEquiv n ω)) :=
    fun k => by
      have h := congrFun (sphereRestrict_eq_of_sphereRestrictL2_eq
        (((hN k).2.trans (congrArg Neg.neg (hQf k))).trans (map_neg _ _).symm)) ω
      rw [map_neg, Pi.neg_apply, sphereRestrict_polynomialPosition,
        sphereRestrict_polynomialPosition] at h
      exact h
  have hy : ρ < euclideanNorm (euclideanSpaceEquiv n (s⁻¹ • (ω : 𝔼))) := by
    rw [euclideanNorm_euclideanSpaceEquiv, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs0.le),
      mem_unitSphere_iff.1 ω.2, mul_one]
    exact hρ1.trans_lt (one_lt_inv₀ hs0 |>.2 hs1)
  have hL := hsum _ hy
  have hω : euclideanNorm (euclideanSpaceEquiv n (ω : 𝔼)) = 1 := by
    rw [euclideanNorm_euclideanSpaceEquiv, mem_unitSphere_iff.1 ω.2]
  have hterm : ∀ j, euclideanCliffordCoordinateEquiv n
      ((euclideanNorm (euclideanSpaceEquiv n (s⁻¹ • (ω : 𝔼))) ^ (n + 2 * j))⁻¹ •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n (s⁻¹ • (ω : 𝔼))) *
          cliffordPolynomialRealize n (B j) (euclideanSpaceEquiv n (s⁻¹ • (ω : 𝔼))))) =
      -euclideanCliffordCoordinateEquiv n (s ^ (n - 1 + j) •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
          sphereRestrict n (N j) ω)) := fun j => by
    rw [map_smul (euclideanSpaceEquiv n), outerMonogenicTerm_smul (by omega)
      ((mem_homogeneousMonogenicSubmodule _).1 (hB j)).1 (inv_pos.2 hs0), hω, one_pow, inv_one,
      one_smul, hNB, smul_neg, map_neg, neg_neg, inv_pow, inv_inv]
  simp_rw [hterm] at hL
  exact hL.unique (hsumN ω hs0 hs1).neg

/-! ## The boundary values of the Cauchy transform -/

/-- Homogeneous polynomials of the same degree that agree on the sphere agree at every `rω`. -/
theorem cliffordPolynomialRealize_smul_eq_of_sphereRestrict_eq {k : ℕ} {M N : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hN : N ∈ homogeneousCliffordSubmodule n k)
    (h : sphereRestrict n M = sphereRestrict n N) (r : ℝ) (ω : unitSphere n) :
    cliffordPolynomialRealize n M (euclideanSpaceEquiv n (r • (ω : 𝔼))) =
      cliffordPolynomialRealize n N (euclideanSpaceEquiv n (r • (ω : 𝔼))) := by
  rw [map_smul, cliffordPolynomialRealize_smul_of_mem_homogeneous hM,
    cliffordPolynomialRealize_smul_of_mem_homogeneous hN, ← sphereRestrict_apply,
    ← sphereRestrict_apply, h]

/-- Inside the ball the Cauchy transform sees only `Π₊ f`: those of `f` and `Π₊ f` agree, `n ≥ 3`,
both being `∑ M_k(rω)` with `M_k|_S = P(k) f = P(k) Π₊ f`. -/
theorem sphereIntegral_cauchyKernel_mul_hardyProjection (hn : 3 ≤ n) (f : CliffordSphereL2 n)
    (ω : unitSphere n) {r : ℝ} (hr : |r| < 1) :
    (sphereIntegral fun η : unitSphere n =>
      (((sphereMeasure n).real Set.univ * ‖r • (ω : 𝔼) - η‖ ^ n)⁻¹ •
        (1 + r • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))) *
        sphereL2Clifford (hardyProjection n f) η) =
    sphereIntegral fun η : unitSphere n =>
      (((sphereMeasure n).real Set.univ * ‖r • (ω : 𝔼) - η‖ ^ n)⁻¹ •
        (1 + r • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))) *
        sphereL2Clifford f η := by
  obtain ⟨M, hM, hs⟩ := exists_hasSum_sphereIntegral_cauchyKernel_mul hn f
  obtain ⟨M', hM', hs'⟩ := exists_hasSum_sphereIntegral_cauchyKernel_mul hn (hardyProjection n f)
  apply (euclideanCliffordCoordinateEquiv n).injective
  refine (hs' ω hr).unique ?_
  convert hs ω hr using 2 with k
  congr 1
  refine cliffordPolynomialRealize_smul_eq_of_sphereRestrict_eq
    ((mem_homogeneousMonogenicSubmodule _).1 (hM' k).1).1
    ((mem_homogeneousMonogenicSubmodule _).1 (hM k).1).1
    (sphereRestrict_eq_of_sphereRestrictL2_eq ?_) r ω
  rw [(hM' k).2, (hM k).2, hardyProjection, sphericalMonogenicProjection,
    ← ContinuousLinearMap.comp_apply,
    Submodule.starProjection_comp_starProjection_of_le (sphericalMonogenicL2_le_hardyL2 k)]

/-- Outside the ball the Cauchy transform sees only `Π₋ f`, `n ≥ 3`. -/
theorem sphereIntegral_cauchyKernel_mul_hardyOuterProjection (hn : 3 ≤ n) (f : CliffordSphereL2 n)
    (ω : unitSphere n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (sphereIntegral fun η : unitSphere n =>
      (((sphereMeasure n).real Set.univ * ‖s⁻¹ • (ω : 𝔼) - η‖ ^ n)⁻¹ •
        (1 + s⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))) *
        sphereL2Clifford (hardyOuterProjection n f) η) =
    sphereIntegral fun η : unitSphere n =>
      (((sphereMeasure n).real Set.univ * ‖s⁻¹ • (ω : 𝔼) - η‖ ^ n)⁻¹ •
        (1 + s⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))) *
        sphereL2Clifford f η := by
  obtain ⟨N, hN, hs⟩ := exists_hasSum_sphereIntegral_cauchyKernel_mul_outer hn f
  obtain ⟨N', hN', hs'⟩ := exists_hasSum_sphereIntegral_cauchyKernel_mul_outer hn
    (hardyOuterProjection n f)
  apply (euclideanCliffordCoordinateEquiv n).injective
  refine (hs' ω hs0 hs1).unique ?_
  convert hs ω hs0 hs1 using 4 with k
  have hle : sphericalMonogenicPositionL2 n k ≤ (hardyL2 n)ᗮ := by
    rw [orthogonal_hardyL2]
    exact sphericalMonogenicPositionL2_le_hardyOuterL2 k
  have h := congrFun (sphereRestrict_eq_of_sphereRestrictL2_eq (P := polynomialPosition (N' k))
    (Q := polynomialPosition (N k)) (by
      rw [(hN' k).2, (hN k).2, hardyOuterProjection, sphericalMonogenicPositionProjection,
        ← ContinuousLinearMap.comp_apply, Submodule.starProjection_comp_starProjection_of_le hle]))
    ω
  rwa [sphereRestrict_polynomialPosition, sphereRestrict_polynomialPosition] at h

/-- **The boundary values of the Cauchy transform** [DSS92, II.1.8.1, Theorem 1, p. 197], `n ≥ 3`:
for `f ∈ L²(S^{n−1}; Cl_{0,n})` the Cauchy transform `f̂(x) = ∫ (1 + x η) f(η)/(σ |x − η|ⁿ) dσ(η)`
has, in `L²`, the inner boundary value `lim_{r→1⁻} f̂(r·) = Π₊ f = ∑ P(k) f` and the outer boundary
value `lim_{r→1⁺} f̂(r·) = −Π₋ f = −∑ Q(k) f`; so `f = Bv⁺ f̂ − Bv⁻ f̂`. The traces are those of the
monogenic functions of `Hardy/Boundary.lean` with boundary values `Π₊ f` and `Π₋ f`, which
are the Cauchy transforms of these (`cliffordCoordinatesL2_eq_sphereIntegral_cauchyKernel`,
`cliffordCoordinatesL2_eq_neg_sphereIntegral_cauchyKernel_outer`). -/
theorem exists_tendsto_cauchyTransform (hn : 3 ≤ n) (f : CliffordSphereL2 n) :
    (∃ F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n),
      (∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n, F r ω = euclideanCliffordCoordinateEquiv n
        (sphereIntegral fun η : unitSphere n =>
          (((sphereMeasure n).real Set.univ * ‖r • (ω : 𝔼) - η‖ ^ n)⁻¹ •
            (1 + r • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
              CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))) *
            sphereL2Clifford f η)) ∧
      Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[<] 1) (𝓝 (hardyProjection n f))) ∧
    (∃ F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n),
      (∀ r, 1 < r → ∀ ω : unitSphere n, F r ω = euclideanCliffordCoordinateEquiv n
        (sphereIntegral fun η : unitSphere n =>
          (((sphereMeasure n).real Set.univ * ‖r • (ω : 𝔼) - η‖ ^ n)⁻¹ •
            (1 + r • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
              CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))) *
            sphereL2Clifford f η)) ∧
      Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[>] 1) (𝓝 (-hardyOuterProjection n f))) ∧
    hardyProjection n f - -hardyOuterProjection n f = f := by
  refine ⟨?_, ?_, by rw [sub_neg_eq_add, hardyProjection_add_hardyOuterProjection]⟩
  · obtain ⟨g, hg, hD, F, hF, hlim⟩ := exists_monogenic_tendsto_of_mem_hardyL2 (by omega)
      (show hardyProjection n f ∈ hardyL2 n from (hardyL2 n).starProjection_apply_mem f)
    have hΩ : IsOpen {y : EuclideanPoint n | euclideanNorm y < 1} :=
      isOpen_lt continuous_euclideanNorm continuous_const
    have hB : Metric.ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' {y | euclideanNorm y < 1} :=
      fun x hx => by
        simpa [euclideanNorm_euclideanSpaceEquiv, mem_ball_zero_iff] using hx
    refine ⟨F, fun r hr0 hr1 ω => ?_, hlim⟩
    have hr : |r| < 1 := by rw [abs_of_pos hr0]; exact hr1
    rw [hF r hr0 hr1, cliffordCoordinatesL2_eq_sphereIntegral_cauchyKernel hn hΩ hg hD hB F hF
      hlim ω hr, sphereIntegral_cauchyKernel_mul_hardyProjection hn f ω hr]
  · obtain ⟨g, hg, hD, hg0, F, hF, hlim⟩ := exists_monogenic_tendsto_of_mem_hardyOuterL2 hn
      (show hardyOuterProjection n f ∈ hardyOuterL2 n by
        rw [← orthogonal_hardyL2]
        exact (hardyL2 n)ᗮ.starProjection_apply_mem f)
    refine ⟨fun r => -F r, fun r hr ω => ?_, ?_⟩
    · have hs0 : 0 < r⁻¹ := inv_pos.2 (zero_lt_one.trans hr)
      have hs1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
      have h := cliffordCoordinatesL2_eq_neg_sphereIntegral_cauchyKernel_outer hn one_pos le_rfl hg
        hD hg0 F hF hlim ω hs0 hs1
      rw [inv_inv] at h
      rw [ContinuousMap.neg_apply, hF r hr ω, h, neg_neg]
      have h' := sphereIntegral_cauchyKernel_mul_hardyOuterProjection hn f ω hs0 hs1
      rw [inv_inv] at h'
      rw [h']
    · simp only [map_neg]
      exact hlim.neg

/-! ## The Cauchy transform as a function of `x` -/

/-- **The Cauchy transform** of `f ∈ L²(S^{n−1}; Cl_{0,n})`:
`f̂(x) = ∫ (1 + x η) f(η) / (σ(S^{n−1}) |x − η|ⁿ) dσ(η)`, the vectors multiplied in `Cl_{0,n}`
[DSS92, II.1.6.2, (1.19), p. 185]. -/
def cauchyTransform (n : ℕ) (f : CliffordSphereL2 n) (x : EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  sphereIntegral fun η : unitSphere n =>
    (((sphereMeasure n).real Set.univ * ‖(euclideanSpaceEquiv n).symm x - η‖ ^ n)⁻¹ •
      (1 + CliffordAlgebra.ι (euclideanQuadraticForm n) x *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η))) *
      sphereL2Clifford f η

/-- The Cauchy transform at `rω`. -/
theorem cauchyTransform_smul (f : CliffordSphereL2 n) (ω : unitSphere n) (r : ℝ) :
    cauchyTransform n f (euclideanSpaceEquiv n (r • (ω : 𝔼))) =
      sphereIntegral fun η : unitSphere n =>
        (((sphereMeasure n).real Set.univ * ‖r • (ω : 𝔼) - η‖ ^ n)⁻¹ •
          (1 + r • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
            CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))) *
          sphereL2Clifford f η := by
  simp only [cauchyTransform, ContinuousLinearEquiv.symm_apply_apply, map_smul, smul_mul_assoc]

/-- Every point is `rω` with `ω` on the sphere and `r = |x|`, `n ≥ 1`. -/
theorem exists_eq_euclideanSpaceEquiv_smul (hn : 1 ≤ n) (x : EuclideanPoint n) :
    ∃ (ω : unitSphere n) (r : ℝ), 0 ≤ r ∧ r = euclideanNorm x ∧
      x = euclideanSpaceEquiv n (r • (ω : 𝔼)) := by
  set y := (euclideanSpaceEquiv n).symm x
  have hy : euclideanNorm x = ‖y‖ := by
    rw [← euclideanNorm_euclideanSpaceEquiv, ContinuousLinearEquiv.apply_symm_apply]
  by_cases h0 : y = 0
  · refine ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp [unitSphere]⟩, 0, le_rfl, ?_, ?_⟩
    · rw [hy, h0, norm_zero]
    · rw [zero_smul, map_zero, ← ContinuousLinearEquiv.apply_symm_apply (euclideanSpaceEquiv n) x]
      change euclideanSpaceEquiv n y = 0
      rw [h0, map_zero]
  · refine ⟨⟨‖y‖⁻¹ • y, ?_⟩, ‖y‖, norm_nonneg _, hy.symm, ?_⟩
    · simp [unitSphere, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
    · simp only
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul,
        ContinuousLinearEquiv.apply_symm_apply]

/-- **The Cauchy transform is monogenic in the ball** [DSS92, II.1.6.2, (1.19), p. 185], `n ≥ 3`:
for `f ∈ L²` it is `C²` with `D f̂ = 0` on `|x| < 1`; there it is the monogenic function with
boundary value `Π₊ f` (`exists_monogenic_tendsto_of_mem_hardyL2`,
`cliffordCoordinatesL2_eq_sphereIntegral_cauchyKernel`). -/
theorem cauchyTransform_monogenic_ball (hn : 3 ≤ n) (f : CliffordSphereL2 n) :
    CliffordContDiffOn 2 (cauchyTransform n f) {y | euclideanNorm y < 1} ∧
      Set.EqOn (smoothDirac (cauchyTransform n f)) 0 {y | euclideanNorm y < 1} := by
  obtain ⟨g, hg, hD, F, hF, hlim⟩ := exists_monogenic_tendsto_of_mem_hardyL2 (by omega)
    (show hardyProjection n f ∈ hardyL2 n from (hardyL2 n).starProjection_apply_mem f)
  have hΩ : IsOpen {y : EuclideanPoint n | euclideanNorm y < 1} :=
    isOpen_lt continuous_euclideanNorm continuous_const
  have hB : Metric.ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' {y | euclideanNorm y < 1} :=
    fun x hx => by
      simpa [euclideanNorm_euclideanSpaceEquiv, mem_ball_zero_iff] using hx
  have hEq : Set.EqOn g (cauchyTransform n f) {y | euclideanNorm y < 1} := fun x hx => by
    obtain ⟨ω, r, hr0, hrx, rfl⟩ := exists_eq_euclideanSpaceEquiv_smul (by omega) x
    have hr : |r| < 1 := by rw [abs_of_nonneg hr0, hrx]; exact hx
    apply (euclideanCliffordCoordinateEquiv n).injective
    have h := cliffordCoordinatesL2_eq_sphereIntegral_cauchyKernel hn hΩ hg hD hB F hF hlim ω hr
    rw [sphereIntegral_cauchyKernel_mul_hardyProjection hn f ω hr] at h
    rw [cauchyTransform_smul, ← h]
    rfl
  refine ⟨hg.congr fun x hx => congrArg (euclideanCliffordCoordinateEquiv n) (hEq hx).symm,
    fun x hx => ?_⟩
  rw [← smoothDirac_eqOn_of_eqOn hΩ hEq hx]
  exact hD hx

/-- **The Cauchy transform is monogenic outside the ball and vanishes at infinity**
[DSS92, II.1.6.2, (1.19), p. 185], `n ≥ 3`: for `f ∈ L²` it is `C²` with `D f̂ = 0` on `|x| > 1` and
`f̂(x) → 0` as `x → ∞`; there it is minus the monogenic function with boundary value `Π₋ f`
(`exists_monogenic_tendsto_of_mem_hardyOuterL2`,
`cliffordCoordinatesL2_eq_neg_sphereIntegral_cauchyKernel_outer`). -/
theorem cauchyTransform_monogenic_outer (hn : 3 ≤ n) (f : CliffordSphereL2 n) :
    CliffordContDiffOn 2 (cauchyTransform n f) {y | 1 < euclideanNorm y} ∧
      Set.EqOn (smoothDirac (cauchyTransform n f)) 0 {y | 1 < euclideanNorm y} ∧
      Tendsto (cliffordCoordinates (cauchyTransform n f)) (Filter.cocompact _) (𝓝 0) := by
  obtain ⟨g, hg, hD, hg0, F, hF, hlim⟩ := exists_monogenic_tendsto_of_mem_hardyOuterL2 hn
    (show hardyOuterProjection n f ∈ hardyOuterL2 n by
      rw [← orthogonal_hardyL2]
      exact (hardyL2 n)ᗮ.starProjection_apply_mem f)
  have hΩ : IsOpen {y : EuclideanPoint n | 1 < euclideanNorm y} :=
    isOpen_lt continuous_const continuous_euclideanNorm
  have hEq : Set.EqOn (fun x => -g x) (cauchyTransform n f) {y | 1 < euclideanNorm y} :=
    fun x hx => by
      obtain ⟨ω, r, hr0, hrx, rfl⟩ := exists_eq_euclideanSpaceEquiv_smul (by omega) x
      have hr1 : 1 < r := by rw [hrx]; exact hx
      have hs0 : 0 < r⁻¹ := inv_pos.2 (zero_lt_one.trans hr1)
      have hs1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
      have h := cliffordCoordinatesL2_eq_neg_sphereIntegral_cauchyKernel_outer hn one_pos le_rfl hg
        hD hg0 F hF hlim ω hs0 hs1
      rw [sphereIntegral_cauchyKernel_mul_hardyOuterProjection hn f ω hs0 hs1, inv_inv] at h
      apply (euclideanCliffordCoordinateEquiv n).injective
      rw [cauchyTransform_smul, map_neg]
      change -cliffordCoordinatesL2 g (r • (ω : 𝔼)) = _
      rw [h, neg_neg]
  have hcoord : Set.EqOn (fun x => -cliffordCoordinates g x) (cliffordCoordinates (cauchyTransform n f))
      {y | 1 < euclideanNorm y} := fun x hx => by
    simp only [cliffordCoordinates_apply, ← hEq hx, map_neg]
  have hneg : CliffordContDiffOn 2 (fun x => -g x) {y | 1 < euclideanNorm y} := by
    have h : cliffordCoordinates (fun x => -g x) = fun x => -cliffordCoordinates g x := by
      funext x
      simp [cliffordCoordinates_apply]
    unfold CliffordContDiffOn
    rw [h]
    exact hg.neg
  refine ⟨hneg.congr fun x hx => congrArg (euclideanCliffordCoordinateEquiv n) (hEq hx).symm,
    fun x hx => ?_, ?_⟩
  · rw [← smoothDirac_eqOn_of_eqOn hΩ hEq hx]
    have hdx : DifferentiableAt ℝ (cliffordCoordinates g) x :=
      (hg.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hx)
    have h := smoothDirac_const_smul_apply hdx (-1)
    simp only [neg_one_smul] at h
    rw [h, hD hx]
    simp
  · have hmem : {y : EuclideanPoint n | 1 < euclideanNorm y} ∈ Filter.cocompact _ := by
      have hcomp : IsCompact ((euclideanSpaceEquiv n) '' Metric.closedBall (0 : 𝔼) 1) :=
        (isCompact_closedBall 0 1).image (euclideanSpaceEquiv n).continuous
      filter_upwards [hcomp.compl_mem_cocompact] with y hy
      by_contra h
      exact hy ⟨(euclideanSpaceEquiv n).symm y, by
        rw [mem_closedBall_zero_iff, ← euclideanNorm_euclideanSpaceEquiv,
          ContinuousLinearEquiv.apply_symm_apply]
        exact not_lt.1 h, by simp⟩
    have h := hg0.neg
    rw [neg_zero] at h
    exact h.congr' (Filter.eventuallyEq_of_mem hmem hcoord)

/-- **The Hilbert–Riesz transform through the Cauchy transform** [DSS92, II.1.8.3, p. 199]:
`Π₊ f = Bv⁺ f̂`, `Π₋ f = −Bv⁻ f̂` and `H = Π₋ − Π₊`, so `H f = −(Bv⁺ f̂ + Bv⁻ f̂)`: the traces of the
Cauchy transform at `r` and `1/r` add up, as `r → 1⁻`, to `−H f` in `L²`, `n ≥ 3`. -/
theorem exists_tendsto_cauchyTransform_add (hn : 3 ≤ n) (f : CliffordSphereL2 n) :
    ∃ F G : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n),
      (∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n,
        F r ω = euclideanCliffordCoordinateEquiv n (cauchyTransform n f
          (euclideanSpaceEquiv n (r • (ω : 𝔼)))) ∧
        G r ω = euclideanCliffordCoordinateEquiv n (cauchyTransform n f
          (euclideanSpaceEquiv n (r⁻¹ • (ω : 𝔼))))) ∧
      Tendsto (fun r => sphereContinuousL2 n (F r) + sphereContinuousL2 n (G r)) (𝓝[<] 1)
        (𝓝 (-hilbertRiesz n f)) := by
  obtain ⟨⟨F, hF, hFlim⟩, ⟨G, hG, hGlim⟩, -⟩ := exists_tendsto_cauchyTransform hn f
  have hinv : Tendsto (fun r : ℝ => r⁻¹) (𝓝[<] 1) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((tendsto_inv₀ one_ne_zero).mono_left nhdsWithin_le_nhds).trans_eq (by rw [inv_one])) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact (one_lt_inv₀ hr.1).2 hr.2
  refine ⟨F, fun r => G r⁻¹, fun r hr0 hr1 ω => ⟨?_, ?_⟩, ?_⟩
  · rw [hF r hr0 hr1 ω, cauchyTransform_smul]
  · rw [hG r⁻¹ ((one_lt_inv₀ hr0).2 hr1) ω, cauchyTransform_smul]
  · convert hFlim.add (hGlim.comp hinv) using 2
    all_goals try rfl
    have hsum := hardyProjection_add_hardyOuterProjection f
    rw [hilbertRiesz_apply]
    linear_combination (norm := module) hsum

/-! ## The Taylor terms as kernel integrals -/

/-- **The Taylor expansion with integral coefficients** [DSS92, II.1.6.3, Theorem 1, p. 187],
`n ≥ 3`: for `g` `C²` and monogenic on an open `Ω ⊇ B(0, 1)`, `0 < r < 1`, `Qₖ ∈ M_k` realizing
the `k`-th Taylor term at `0`, and `F` the trace `ω ↦ g(rω)`, the `k`-th term of the Taylor series at
`tω`, `t ∈ ℝ`, is `(t/r)ᵏ ∫ K_k(ω, η) g(rη) dσ(η)`: `P(k)` of the trace is `(rᵏ/k!) Qₖ|_S`
(`sphericalMonogenicProjection_sphereContinuousL2_trace`) and the kernel integral
(`sphericalMonogenicProjection_sphereContinuousL2`). -/
theorem cliffordPolynomialRealize_eq_pow_smul_sphereIntegral (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hg : CliffordContDiffOn 2 g Ω) (hD : Set.EqOn (smoothDirac g) 0 Ω)
    (hB : Metric.ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    {Q : ℕ → CliffordPolynomial n} (hQ : ∀ k, Q k ∈ homogeneousMonogenicSubmodule n k)
    (hQT : ∀ k, cliffordPolynomialRealize n (Q k) = cliffordTaylorTerm g 0 k)
    {r : ℝ} (hr0 : 0 < r) (hr : r < 1) (F : C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ ω : unitSphere n, F ω = cliffordCoordinatesL2 g (r • (ω : 𝔼)))
    (k : ℕ) (ω : unitSphere n) (t : ℝ) :
    ((k.factorial : ℝ))⁻¹ • cliffordPolynomialRealize n (Q k) (euclideanSpaceEquiv n (t • (ω : 𝔼))) =
      (t / r) ^ k • sphereIntegral fun η =>
        sphericalMonogenicKernel n k ω η * g (euclideanSpaceEquiv n (r • (η : 𝔼))) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (2 * k + n - 2 : ℝ) ≠ 0 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hP := sphericalMonogenicProjection_sphereContinuousL2_trace (by omega) hΩ hg hD hB hr0.le hr
    F hF hQ hQT k
  rw [sphericalMonogenicProjection_sphereContinuousL2 (by omega) hc, ← map_smul] at hP
  have hres := congrFun (sphereRestrict_eq_of_sphereRestrictL2_eq hP) ω
  rw [sphereRestrict_sphericalMonogenicKernelPoly, map_smul, Pi.smul_apply] at hres
  have hgF : ∀ η : unitSphere n, (euclideanCliffordCoordinateEquiv n).symm (F η) =
      g (euclideanSpaceEquiv n (r • (η : 𝔼))) := fun η => by
    rw [hF]
    exact (euclideanCliffordCoordinateEquiv n).symm_apply_apply _
  simp_rw [hgF] at hres
  rw [hres, map_smul (euclideanSpaceEquiv n),
    cliffordPolynomialRealize_smul_of_mem_homogeneous ((mem_homogeneousMonogenicSubmodule _).1
      (hQ k)).1, ← sphereRestrict_apply, smul_smul, smul_smul, div_pow]
  congr 1
  field_simp

/-- **The Laurent terms as kernel integrals** [DSS92, II.1.6.4, Theorems 1–2, pp. 189–190],
`n ≥ 3`: for the Laurent coefficients `Bₖ` of `g` on `|y| > ρ`, `ρ < r` and `F` the trace
`ω ↦ g(rω)`, the `k`-th Laurent term at `tω`, `t > 0`, is
`y |y|^{−n−2k} Bₖ(y) = −(r/t)^{n−1+k} ω ∫ K_k(ω, η) η g(rη) dσ(η)`: `Q(k)` of the trace is
`r^{−(n−1+k)} (x Bₖ)|_S` (`sphericalMonogenicPositionProjection_sphereContinuousL2_outerTrace`) and
the kernel integral for `Q(k)` (`sphericalMonogenicPositionProjection_sphereContinuousL2`). -/
theorem outerMonogenicTerm_eq_pow_smul_sphereIntegral (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ)
    {B : ℕ → CliffordPolynomial n} (hB : ∀ j, B j ∈ homogeneousMonogenicSubmodule n j)
    (hsum : ∀ y, ρ < euclideanNorm y → HasSum (fun j => euclideanCliffordCoordinateEquiv n
        ((euclideanNorm y ^ (n + 2 * j))⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm n) y *
          cliffordPolynomialRealize n (B j) y))) (cliffordCoordinates g y))
    (hbd : ∀ ρ', ρ < ρ' → ∃ C : ℕ → ℝ, Summable C ∧ ∀ j (y : EuclideanPoint n),
      ρ' ≤ euclideanNorm y → ‖euclideanCliffordCoordinateEquiv n ((euclideanNorm y ^ (n + 2 * j))⁻¹ •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) y * cliffordPolynomialRealize n (B j) y))‖ ≤ C j)
    {r : ℝ} (hr : ρ < r) (F : C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ ω : unitSphere n, F ω = cliffordCoordinatesL2 g (r • (ω : 𝔼)))
    (k : ℕ) (ω : unitSphere n) {t : ℝ} (ht : 0 < t) :
    (euclideanNorm (euclideanSpaceEquiv n (t • (ω : 𝔼))) ^ (n + 2 * k))⁻¹ •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n (t • (ω : 𝔼))) *
          cliffordPolynomialRealize n (B k) (euclideanSpaceEquiv n (t • (ω : 𝔼)))) =
      -((r / t) ^ (n - 1 + k) • (CliffordAlgebra.ι (euclideanQuadraticForm n)
        (euclideanSpaceEquiv n (ω : 𝔼)) * sphereIntegral fun η =>
          sphericalMonogenicKernel n k ω η * (CliffordAlgebra.ι (euclideanQuadraticForm n)
            (euclideanSpaceEquiv n (η : 𝔼)) * g (euclideanSpaceEquiv n (r • (η : 𝔼)))))) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (2 * k + n - 2 : ℝ) ≠ 0 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hr0 : 0 < r := hρ.trans hr
  have hQ := sphericalMonogenicPositionProjection_sphereContinuousL2_outerTrace hρ hB hsum hbd
    (by omega) hr F hF k
  rw [sphericalMonogenicPositionProjection_sphereContinuousL2 (by omega) hc, ← map_smul] at hQ
  have hres := congrFun (sphereRestrict_eq_of_sphereRestrictL2_eq hQ) ω
  rw [sphereRestrict_neg_polynomialPosition_sphericalMonogenicKernelPoly, map_smul, Pi.smul_apply,
    sphereRestrict_polynomialPosition] at hres
  have hgF : ∀ η : unitSphere n, (euclideanCliffordCoordinateEquiv n).symm (F η) =
      g (euclideanSpaceEquiv n (r • (η : 𝔼))) := fun η => by
    rw [hF]
    exact (euclideanCliffordCoordinateEquiv n).symm_apply_apply _
  simp_rw [hgF] at hres
  have hω : euclideanNorm (euclideanSpaceEquiv n (ω : 𝔼)) = 1 := by
    rw [euclideanNorm_euclideanSpaceEquiv, mem_unitSphere_iff.1 ω.2]
  rw [map_smul (euclideanSpaceEquiv n), outerMonogenicTerm_smul (by omega)
    ((mem_homogeneousMonogenicSubmodule _).1 (hB k)).1 ht, hω, one_pow, inv_one, one_smul]
  change (t ^ (n - 1 + k))⁻¹ • spherePosition n (sphereRestrict n (B k)) ω = _
  have hsp : spherePosition n (sphereRestrict n (B k)) ω = r ^ (n - 1 + k) •
      -(CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n (ω : 𝔼)) *
        sphereIntegral fun η => sphericalMonogenicKernel n k ω η *
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n (η : 𝔼)) *
            g (euclideanSpaceEquiv n (r • (η : 𝔼))))) := by
    rw [hres, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hr0.ne'), one_smul]
  rw [hsp, smul_smul, smul_neg, div_pow]
  congr 2
  ring

/-! ## Cauchy transforms of Hardy-space functions -/

/-- The Cauchy transform of the zero class vanishes. -/
theorem sphereIntegral_mul_sphereL2Clifford_zero (a : unitSphere n → EuclideanCliffordAlgebra n) :
    (sphereIntegral fun η => a η * sphereL2Clifford (0 : CliffordSphereL2 n) η) = 0 := by
  rw [← sphereIntegral_zero (n := n)]
  refine sphereIntegral_congr_ae ?_
  filter_upwards [MeasureTheory.Lp.coeFn_zero (EuclideanSpace ℝ (Finset (Fin n))) 2
    (sphereMeasure n)] with η hη
  simp only [sphereL2Clifford]
  rw [hη, Pi.zero_apply, map_zero, mul_zero]

/-- **The Cauchy transform of `f ∈ M_{0,2}` vanishes in the ball** [DSS92, II.1.8.2, p. 198],
`n ≥ 3`: inside the ball it only sees `Π₊ f = 0`. -/
theorem cauchyTransform_eq_zero_of_mem_hardyOuterL2 (hn : 3 ≤ n) {f : CliffordSphereL2 n}
    (hf : f ∈ hardyOuterL2 n) {x : EuclideanPoint n} (hx : euclideanNorm x < 1) :
    cauchyTransform n f x = 0 := by
  obtain ⟨ω, r, hr0, hrx, rfl⟩ := exists_eq_euclideanSpaceEquiv_smul (by omega) x
  have hr : |r| < 1 := by rw [abs_of_nonneg hr0, hrx]; exact hx
  have h0 : hardyProjection n f = 0 := by
    rw [← orthogonal_hardyL2] at hf
    exact (Submodule.starProjection_apply_eq_zero_iff _).2 hf
  rw [cauchyTransform_smul, ← sphereIntegral_cauchyKernel_mul_hardyProjection hn f ω hr, h0,
    sphereIntegral_mul_sphereL2Clifford_zero]

/-- **The Cauchy transform of `f ∈ M²` vanishes outside the ball** [DSS92, II.1.8.2, p. 198],
`n ≥ 3`: outside the ball it only sees `Π₋ f = 0`. -/
theorem cauchyTransform_eq_zero_of_mem_hardyL2 (hn : 3 ≤ n) {f : CliffordSphereL2 n}
    (hf : f ∈ hardyL2 n) {x : EuclideanPoint n} (hx : 1 < euclideanNorm x) :
    cauchyTransform n f x = 0 := by
  obtain ⟨ω, r, hr0, hrx, rfl⟩ := exists_eq_euclideanSpaceEquiv_smul (by omega) x
  have hr1 : 1 < r := by rw [hrx]; exact hx
  have hs0 : 0 < r⁻¹ := inv_pos.2 (zero_lt_one.trans hr1)
  have hs1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
  have h0 : hardyOuterProjection n f = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).2 (Submodule.le_orthogonal_orthogonal _ hf)
  have h := sphereIntegral_cauchyKernel_mul_hardyOuterProjection hn f ω hs0 hs1
  rw [inv_inv, h0, sphereIntegral_mul_sphereL2Clifford_zero] at h
  rw [cauchyTransform_smul, ← h]

/-- **The Taylor expansion with integral terms** [DSS92, II.1.6.3, Theorem 1, (1.25), pp. 186–187],
`n ≥ 3`: for `g` `C²` and monogenic on an open `Ω ⊇ B(0, 1)`, `0 < r < 1`, `F` the trace
`ω ↦ g(rω)` and `|t| < 1`, `g(tω) = ∑ₖ (t/r)ᵏ ∫ K_k(ω, η) g(rη) dσ(η)`, in coordinates. -/
theorem hasSum_pow_smul_sphereIntegral_sphericalMonogenicKernel (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hg : CliffordContDiffOn 2 g Ω) (hD : Set.EqOn (smoothDirac g) 0 Ω)
    (hB : Metric.ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    {r : ℝ} (hr0 : 0 < r) (hr : r < 1) (F : C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ ω : unitSphere n, F ω = cliffordCoordinatesL2 g (r • (ω : 𝔼)))
    (ω : unitSphere n) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv n ((t / r) ^ k • sphereIntegral fun η =>
        sphericalMonogenicKernel n k ω η * g (euclideanSpaceEquiv n (r • (η : 𝔼)))))
      (cliffordCoordinatesL2 g (t • (ω : 𝔼))) := by
  have h0 : euclideanSpaceEquiv n (0 : 𝔼) ∈ Ω := hB (Metric.mem_ball_self one_pos)
  choose Q hQ hQT using fun k =>
    exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm (by omega) hΩ hg hD h0 k
  have hT := hasSum_cliffordTaylorTerm_of_ball_subset (by omega) hΩ hg hD hB (x := t • (ω : 𝔼))
    (by rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, mem_unitSphere_iff.1 ω.2,
      mul_one]; exact ht)
  convert hT using 1
  funext k
  rw [← cliffordPolynomialRealize_eq_pow_smul_sphereIntegral hn hΩ hg hD hB hQ hQT hr0 hr F hF k ω t,
    map_smul]
  simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, sub_zero, hQT k]

/-- **The Laurent expansion with integral terms** [DSS92, II.1.6.4, Theorem 2, pp. 189–190], `n ≥ 3`:
for `g` `C²` and monogenic on `|y| > ρ` with `g → 0` at infinity, `ρ < r < t`, and `F` the trace
`ω ↦ g(rω)`, `g(tω) = −∑ₖ (r/t)^{n−1+k} ω ∫ K_k(ω, η) η g(rη) dσ(η)`, in coordinates. -/
theorem hasSum_neg_pow_smul_sphereIntegral_sphericalMonogenicKernel (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hD : Set.EqOn (smoothDirac g) 0 {y | ρ < euclideanNorm y})
    (hlim : Tendsto (cliffordCoordinates g) (Filter.cocompact _) (𝓝 0))
    {r : ℝ} (hr : ρ < r) (F : C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ ω : unitSphere n, F ω = cliffordCoordinatesL2 g (r • (ω : 𝔼)))
    (ω : unitSphere n) {t : ℝ} (ht : ρ < t) :
    HasSum (fun k => -euclideanCliffordCoordinateEquiv n ((r / t) ^ (n - 1 + k) •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n (ω : 𝔼)) *
          sphereIntegral fun η => sphericalMonogenicKernel n k ω η *
            (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n (η : 𝔼)) *
              g (euclideanSpaceEquiv n (r • (η : 𝔼)))))))
      (cliffordCoordinatesL2 g (t • (ω : 𝔼))) := by
  obtain ⟨B, hB, hsum, hbd⟩ := exists_hasSum_outerMonogenic hn hρ hg hD hlim
  have ht0 : 0 < t := hρ.trans ht
  have hy : ρ < euclideanNorm (euclideanSpaceEquiv n (t • (ω : 𝔼))) := by
    rw [euclideanNorm_euclideanSpaceEquiv, norm_smul, Real.norm_of_nonneg ht0.le,
      mem_unitSphere_iff.1 ω.2, mul_one]
    exact ht
  convert hsum _ hy using 1
  · funext k
    rw [outerMonogenicTerm_eq_pow_smul_sphereIntegral hn hρ hB hsum hbd hr F hF k ω ht0, map_neg]
  · rfl

/-! ## The Szegő kernel -/

/-- **The monogenic kernel is Hermitian**: `K_k(ω, η)‾ = K_k(η, ω)`, `n ≥ 3`, from the closed form:
conjugation reverses `ω η` and `⟨ω, η⟩` is symmetric. -/
theorem cliffordConj_sphericalMonogenicKernel (hn : 3 ≤ n) (k : ℕ) (ω η : unitSphere n) :
    cliffordConj (sphericalMonogenicKernel n k ω η) = sphericalMonogenicKernel n k η ω := by
  rw [sphericalMonogenicKernel_eq hn, sphericalMonogenicKernel_eq hn, real_inner_comm]
  simp only [map_smul, map_add, cliffordConj_one, cliffordConj_mul, cliffordConj_ι, neg_mul_neg,
    Algebra.algebraMap_eq_smul_one]

/-- Clifford conjugation in coordinates, a continuous linear map. -/
def cliffordConjCoord (n : ℕ) : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap ((euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ
    cliffordConj ∘ₗ (euclideanCliffordCoordinateEquiv n).symm.toLinearMap)

theorem cliffordConjCoord_apply (a : EuclideanCliffordAlgebra n) :
    cliffordConjCoord n (euclideanCliffordCoordinateEquiv n a) =
      euclideanCliffordCoordinateEquiv n (cliffordConj a) := by
  simp [cliffordConjCoord]

/-- **The Szegő kernel of the ball** [BDS82, 29.6.4, p. 230], `n ≥ 3`: for `|r| < 1` and `ω` on the
sphere, the conjugate Cauchy kernel `S_{rω}(η) = ((1 + r ω η)/(σ |rω − η|ⁿ))‾` lies in the Hardy space
`M²`, as the uniform limit of the restricted inner spherical monogenics `∑_{k<N} rᵏ K_k(·, ω)`;
since its conjugate is the Cauchy kernel, `∫ S_{rω}(η)‾ f(η) dσ(η)` is the value at `rω` of the
monogenic function with boundary value `f ∈ M²` (`cliffordCoordinatesL2_eq_sphereIntegral_cauchyKernel`):
the reproducing kernel of `M²`. -/
theorem sphereContinuousL2_szegoKernel_mem_hardyL2 (hn : 3 ≤ n) (ω : unitSphere n) {r : ℝ}
    (hr : |r| < 1) (S : C(unitSphere n, EuclideanCliffordCoordinates n))
    (hS : ∀ η, S η = euclideanCliffordCoordinateEquiv n (cliffordConj
      ((((sphereMeasure n).real Set.univ * ‖r • (ω : 𝔼) - η‖ ^ n)⁻¹ •
        (1 + r • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η))))))) :
    sphereContinuousL2 n S ∈ hardyL2 n := by
  choose M hM hMK using fun k => exists_sphericalMonogenicKernel_eq (by omega) k ω
  obtain ⟨B, hBs, hB⟩ := exists_norm_sphericalMonogenicKernel_le hn ω hr
  set t : ℕ → unitSphere n → EuclideanCliffordCoordinates n := fun k η =>
    cliffordConjCoord n (euclideanCliffordCoordinateEquiv n (r ^ k • sphericalMonogenicKernel n k ω η))
  have hC : Summable fun k => ‖cliffordConjCoord n‖ * (|r| ^ k * B k) := hBs.mul_left _
  have hbd : ∀ k η, ‖t k η‖ ≤ ‖cliffordConjCoord n‖ * (|r| ^ k * B k) := fun k η => by
    refine ((cliffordConjCoord n).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_pow]
    exact mul_le_mul_of_nonneg_left (hB k η) (by positivity)
  have hunif : TendstoUniformly (fun N η => ∑ k ∈ Finset.range N, t k η) (fun η => ∑' k, t k η)
      atTop :=
    tendstoUniformly_tsum_nat hC fun k η => hbd k η
  have htsum : (fun η => ∑' k, t k η) = S := by
    funext η
    have h := (hasSum_pow_smul_sphericalMonogenicKernel hn ω η hr).mapL (cliffordConjCoord n)
    rw [hS η, h.tsum_eq, cliffordConjCoord_apply]
  set P : ℕ → CliffordPolynomial n := fun N => ∑ k ∈ Finset.range N, (r ^ k) • M k
  have hP : ∀ N, sphereRestrictCoord n (P N) = fun η => ∑ k ∈ Finset.range N, t k η := by
    intro N
    funext η
    rw [sphereRestrictCoord_apply, sphereCoordinates_apply]
    simp only [P, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [t, cliffordConjCoord_apply, map_smul, cliffordConj_sphericalMonogenicKernel hn, hMK]
  have hlim : Tendsto (fun N => sphereRestrictCoord n (P N)) atTop (𝓝 S) := by
    rw [ContinuousMap.tendsto_iff_tendstoUniformly, ← htsum]
    simpa only [hP] using hunif
  refine isClosed_hardyL2.mem_of_tendsto (((sphereContinuousL2 n).continuous.tendsto S).comp hlim)
    (Filter.Eventually.of_forall fun N => ?_)
  change sphereRestrictL2 n (P N) ∈ hardyL2 n
  simp only [P, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (sphericalMonogenicL2_le_hardyL2 k ⟨M k, hM k, rfl⟩)

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.OuterExpansion
public import CliffordAnalysis.Spherical.HilbertRiesz
public import CliffordAnalysis.Spherical.SupBound
public import ClassicalAnalysis.SphericalHarmonics.PlaneWaveIntegral
public import Mathlib.Analysis.Normed.Group.Tannery
public import CliffordAnalysis.CK.PlaneWave

/-!
# The Hardy spaces of the sphere as boundary values of monogenic functions

[DSS92, II.1.8.2, Theorem 2, p. 197]: a function in `L²(S^{n−1}; Cl_{0,n})` lies in the Hardy space
`M²` if and only if it is the `L²`-limit, as `r → 1⁻`, of `ω ↦ g(rω)` for a monogenic `g` in the
unit ball. Both directions are proved. From `g` to `M²`: for `r < 1` the trace `g(r·)` is the
uniform limit on the sphere of the restrictions of `∑_{k<N} rᵏ Pₖ`, `Pₖ ∈ M_k` the Taylor terms of
`g` at `0` (`Harmonic/SphericalExpansion.lean`), so it lies in the closed span `M²` of the `M_k`,
and so does any `L²`-limit of such traces. From `M²` to `g`: `g = ∑ₖ Qₖ` with `Qₖ|_S = P(k) f`,
whose trace at radius `r` has components `rᵏ P(k) f`. Outside the ball the same holds for `M_{0,2}`
and the functions monogenic on `|y| > 1` vanishing at infinity [DSS92, II.1.8.2, Theorem 3, p. 198],
through the Laurent expansion (`Harmonic/OuterExpansion.lean`) and the outer spherical monogenics
`I* Bₖ`.

## Main results

* `tendsto_sphereRestrictL2_sum_cliffordTaylorTerm` — the partial Taylor sums of `g` at `0` converge in
  `L²` to its trace on a sphere of radius `r < 1`.
* `sphereContinuousL2_mem_hardyL2` — for `g` monogenic on a neighbourhood of `B(0, 1)` and
  `0 ≤ r < 1`, the trace `ω ↦ g(rω)` lies in `M²`, `n ≥ 2`.
* `mem_hardyL2_of_tendsto` — **boundary values in `L²` of monogenic functions in the ball lie in
  `M²`** [DSS92, II.1.8.2, Theorem 2, p. 197, the "if" direction].
* `exists_monogenic_tendsto_of_mem_hardyL2`, `mem_hardyL2_iff` — **every element of `M²` is such
  a boundary value**, so `M²` is exactly the space of `L²` boundary values of monogenic functions in
  the ball [DSS92, II.1.8.2, Theorem 2]: `g = ∑ₖ Qₖ` with `Qₖ|_S = P(k) f`, locally uniformly
  convergent by the pointwise bound of `Spherical/SupBound.lean` and `dim H_k ≤ (k + 1)ⁿ`
  (`finrank_sphericalHarmonicLp_le`).
* `tendsto_sphereRestrictL2_sum_outerMonogenic` — the Laurent series converges in `L²` to the trace
  on a sphere outside the ball.
* `sphereContinuousL2_mem_hardyOuterL2`, `mem_hardyOuterL2_of_tendsto` — **boundary values of
  monogenic functions outside the ball, vanishing at infinity, lie in `M_{0,2}`**, `n ≥ 3`
  [DSS92, II.1.8.2, Theorem 3, p. 198, the "if" direction].
* `smoothInversion_realize_eq`, `exists_monogenic_tendsto_of_mem_hardyOuterL2`,
  `mem_hardyOuterL2_iff` — **and conversely**: `g = ∑ₖ I* Bₖ` with `Q(k) f = (ω Bₖ)|_S`, so
  `M_{0,2}` is exactly that space of boundary values [DSS92, II.1.8.2, Theorem 3].

## What is not here

The plane `n = 2` outside the ball. The source obtains `g` through the Cauchy transform, which is
in `Spherical/CauchyKernel.lean`; that `g` is the Cauchy transform of its boundary value, and the
Szegő kernel, are in `Hardy/Cauchy.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **The Taylor series of a monogenic function converges in `L²` to its trace on a smaller
sphere**, `n ≥ 2`: for `g` `C²` and monogenic on an open `Ω ⊇ B(0, R)`, `0 ≤ r < R`, and `Qₖ ∈ M_k`
realizing its Taylor terms at `0`, the restrictions of `∑_{k<N} (rᵏ/k!) Qₖ` converge to the class
of `ω ↦ g(rω)`; uniformly on the sphere (`exists_summable_norm_cliffordTaylorTerm_le`). -/
theorem tendsto_sphereRestrictL2_sum_cliffordTaylorTerm (hn : 2 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hg : CliffordContDiffOn 2 g Ω) (hD : Set.EqOn (smoothDirac g) 0 Ω) {R : ℝ}
    (hB : ball (0 : 𝔼) R ⊆ euclideanSpaceEquiv n ⁻¹' Ω) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < R)
    (F : C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ ω : unitSphere n, F ω = cliffordCoordinatesL2 g (r • (ω : 𝔼)))
    {Q : ℕ → CliffordPolynomial n} (hQ : ∀ k, Q k ∈ homogeneousMonogenicSubmodule n k)
    (hQT : ∀ k, cliffordPolynomialRealize n (Q k) = cliffordTaylorTerm g 0 k) :
    Tendsto (fun N => sphereRestrictL2 n
      (∑ k ∈ Finset.range N, (((k.factorial : ℝ))⁻¹ * r ^ k) • Q k)) atTop
      (𝓝 (sphereContinuousL2 n F)) := by
  obtain ⟨C, hC, hCb⟩ := exists_summable_norm_cliffordTaylorTerm_le hn hΩ hg hD hB hr
  have hnorm : ∀ ω : unitSphere n, ‖r • (ω : 𝔼)‖ = r := fun ω => by
    rw [norm_smul, Real.norm_of_nonneg hr0, mem_unitSphere_iff.1 ω.2, mul_one]
  set t : ℕ → unitSphere n → EuclideanCliffordCoordinates n := fun k ω =>
    ((k.factorial : ℝ))⁻¹ • cliffordCoordinatesL2 (cliffordTaylorTerm g 0 k) (r • (ω : 𝔼) - 0)
  have hunif : TendstoUniformly (fun N ω => ∑ k ∈ Finset.range N, t k ω) (fun ω => ∑' k, t k ω)
      atTop :=
    tendstoUniformly_tsum_nat hC fun k ω => hCb k _ (by rw [mem_closedBall, dist_zero_right, hnorm])
  have htsum : (fun ω => ∑' k, t k ω) = F := by
    funext ω
    rw [hF, (hasSum_cliffordTaylorTerm_of_ball_subset hn hΩ hg hD hB
      (x := r • (ω : 𝔼)) (by rw [mem_ball, dist_zero_right, hnorm]; exact hr)).tsum_eq]
  set P : ℕ → CliffordPolynomial n := fun N =>
    ∑ k ∈ Finset.range N, (((k.factorial : ℝ))⁻¹ * r ^ k) • Q k
  have hP : ∀ N, sphereRestrictCoord n (P N) = fun ω => ∑ k ∈ Finset.range N, t k ω := by
    intro N
    funext ω
    have hhom : ∀ k, Q k ∈ homogeneousCliffordSubmodule n k := fun k =>
      ((mem_homogeneousMonogenicSubmodule _).1 (hQ k)).1
    rw [sphereRestrictCoord_apply, sphereCoordinates_apply, sphereRestrict_apply]
    simp only [P, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [t, cliffordCoordinatesL2, cliffordCoordinates_apply, sub_zero, ← hQT k,
      map_smul (euclideanSpaceEquiv n), cliffordPolynomialRealize_smul_of_mem_homogeneous (hhom k)]
    rw [map_smul, smul_smul]
  have hlim : Tendsto (fun N => sphereRestrictCoord n (P N)) atTop (𝓝 F) := by
    rw [ContinuousMap.tendsto_iff_tendstoUniformly, ← htsum]
    simpa only [hP] using hunif
  exact ((sphereContinuousL2 n).continuous.tendsto F).comp hlim

/-- **The trace of a monogenic function on a smaller sphere lies in the Hardy space**, `n ≥ 2`:
for `g` `C²` and monogenic on an open `Ω ⊇ B(0, 1)` and `0 ≤ r < 1`, the class of
`ω ↦ g(rω)` in `L²(S^{n−1}; Cl_{0,n})` lies in `M²`. The partial sums of the Taylor series of `g`
at `0`, restrictions of sums of inner spherical monogenics, converge to it
(`tendsto_sphereRestrictL2_sum_cliffordTaylorTerm`). -/
theorem sphereContinuousL2_mem_hardyL2 (hn : 2 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hg : CliffordContDiffOn 2 g Ω) (hD : Set.EqOn (smoothDirac g) 0 Ω)
    (hB : ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' Ω) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (F : C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ ω : unitSphere n, F ω = cliffordCoordinatesL2 g (r • (ω : 𝔼))) :
    sphereContinuousL2 n F ∈ hardyL2 n := by
  have h0 : euclideanSpaceEquiv n (0 : 𝔼) ∈ Ω := hB (mem_ball_self one_pos)
  choose Q hQ hQT using fun k =>
    exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm hn hΩ hg hD h0 k
  refine isClosed_hardyL2.mem_of_tendsto
    (tendsto_sphereRestrictL2_sum_cliffordTaylorTerm hn hΩ hg hD hB hr0 hr F hF hQ hQT)
    (Eventually.of_forall fun N => ?_)
  simp only [map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (sphericalMonogenicL2_le_hardyL2 k ⟨Q k, hQ k, rfl⟩)

/-- **Boundary values of monogenic functions in the ball lie in the Hardy space**
[DSS92, II.1.8.2, Theorem 2, p. 197, the "if" direction], `n ≥ 2`: if `g` is monogenic on a
neighbourhood of `B(0, 1)` and its traces `ω ↦ g(rω)` converge in `L²(S^{n−1}; Cl_{0,n})` to `f` as
`r → 1⁻`, then `f ∈ M²`; each trace does (`sphereContinuousL2_mem_hardyL2`) and `M²` is closed. -/
theorem mem_hardyL2_of_tendsto (hn : 2 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hg : CliffordContDiffOn 2 g Ω) (hD : Set.EqOn (smoothDirac g) 0 Ω)
    (hB : ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    (F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n, F r ω = cliffordCoordinatesL2 g (r • (ω : 𝔼)))
    {f : CliffordSphereL2 n} (hlim : Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[<] 1) (𝓝 f)) :
    f ∈ hardyL2 n := by
  refine isClosed_hardyL2.mem_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  exact sphereContinuousL2_mem_hardyL2 hn hΩ hg hD hB hr.1.le hr.2 (F r) (hF r hr.1 hr.2)

/-- **The Laurent series converges in `L²` to the trace on a sphere outside the ball**, `n ≥ 3`: for
`Bⱼ ∈ M_j` with `g(y) = ∑ⱼ y |y|^{−n−2j} Bⱼ(y)` on `|y| > ρ`, normally on every `|y| ≥ ρ'`, and
`r > ρ`, the restrictions of `∑_{j<N} r^{−(n−1+j)} x Bⱼ` converge to the class of `ω ↦ g(rω)`;
uniformly on the sphere. -/
theorem tendsto_sphereRestrictL2_sum_outerMonogenic
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ)
    {B : ℕ → CliffordPolynomial n} (hB : ∀ j, B j ∈ homogeneousMonogenicSubmodule n j)
    (hsum : ∀ y, ρ < euclideanNorm y → HasSum (fun j => euclideanCliffordCoordinateEquiv n
        ((euclideanNorm y ^ (n + 2 * j))⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm n) y *
          cliffordPolynomialRealize n (B j) y))) (cliffordCoordinates g y))
    (hbd : ∀ ρ', ρ < ρ' → ∃ C : ℕ → ℝ, Summable C ∧ ∀ j (y : EuclideanPoint n),
      ρ' ≤ euclideanNorm y → ‖euclideanCliffordCoordinateEquiv n ((euclideanNorm y ^ (n + 2 * j))⁻¹ •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) y * cliffordPolynomialRealize n (B j) y))‖ ≤ C j)
    (hn : 1 ≤ n) {r : ℝ} (hr : ρ < r) (F : C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ ω : unitSphere n, F ω = cliffordCoordinatesL2 g (r • (ω : 𝔼))) :
    Tendsto (fun N => sphereRestrictL2 n
      (∑ j ∈ Finset.range N, ((r ^ (n - 1 + j))⁻¹) • polynomialPosition (B j))) atTop
      (𝓝 (sphereContinuousL2 n F)) := by
  obtain ⟨C, hC, hCb⟩ := hbd r hr
  have hr0 : 0 < r := hρ.trans hr
  have hnorm : ∀ ω : unitSphere n, euclideanNorm (euclideanSpaceEquiv n (r • (ω : 𝔼))) = r :=
    fun ω => by
      rw [euclideanNorm_euclideanSpaceEquiv, norm_smul, Real.norm_of_nonneg hr0.le,
        mem_unitSphere_iff.1 ω.2, mul_one]
  set t : ℕ → unitSphere n → EuclideanCliffordCoordinates n := fun j ω =>
    euclideanCliffordCoordinateEquiv n
      ((euclideanNorm (euclideanSpaceEquiv n (r • (ω : 𝔼))) ^ (n + 2 * j))⁻¹ •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n (r • (ω : 𝔼))) *
          cliffordPolynomialRealize n (B j) (euclideanSpaceEquiv n (r • (ω : 𝔼)))))
  have hunif : TendstoUniformly (fun N ω => ∑ j ∈ Finset.range N, t j ω) (fun ω => ∑' j, t j ω)
      atTop :=
    tendstoUniformly_tsum_nat hC fun j ω => hCb j _ (hnorm ω).ge
  have htsum : (fun ω => ∑' j, t j ω) = F := by
    funext ω
    rw [hF, (hsum _ (by rw [hnorm]; exact hr)).tsum_eq]
    rfl
  set P : ℕ → CliffordPolynomial n := fun N =>
    ∑ j ∈ Finset.range N, ((r ^ (n - 1 + j))⁻¹) • polynomialPosition (B j)
  have hP : ∀ N, sphereRestrictCoord n (P N) = fun ω => ∑ j ∈ Finset.range N, t j ω := by
    intro N
    funext ω
    rw [sphereRestrictCoord_apply, sphereCoordinates_apply, sphereRestrict_apply]
    simp only [P, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := outerMonogenicTerm_smul hn ((mem_homogeneousMonogenicSubmodule _).1 (hB j)).1
      hr0 (euclideanSpaceEquiv n (ω : 𝔼))
    have hω : euclideanNorm (euclideanSpaceEquiv n (ω : 𝔼)) = 1 := by
      rw [euclideanNorm_euclideanSpaceEquiv, mem_unitSphere_iff.1 ω.2]
    simp only [t, map_smul (euclideanSpaceEquiv n), h, hω, one_pow, inv_one, one_smul,
      cliffordPolynomialRealize_polynomialPosition, smoothPosition]
    rw [map_smul]
  have hlim' : Tendsto (fun N => sphereRestrictCoord n (P N)) atTop (𝓝 F) := by
    rw [ContinuousMap.tendsto_iff_tendstoUniformly, ← htsum]
    simpa only [hP] using hunif
  exact ((sphereContinuousL2 n).continuous.tendsto F).comp hlim'

/-- **The trace of a monogenic function outside a ball lies in `M_{0,2}`**, `n ≥ 3`: for `g` `C²`
and monogenic on `|y| > ρ` with `g → 0` at infinity and every `r > ρ`, the class of `ω ↦ g(rω)`
lies in the closed span of the `ω M_k`. On the sphere the Laurent terms are
`r^{1−n−j} ω Bⱼ(ω)`, restrictions of position images of inner spherical monogenics, and their partial
sums converge (`exists_hasSum_outerMonogenic`, `tendsto_sphereRestrictL2_sum_outerMonogenic`). -/
theorem sphereContinuousL2_mem_hardyOuterL2 (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hD : Set.EqOn (smoothDirac g) 0 {y | ρ < euclideanNorm y})
    (hlim : Tendsto (cliffordCoordinates g) (cocompact _) (𝓝 0)) {r : ℝ} (hr : ρ < r)
    (F : C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ ω : unitSphere n, F ω = cliffordCoordinatesL2 g (r • (ω : 𝔼))) :
    sphereContinuousL2 n F ∈ hardyOuterL2 n := by
  obtain ⟨B, hB, hsum, hbd⟩ := exists_hasSum_outerMonogenic hn hρ hg hD hlim
  refine isClosed_hardyOuterL2.mem_of_tendsto
    (tendsto_sphereRestrictL2_sum_outerMonogenic hρ hB hsum hbd (by omega) hr F hF)
    (Eventually.of_forall fun N => ?_)
  simp only [map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (sphericalMonogenicPositionL2_le_hardyOuterL2 j
    ⟨polynomialPosition (B j), ⟨B j, hB j, rfl⟩, rfl⟩)

/-- **Boundary values of monogenic functions outside the ball lie in `M_{0,2}`**
[DSS92, II.1.8.2, Theorem 3, p. 198, the "if" direction], `n ≥ 3`: if `g` is monogenic on
`|y| > ρ`, `ρ ≤ 1`, with `g → 0` at infinity, and its traces `ω ↦ g(rω)` converge in
`L²(S^{n−1}; Cl_{0,n})` to `f` as `r → 1⁺`, then `f ∈ M_{0,2} = M²ᗮ`. -/
theorem mem_hardyOuterL2_of_tendsto (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hD : Set.EqOn (smoothDirac g) 0 {y | ρ < euclideanNorm y})
    (hlim : Tendsto (cliffordCoordinates g) (cocompact _) (𝓝 0))
    (F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ r, 1 < r → ∀ ω : unitSphere n, F r ω = cliffordCoordinatesL2 g (r • (ω : 𝔼)))
    {f : CliffordSphereL2 n} (hf : Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[>] 1) (𝓝 f)) :
    f ∈ hardyOuterL2 n := by
  refine isClosed_hardyOuterL2.mem_of_tendsto hf ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
  exact sphereContinuousL2_mem_hardyOuterL2 hn hρ hg hD hlim (hρ1.trans_lt hr) (F r) (hF r hr)

/-! ## Every element of the Hardy space is a boundary value -/

open MvPolynomial in
/-- `dim H_k ≤ (k + 1)ⁿ`: the harmonics of degree `k` lie in the span of the monomials of degree
`k`, whose exponents lie in `{0, …, k}ⁿ`. -/
theorem finrank_sphericalHarmonicLp_le (hn : 0 < n) (k : ℕ) :
    Module.finrank ℝ (sphericalHarmonicLp n k) ≤ (k + 1) ^ n := by
  classical
  rw [finrank_sphericalHarmonicLp, ← (sphericalHarmonicEquiv (k := k) hn).finrank_eq]
  set S : Finset (Fin n → ℕ) := Finset.piAntidiag Finset.univ k
  set T : Set (MvPolynomial (Fin n) ℝ) :=
    (fun m : Fin n → ℕ => monomial (Finsupp.equivFunOnFinite.symm m) (1 : ℝ)) '' (S : Set _)
  have hmono : ∀ α : Fin n →₀ ℕ, α.degree = k →
      monomial α (1 : ℝ) ∈ Submodule.span ℝ T := by
    intro α hα
    have hαS : (⇑α : Fin n → ℕ) ∈ S := by
      rw [Finset.mem_piAntidiag, ← Finsupp.degree_eq_sum, hα]
      exact ⟨rfl, fun i _ => Finset.mem_univ i⟩
    exact Submodule.subset_span ⟨⇑α, hαS, by simp⟩
  have hle : scalarHarmonicSubmodule n k ≤ Submodule.span ℝ T := fun p hp =>
    mem_span_of_isHomogeneous_of_monomial_mem hmono ((mem_scalarHarmonicSubmodule p).1 hp).1
  let _ : Fintype T := (S.finite_toSet.image _).fintype
  have _ : Module.Finite ℝ (Submodule.span ℝ T) :=
    FiniteDimensional.span_of_finite ℝ (S.finite_toSet.image _)
  refine (Submodule.finrank_mono hle).trans ((finrank_span_le_card T).trans ?_)
  have hTS : T.toFinset.card ≤ S.card := by
    rw [show T.toFinset = S.image (fun m : Fin n → ℕ =>
      monomial (Finsupp.equivFunOnFinite.symm m) (1 : ℝ)) by ext; simp [T]]
    exact Finset.card_image_le
  refine hTS.trans ?_
  calc S.card ≤ (Fintype.piFinset fun _ : Fin n => Finset.range (k + 1)).card :=
        Finset.card_le_card fun m hm => by
          rw [Fintype.mem_piFinset]
          intro i
          rw [Finset.mem_range, Nat.lt_succ_iff]
          have h := (Finset.mem_piAntidiag.1 hm).1
          rw [← h]
          exact Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
    _ = (k + 1) ^ n := by rw [Fintype.card_piFinset]; simp

/-- `∑ₖ (k + 1)ⁿ rᵏ < ∞` for `0 ≤ r < 1`. -/
theorem summable_succ_pow_mul_pow (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable fun k : ℕ => ((k : ℝ) + 1) ^ m * r ^ k := by
  have hr' : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have h : ∀ k : ℕ, ((k : ℝ) + 1) ^ m * r ^ k =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * ((k : ℝ) ^ j * r ^ k) := fun k => by
    rw [add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one]
    ring
  simp_rw [h]
  exact summable_sum fun j _ => (summable_pow_mul_geometric_of_norm_lt_one j hr').mul_left _

/-- `∑ₖ rᵏ √(dim H_k / σ) < ∞` for `0 ≤ r < 1`, `n ≥ 1`. -/
theorem summable_pow_mul_sphericalHarmonicSupConst (hn : 0 < n) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 1) : Summable fun k => r ^ k * sphericalHarmonicSupConst n k := by
  set σ := (sphereMeasure n).real Set.univ
  have hσ : 0 ≤ σ := ENNReal.toReal_nonneg
  have hb : ∀ k, sphericalHarmonicSupConst n k ≤ σ⁻¹ * ((k : ℝ) + 1) ^ n + 1 := fun k => by
    have hd : (Module.finrank ℝ (sphericalHarmonicLp n k) : ℝ) ≤ ((k : ℝ) + 1) ^ n := by
      exact_mod_cast finrank_sphericalHarmonicLp_le hn k
    set x := (Module.finrank ℝ (sphericalHarmonicLp n k) : ℝ) / σ
    have hx0 : 0 ≤ x := by positivity
    have hx : x ≤ σ⁻¹ * ((k : ℝ) + 1) ^ n := by
      simp only [x, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hd (inv_nonneg.2 hσ)
    calc sphericalHarmonicSupConst n k = Real.sqrt x := rfl
      _ ≤ Real.sqrt ((x + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = x + 1 := Real.sqrt_sq (by linarith)
      _ ≤ _ := by linarith
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg hr0 k) (Real.sqrt_nonneg _))
    (fun k => mul_le_mul_of_nonneg_left (hb k) (pow_nonneg hr0 k)) ?_
  have h1 := (summable_succ_pow_mul_pow n hr0 hr).mul_left σ⁻¹
  have h2 := summable_geometric_of_lt_one hr0 hr
  refine (h1.add h2).congr fun k => ?_
  ring

/-- **Every element of the Hardy space is a boundary value** [DSS92, II.1.8.2, Theorem 2, p. 197,
the "only if" direction], `n ≥ 2`: for `f ∈ M²` there is `g` monogenic in the open unit ball whose
traces `ω ↦ g(rω)` converge to `f` in `L²(S^{n−1}; Cl_{0,n})` as `r → 1⁻`. With
`f = ∑ₖ P(k) f` and `P(k) f = Qₖ|_S`, `Qₖ ∈ M_k`, `g = ∑ₖ Qₖ`: the pointwise bound
`|Qₖ(ω)| ≤ √(dim H_k / σ) ‖f‖` (`abs_euclideanCliffordCoordinateEquiv_sphereRestrict_le`) and
`dim H_k ≤ (k + 1)ⁿ` make the series converge locally uniformly in the ball, so `g` is monogenic
(`smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum`); its trace at radius `r` has
components `rᵏ P(k) f`, and `∑ₖ (1 − rᵏ)² ‖P(k) f‖² → 0`. -/
theorem exists_monogenic_tendsto_of_mem_hardyL2 (hn : 2 ≤ n) {f : CliffordSphereL2 n}
    (hf : f ∈ hardyL2 n) :
    ∃ g : EuclideanPoint n → EuclideanCliffordAlgebra n,
      CliffordContDiffOn 2 g {y | euclideanNorm y < 1} ∧
      Set.EqOn (smoothDirac g) 0 {y | euclideanNorm y < 1} ∧
      ∃ F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n),
        (∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n,
          F r ω = cliffordCoordinatesL2 g (r • (ω : 𝔼))) ∧
        Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[<] 1) (𝓝 f) := by
  classical
  set Ω := {y : EuclideanPoint n | euclideanNorm y < 1}
  have hΩ : IsOpen Ω := isOpen_lt continuous_euclideanNorm continuous_const
  have hΩ' : euclideanSpaceEquiv n ⁻¹' Ω = ball (0 : 𝔼) 1 := by
    ext y; simp [Ω, euclideanNorm_euclideanSpaceEquiv]
  have hH := sphericalDiracPiece_isHilbertSum (n := n)
  -- the components of `f`
  have hQex : ∀ k, ∃ Q ∈ homogeneousMonogenicSubmodule n k,
      sphereRestrictL2 n Q = (sphericalDiracPiece n (.inl k)).starProjection f := fun k =>
    Submodule.starProjection_apply_mem (sphericalDiracPiece n (.inl k)) f
  choose Q hQ hQf using hQex
  have hinr : ∀ k, (sphericalDiracPiece n (.inr k)).starProjection f = 0 := fun k => by
    refine (Submodule.starProjection_apply_eq_zero_iff _).2 ?_
    have h1 : sphericalMonogenicPositionL2 n k ≤ (hardyL2 n)ᗮ := by
      rw [orthogonal_hardyL2]; exact sphericalMonogenicPositionL2_le_hardyOuterL2 k
    exact Submodule.isOrtho_iff_le.1 (Submodule.isOrtho_iff_le.2 h1).symm hf
  have hhar : ∀ k, Q k ∈ homogeneousHarmonicSubmodule n k := fun k =>
    (mem_homogeneousHarmonicSubmodule _).2 ⟨((mem_homogeneousMonogenicSubmodule _).1 (hQ k)).1,
      homogeneousMonogenic_harmonic ⟨Q k, hQ k⟩⟩
  set c : ℕ → ℝ := fun k => sphericalHarmonicSupConst n k * ‖f‖
  have hc0 : ∀ k, 0 ≤ c k := fun k => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  -- the pointwise bound on the sphere, and then everywhere
  have hbdS : ∀ k (ω : unitSphere n), ‖cliffordCoordinatesL2 (cliffordPolynomialRealize n (Q k))
      (ω : 𝔼)‖ ≤ c k := fun k ω => by
    refine (pi_norm_le_iff_of_nonneg (hc0 k)).2 fun s => ?_
    rw [Real.norm_eq_abs]
    have h := abs_euclideanCliffordCoordinateEquiv_sphereRestrict_le (hhar k) ω s
    rw [hQf] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Submodule.norm_starProjection_apply_le _ _)
      (Real.sqrt_nonneg _))
  have hhom : ∀ k (t : ℝ) (y : 𝔼), cliffordCoordinatesL2 (cliffordPolynomialRealize n (Q k))
      (t • y) = t ^ k • cliffordCoordinatesL2 (cliffordPolynomialRealize n (Q k)) y :=
    fun k t y => by
      simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, map_smul,
        cliffordPolynomialRealize_smul_of_mem_homogeneous
          ((mem_homogeneousMonogenicSubmodule _).1 (hQ k)).1]
  have hbd : ∀ k (y : 𝔼), ‖cliffordCoordinatesL2 (cliffordPolynomialRealize n (Q k)) y‖ ≤
      ‖y‖ ^ k * c k := fun k y => by
    obtain ⟨η, hη⟩ := exists_eq_norm_smul_unitSphere (by omega) y
    conv_lhs => rw [hη]
    rw [hhom, norm_smul, norm_pow, norm_norm]
    exact mul_le_mul_of_nonneg_left (hbdS k η) (pow_nonneg (norm_nonneg _) _)
  -- the function
  set g : EuclideanPoint n → EuclideanCliffordAlgebra n := fun x =>
    (euclideanCliffordCoordinateEquiv n).symm
      (∑' k, cliffordCoordinates (cliffordPolynomialRealize n (Q k)) x)
  have hgL2 : ∀ y, cliffordCoordinatesL2 g y =
      ∑' k, cliffordCoordinatesL2 (cliffordPolynomialRealize n (Q k)) y := fun y => by
    simp [g, cliffordCoordinatesL2, cliffordCoordinates_apply]
  have hunif : ∀ ρ, 0 ≤ ρ → ρ < 1 → TendstoUniformlyOn
      (fun N y => ∑ k ∈ Finset.range N, cliffordCoordinatesL2 (cliffordPolynomialRealize n (Q k)) y)
      (cliffordCoordinatesL2 g) atTop (closedBall (0 : 𝔼) ρ) := fun ρ hρ0 hρ => by
    have hs := (summable_pow_mul_sphericalHarmonicSupConst (n := n) (by omega) hρ0 hρ).mul_right ‖f‖
    refine (tendstoUniformlyOn_tsum_nat hs fun k y hy => ?_).congr_right fun y _ => (hgL2 y).symm
    rw [mem_closedBall_zero_iff] at hy
    refine (hbd k y).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hy k) (hc0 k)
  have hlim : TendstoLocallyUniformlyOn
      (fun N => cliffordCoordinatesL2 (fun x => ∑ k ∈ Finset.range N,
        cliffordPolynomialRealize n (Q k) x))
      (cliffordCoordinatesL2 g) atTop (euclideanSpaceEquiv n ⁻¹' Ω) := by
    rw [hΩ', tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK hKc
    obtain ⟨ρ', hρ', hKρ'⟩ := exists_lt_subset_ball hKc.isClosed hK
    set ρ := max ρ' 0
    have hρ0 : 0 ≤ ρ := le_max_right _ _
    have hρ : ρ < 1 := max_lt hρ' one_pos
    have hKρ : K ⊆ ball 0 ρ := hKρ'.trans (ball_subset_ball (le_max_left _ _))
    refine ((hunif ρ hρ0 hρ).mono (hKρ.trans ball_subset_closedBall)).congr
      (Eventually.of_forall fun N y _ => ?_)
    simp only [cliffordCoordinatesL2, cliffordCoordinates_finset_sum, Finset.sum_apply]
  have hmon := (smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum hn hΩ (fun k =>
    ⟨(cliffordSmooth_iff.1 (cliffordPolynomialRealize_smooth (Q k))).contDiffOn.of_le (by simp),
      fun x _ => by
        rw [smoothDirac_cliffordPolynomialRealize,
          ((mem_homogeneousMonogenicSubmodule _).1 (hQ k)).2, map_zero]⟩) hlim).1
  refine ⟨g, hmon.1, hmon.2, ?_⟩
  -- the traces
  have hgcont : ContinuousOn (cliffordCoordinatesL2 g) (ball (0 : 𝔼) 1) := by
    rw [← hΩ']
    exact hmon.1.continuousOn.comp (euclideanSpaceEquiv n).continuous.continuousOn fun y hy => hy
  have hmaps : ∀ r : ℝ, |r| < 1 → ∀ ω : unitSphere n, r • (ω : 𝔼) ∈ ball (0 : 𝔼) 1 := fun r hr ω => by
    rw [mem_ball_zero_iff, norm_smul, mem_unitSphere_iff.1 ω.2, mul_one, Real.norm_eq_abs]
    exact hr
  have hFc : ∀ r : ℝ, |r| < 1 → Continuous fun ω : unitSphere n => cliffordCoordinatesL2 g (r • (ω : 𝔼)) :=
    fun r hr => hgcont.comp_continuous (continuous_subtype_val.const_smul r) (hmaps r hr)
  let F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n) := fun r =>
    if h : |r| < 1 then ⟨_, hFc r h⟩ else 0
  have hFr : ∀ (r : ℝ) (hr : |r| < 1) (ω : unitSphere n),
      F r ω = cliffordCoordinatesL2 g (r • (ω : 𝔼)) :=
    fun r hr ω => by simp only [F, hr, ↓reduceDIte]; rfl
  have habs : ∀ r : ℝ, 0 ≤ r → r < 1 → |r| < 1 := fun r h0 h1 => by rwa [abs_of_nonneg h0]
  refine ⟨F, fun r h0 h1 ω => hFr r (habs r h0.le h1) ω, ?_⟩
  -- the components of the traces
  set P : ℕ ⊕ ℕ → CliffordSphereL2 n →L[ℝ] CliffordSphereL2 n := fun i =>
    (sphericalDiracPiece n i).starProjection
  have hPP : ∀ i j (v : CliffordSphereL2 n), (sphericalDiracPiece n i).starProjection
      ((sphericalDiracPiece n j).starProjection v) =
        if i = j then (sphericalDiracPiece n i).starProjection v else 0 := by
    intro i j v
    split_ifs with hij
    · subst hij
      exact Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)
    · exact (Submodule.starProjection_apply_eq_zero_iff _).2
        (hH.OrthogonalFamily.isOrtho (Ne.symm hij) (Submodule.starProjection_apply_mem _ _))
  set μ : ℝ → ℕ ⊕ ℕ → ℝ := fun r i => Sum.elim (fun j => r ^ j) (fun _ => 0) i
  have hproj : ∀ r : ℝ, 0 ≤ r → r < 1 → ∀ i, P i (sphereContinuousL2 n (F r)) = μ r i • P i f := by
    intro r h0 h1 i
    have hS : Tendsto (fun N => sphereRestrictCoord n (∑ k ∈ Finset.range N, r ^ k • Q k)) atTop
        (𝓝 (F r)) := by
      rw [ContinuousMap.tendsto_iff_tendstoUniformly, ← tendstoUniformlyOn_univ]
      have h := (hunif r h0 h1).comp (fun ω : unitSphere n => r • (ω : 𝔼))
      have hpre : (fun ω : unitSphere n => r • (ω : 𝔼)) ⁻¹' closedBall 0 r = Set.univ := by
        ext ω
        simp only [Set.mem_preimage, mem_closedBall_zero_iff, norm_smul,
          mem_unitSphere_iff.1 ω.2, mul_one, Real.norm_eq_abs, abs_of_nonneg h0, le_refl,
          Set.mem_univ]
      rw [hpre] at h
      refine h.congr (Eventually.of_forall fun N ω _ => ?_) |>.congr_right fun ω _ => ?_
      · show ∑ k ∈ Finset.range N, cliffordCoordinatesL2 (cliffordPolynomialRealize n (Q k))
            (r • (ω : 𝔼)) = sphereRestrictCoord n (∑ k ∈ Finset.range N, r ^ k • Q k) ω
        rw [sphereRestrictCoord_apply, sphereCoordinates_apply, sphereRestrict_apply, map_sum,
          Finset.sum_apply, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hhom, map_smul, Pi.smul_apply, map_smul]
        rfl
      · simp only [Function.comp_apply]
        exact (hFr r (habs r h0 h1) ω).symm
    have hL := ((P i).continuous.tendsto _).comp
      (((sphereContinuousL2 n).continuous.tendsto (F r)).comp hS)
    refine tendsto_nhds_unique hL (tendsto_const_nhds.congr' ?_)
    cases i with
    | inl j =>
      filter_upwards [eventually_gt_atTop j] with N hN
      simp only [Function.comp_apply]
      change μ r (.inl j) • P (.inl j) f = P (.inl j) (sphereRestrictL2 n _)
      simp only [P, map_sum, map_smul, hQf, hPP, Sum.inl.injEq, smul_ite, smul_zero,
        Finset.sum_ite_eq, Finset.mem_range, hN, ite_true, μ, Sum.elim_inl]
    | inr j =>
      refine Eventually.of_forall fun N => ?_
      simp only [Function.comp_apply]
      change μ r (.inr j) • P (.inr j) f = P (.inr j) (sphereRestrictL2 n _)
      simp only [P, map_sum, map_smul, hQf, hPP, reduceCtorEq, ite_false, smul_zero,
        Finset.sum_const_zero, μ, Sum.elim_inr, zero_smul]
  -- the limit
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun r => ‖sphereContinuousL2 n (F r) - f‖ ^ 2) (𝓝[<] 1) (𝓝 0) := by
    have hbound := (hasSum_norm_sq_starProjection_of_isHilbertSum hH f).summable
    have hfin := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[<] (1 : ℝ))
      (f := fun r i => ((μ r i - 1) ^ 2 * ‖P i f‖ ^ 2 : ℝ)) (g := fun _ => (0 : ℝ))
      (bound := fun i => ‖P i f‖ ^ 2) hbound ?_ ?_
    · rw [tsum_zero] at hfin
      refine hfin.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
      refine ((hasSum_norm_sq_starProjection_of_isHilbertSum hH _).tsum_eq.symm.trans ?_).symm
      refine tsum_congr fun i => ?_
      change ‖P i (sphereContinuousL2 n (F r) - f)‖ ^ 2 = _
      rw [map_sub, hproj r hr.1.le hr.2 i,
        show ∀ (a : ℝ) (x : CliffordSphereL2 n), a • x - x = (a - 1) • x from
          fun a x => by rw [sub_smul, one_smul],
        norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    · intro i
      cases i with
      | inl j =>
        have h : Tendsto (fun r : ℝ => (r ^ j - 1) ^ 2 * ‖P (.inl j) f‖ ^ 2) (𝓝[<] 1)
            (𝓝 ((1 ^ j - 1) ^ 2 * ‖P (.inl j) f‖ ^ 2)) :=
          ((((continuous_pow j).tendsto 1).sub tendsto_const_nhds).pow 2).mul_const _
            |>.mono_left nhdsWithin_le_nhds
        simpa [μ] using h
      | inr j =>
        simp only [μ, Sum.elim_inr, zero_sub, even_two, Even.neg_pow, one_pow, one_mul]
        change Tendsto (fun _ => ‖(sphericalDiracPiece n (.inr j)).starProjection f‖ ^ 2) _ _
        rw [hinr j, norm_zero]
        simp
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr i
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_of_le_one_left (by positivity) ?_
      cases i with
      | inl j =>
        have h1 : r ^ j ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
        have h2 : 0 ≤ r ^ j := pow_nonneg hr.1.le j
        simp only [μ, Sum.elim_inl]
        nlinarith
      | inr j => simp [μ]
  have h := (hsq.sqrt).congr' (Eventually.of_forall fun r => Real.sqrt_sq (norm_nonneg _))
  simpa using h

/-- **The Hardy space is the space of `L²` boundary values of monogenic functions in the ball**
[DSS92, II.1.8.2, Theorem 2, p. 197], `n ≥ 2`: `f ∈ M²` iff there is `g` monogenic in the open unit
ball whose traces `ω ↦ g(rω)` converge to `f` in `L²(S^{n−1}; Cl_{0,n})` as `r → 1⁻`. -/
theorem mem_hardyL2_iff (hn : 2 ≤ n) {f : CliffordSphereL2 n} :
    f ∈ hardyL2 n ↔ ∃ g : EuclideanPoint n → EuclideanCliffordAlgebra n,
      CliffordContDiffOn 2 g {y | euclideanNorm y < 1} ∧
      Set.EqOn (smoothDirac g) 0 {y | euclideanNorm y < 1} ∧
      ∃ F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n),
        (∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n,
          F r ω = cliffordCoordinatesL2 g (r • (ω : 𝔼))) ∧
        Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[<] 1) (𝓝 f) := by
  refine ⟨exists_monogenic_tendsto_of_mem_hardyL2 hn, fun ⟨g, hg, hD, F, hF, hlim⟩ => ?_⟩
  refine mem_hardyL2_of_tendsto hn (isOpen_lt continuous_euclideanNorm continuous_const) hg hD
    (fun y hy => ?_) F hF hlim
  simpa [euclideanNorm_euclideanSpaceEquiv] using hy

/-! ## Every element of `M_{0,2}` is a boundary value -/

/-- **The outer spherical monogenic is the inversion of the inner one**: for `B` homogeneous of degree
`k`, `I* B (y) = |y|^{−n−2k} y B(y)` at every `y`. -/
theorem smoothInversion_realize_eq {k : ℕ} {B : CliffordPolynomial n}
    (hB : B ∈ homogeneousCliffordSubmodule n k) (y : EuclideanPoint n) :
    smoothInversion (cliffordPolynomialRealize n B) y =
      (euclideanNorm y ^ (n + 2 * k))⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm n) y *
        cliffordPolynomialRealize n B y) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [smoothInversion, cauchyKernel_zero, euclideanNorm, euclideanNormSq]
  have hr : 0 < euclideanNorm y := by
    have h := euclideanNorm_euclideanSpaceEquiv ((euclideanSpaceEquiv n).symm y)
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    rw [h, norm_pos_iff]
    intro h0
    exact hy (by simpa using congrArg (euclideanSpaceEquiv n) h0)
  have hsq : euclideanNormSq y = euclideanNorm y ^ 2 := (sq_euclideanNorm y).symm
  rw [smoothInversion, cauchyKernel_eq_smul_ι, inversionMap_eq_smul,
    cliffordPolynomialRealize_smul_of_mem_homogeneous hB, smul_mul_smul_comm, hsq]
  congr 1
  set r := euclideanNorm y
  have h1 : (r ^ 2) ^ (-(n : ℝ) / 2) = (r ^ n)⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_mul hr.le, show (2 : ℝ) * (-(n : ℝ) / 2) = -(n : ℝ) by ring,
      Real.rpow_neg hr.le, Real.rpow_natCast]
  rw [h1, inv_pow, ← mul_inv, ← pow_mul, ← pow_add]

/-- **Every element of `M_{0,2}` is a boundary value** [DSS92, II.1.8.2, Theorem 3, p. 198, the
"only if" direction], `n ≥ 3`: for `f ∈ M_{0,2}` there is `g` monogenic on `|y| > 1` with `g → 0` at
infinity whose traces `ω ↦ g(rω)` converge to `f` in `L²(S^{n−1}; Cl_{0,n})` as `r → 1⁺`. With
`Q(k) f = (ω Bₖ)|_S`, `Bₖ ∈ M_k`, `g(y) = ∑ₖ y |y|^{−n−2k} Bₖ(y) = ∑ₖ I* Bₖ (y)`; each term is an outer
spherical monogenic (`smoothInversion_realize_eq`), bounded on `|y| = s ≥ 1` by
`s^{−(n−1+k)} √(dim H_{k+1} / σ) ‖f‖`. -/
theorem exists_monogenic_tendsto_of_mem_hardyOuterL2 (hn : 3 ≤ n) {f : CliffordSphereL2 n}
    (hf : f ∈ hardyOuterL2 n) :
    ∃ g : EuclideanPoint n → EuclideanCliffordAlgebra n,
      CliffordContDiffOn 2 g {y | 1 < euclideanNorm y} ∧
      Set.EqOn (smoothDirac g) 0 {y | 1 < euclideanNorm y} ∧
      Tendsto (cliffordCoordinates g) (cocompact _) (𝓝 0) ∧
      ∃ F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n),
        (∀ r, 1 < r → ∀ ω : unitSphere n, F r ω = cliffordCoordinatesL2 g (r • (ω : 𝔼))) ∧
        Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[>] 1) (𝓝 f) := by
  classical
  set Ω := {y : EuclideanPoint n | 1 < euclideanNorm y}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const continuous_euclideanNorm
  have hΩ' : euclideanSpaceEquiv n ⁻¹' Ω = {x : 𝔼 | 1 < ‖x‖} := by
    ext y; simp [Ω, euclideanNorm_euclideanSpaceEquiv]
  have hH := sphericalDiracPiece_isHilbertSum (n := n)
  have hBex : ∀ k, ∃ B ∈ homogeneousMonogenicSubmodule n k,
      sphereRestrictL2 n (polynomialPosition B) =
        (sphericalDiracPiece n (.inr k)).starProjection f := fun k => by
    obtain ⟨R, ⟨B, hB, rfl⟩, h⟩ :=
      Submodule.starProjection_apply_mem (sphericalDiracPiece n (.inr k)) f
    exact ⟨B, hB, h⟩
  choose B hB hBf using hBex
  have hinl : ∀ k, (sphericalDiracPiece n (.inl k)).starProjection f = 0 := fun k => by
    refine (Submodule.starProjection_apply_eq_zero_iff _).2 ?_
    rw [← orthogonal_hardyL2] at hf
    exact Submodule.orthogonal_le (sphericalMonogenicL2_le_hardyL2 k) hf
  have hhomB : ∀ k, B k ∈ homogeneousCliffordSubmodule n k := fun k =>
    ((mem_homogeneousMonogenicSubmodule _).1 (hB k)).1
  have hhar : ∀ k, polynomialPosition (B k) ∈ homogeneousHarmonicSubmodule n (k + 1) := fun k =>
    (mem_homogeneousHarmonicSubmodule _).2 ⟨polynomialPosition_mem_homogeneous (hhomB k),
      polynomialHarmonic_polynomialPosition (hB k)⟩
  set c : ℕ → ℝ := fun k => sphericalHarmonicSupConst n (k + 1) * ‖f‖
  have hc0 : ∀ k, 0 ≤ c k := fun k => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  set T : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n := fun k y =>
    (euclideanNorm y ^ (n + 2 * k))⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm n) y *
      cliffordPolynomialRealize n (B k) y)
  have hbdS : ∀ k (ω : unitSphere n), ‖cliffordCoordinatesL2 (T k) (ω : 𝔼)‖ ≤ c k := fun k ω => by
    have hω : euclideanNorm (euclideanSpaceEquiv n (ω : 𝔼)) = 1 := by
      rw [euclideanNorm_euclideanSpaceEquiv, mem_unitSphere_iff.1 ω.2]
    refine (pi_norm_le_iff_of_nonneg (hc0 k)).2 fun s => ?_
    rw [Real.norm_eq_abs]
    have h := abs_euclideanCliffordCoordinateEquiv_sphereRestrict_le (hhar k) ω s
    rw [hBf] at h
    refine le_of_eq_of_le ?_ (h.trans (mul_le_mul_of_nonneg_left
      (Submodule.norm_starProjection_apply_le _ _) (Real.sqrt_nonneg _)))
    simp only [T, cliffordCoordinatesL2, cliffordCoordinates_apply, hω, one_pow, inv_one, one_smul,
      sphereRestrict_apply, cliffordPolynomialRealize_polynomialPosition, smoothPosition]
  have hbd : ∀ k (x : 𝔼), 1 ≤ ‖x‖ →
      ‖cliffordCoordinatesL2 (T k) x‖ ≤ (‖x‖ ^ (n - 1 + k))⁻¹ * c k := fun k x hx => by
    obtain ⟨η, hη⟩ := exists_eq_norm_smul_unitSphere (by omega) x
    have hx0 : 0 < ‖x‖ := zero_lt_one.trans_le hx
    have h := outerMonogenicTerm_smul (by omega) (hhomB k) hx0 (euclideanSpaceEquiv n (η : 𝔼))
    conv_lhs => rw [hη]
    simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, map_smul]
    rw [show T k (‖x‖ • euclideanSpaceEquiv n (η : 𝔼)) = _ from h, map_smul, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (hbdS k η) (by positivity)
  set g : EuclideanPoint n → EuclideanCliffordAlgebra n := fun x =>
    (euclideanCliffordCoordinateEquiv n).symm (∑' k, cliffordCoordinates (T k) x)
  have hgL2 : ∀ y, cliffordCoordinatesL2 g y = ∑' k, cliffordCoordinatesL2 (T k) y := fun y => by
    simp [g, cliffordCoordinatesL2, cliffordCoordinates_apply]
  have hsumm : ∀ ρ : ℝ, 1 < ρ → Summable fun k => (ρ⁻¹) ^ k * c k := fun ρ hρ => by
    have hr0 : 0 ≤ ρ⁻¹ := inv_nonneg.2 (zero_le_one.trans hρ.le)
    have hr1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
    have h := (summable_nat_add_iff 1).2
      (summable_pow_mul_sphericalHarmonicSupConst (n := n) (by omega) hr0 hr1)
    refine ((h.mul_left ρ).mul_right ‖f‖).congr fun k => ?_
    simp only [c, pow_succ]
    field_simp
  have hbdρ : ∀ ρ : ℝ, 1 < ρ → ∀ k (x : 𝔼), ρ ≤ ‖x‖ →
      ‖cliffordCoordinatesL2 (T k) x‖ ≤ (ρ⁻¹) ^ k * c k := fun ρ hρ k x hx => by
    refine (hbd k x (hρ.le.trans hx)).trans (mul_le_mul_of_nonneg_right ?_ (hc0 k))
    have hρ0 : 0 < ρ := zero_lt_one.trans hρ
    rw [inv_pow, pow_add]
    refine inv_anti₀ (by positivity) ?_
    calc ρ ^ k ≤ 1 * ρ ^ k := by rw [one_mul]
      _ ≤ ‖x‖ ^ (n - 1) * ‖x‖ ^ k := mul_le_mul (one_le_pow₀ (hρ.le.trans hx))
          (pow_le_pow_left₀ hρ0.le hx k) (by positivity) (by positivity)
  have hunif : ∀ ρ : ℝ, 1 < ρ → TendstoUniformlyOn
      (fun N y => ∑ k ∈ Finset.range N, cliffordCoordinatesL2 (T k) y)
      (cliffordCoordinatesL2 g) atTop {x : 𝔼 | ρ ≤ ‖x‖} := fun ρ hρ =>
    (tendstoUniformlyOn_tsum_nat (hsumm ρ hρ) fun k x hx => hbdρ ρ hρ k x hx).congr_right
      fun y _ => (hgL2 y).symm
  have hlim : TendstoLocallyUniformlyOn
      (fun N => cliffordCoordinatesL2 (fun x => ∑ k ∈ Finset.range N, T k x))
      (cliffordCoordinatesL2 g) atTop (euclideanSpaceEquiv n ⁻¹' Ω) := by
    rw [hΩ', tendstoLocallyUniformlyOn_iff_forall_isCompact
      (isOpen_lt continuous_const continuous_norm)]
    intro K hK hKc
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact tendstoUniformlyOn_empty
    obtain ⟨x₀, hx₀, hmin⟩ := hKc.exists_isMinOn hne continuous_norm.continuousOn
    refine ((hunif ‖x₀‖ (hK hx₀)).mono fun x hx => (hmin hx : ‖x₀‖ ≤ ‖x‖)).congr
      (Eventually.of_forall fun N y _ => ?_)
    simp only [cliffordCoordinatesL2, cliffordCoordinates_finset_sum, Finset.sum_apply]
  have hTmon : ∀ k, CliffordContDiffOn 2 (T k) Ω ∧ Set.EqOn (smoothDirac (T k)) 0 Ω := by
    intro k
    have hT : T k = smoothInversion (cliffordPolynomialRealize n (B k)) :=
      funext fun y => (smoothInversion_realize_eq (hhomB k) y).symm
    have h := (isOuterSphericalMonogenic_smoothInversion (hB k)).1
    have hΩ0 : SmoothMonogenicOnNhd (smoothInversion (cliffordPolynomialRealize n (B k))) Ω :=
      fun x hx => h x (fun hx0 => by
        simp only [Set.mem_singleton_iff] at hx0
        subst hx0
        simp [Ω, euclideanNorm, euclideanNormSq] at hx
        linarith)
    rw [smoothMonogenicOnNhd_iff_of_isOpen hΩ] at hΩ0
    rw [hT]
    exact ⟨hΩ0.1.of_le (by simp), hΩ0.2⟩
  have hmon := (smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum (by omega) hΩ hTmon hlim).1
  refine ⟨g, hmon.1, hmon.2, ?_, ?_⟩
  · -- decay at infinity
    have hnormE : ∀ y : EuclideanPoint n, ‖(euclideanSpaceEquiv n).symm y‖ = euclideanNorm y :=
      fun y => by
        have h := euclideanNorm_euclideanSpaceEquiv ((euclideanSpaceEquiv n).symm y)
        rw [ContinuousLinearEquiv.apply_symm_apply] at h
        exact h.symm
    have hsum : ∀ y : EuclideanPoint n, 1 < euclideanNorm y → HasSum (fun j =>
        euclideanCliffordCoordinateEquiv n ((euclideanNorm y ^ (n + 2 * j))⁻¹ •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) y * cliffordPolynomialRealize n (B j) y)))
        (cliffordCoordinates g y) := fun y hy => by
      have hs : Summable fun j => cliffordCoordinatesL2 (T j) ((euclideanSpaceEquiv n).symm y) :=
        Summable.of_norm_bounded (hsumm _ hy) fun j =>
          hbdρ _ hy j _ (by rw [hnormE])
      have h := hs.hasSum
      rw [← hgL2] at h
      simpa [cliffordCoordinatesL2, T] using h
    have hC := hsumm 2 one_lt_two
    have hCb : ∀ j (y : EuclideanPoint n), 2 ≤ euclideanNorm y →
        ‖euclideanCliffordCoordinateEquiv n ((euclideanNorm y ^ (n + 2 * j))⁻¹ •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) y *
            cliffordPolynomialRealize n (B j) y))‖ ≤ (2⁻¹) ^ j * c j := fun j y hy => by
      have h := hbdρ 2 one_lt_two j ((euclideanSpaceEquiv n).symm y) (by rw [hnormE]; exact hy)
      simpa [cliffordCoordinatesL2, T] using h
    set K := (2 : ℝ) ^ (n - 1) * ∑' j, (2⁻¹ : ℝ) ^ j * c j
    have hle : ∀ y : EuclideanPoint n, 2 ≤ euclideanNorm y →
        ‖cliffordCoordinates g y‖ ≤ K * euclideanNormSq y ^ (-((n - 1 : ℕ) : ℝ) / 2) :=
      fun y hy => by
        have h := norm_le_of_hasSum_outerMonogenic (by omega) one_pos one_lt_two
          (fun j => hhomB j) hsum hC hCb hy
        refine h.trans_eq ?_
        have hr : 0 < euclideanNorm y := lt_of_lt_of_le two_pos hy
        rw [← sq_euclideanNorm, ← Real.rpow_two, ← Real.rpow_mul hr.le,
          show (2 : ℝ) * (-((n - 1 : ℕ) : ℝ) / 2) = -((n - 1 : ℕ) : ℝ) by ring,
          Real.rpow_neg hr.le, Real.rpow_natCast]
    have hcomp : IsCompact ((euclideanSpaceEquiv n) '' closedBall (0 : 𝔼) 2) :=
      (isCompact_closedBall 0 2).image (euclideanSpaceEquiv n).continuous
    refine squeeze_zero_norm' ?_ (by
      simpa using (tendsto_euclideanNormSq_rpow_cocompact (n := n)
        (a := -((n - 1 : ℕ) : ℝ) / 2) (by
          have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
          linarith)).const_mul K)
    filter_upwards [hcomp.compl_mem_cocompact] with y hy
    refine hle y ?_
    by_contra h
    exact hy ⟨(euclideanSpaceEquiv n).symm y, by
      rw [mem_closedBall_zero_iff, hnormE]; linarith, by simp⟩
  -- the traces
  have hgcont : ContinuousOn (cliffordCoordinatesL2 g) {x : 𝔼 | 1 < ‖x‖} := by
    rw [← hΩ']
    exact hmon.1.continuousOn.comp (euclideanSpaceEquiv n).continuous.continuousOn fun y hy => hy
  have hmaps : ∀ r : ℝ, 1 < |r| → ∀ ω : unitSphere n, r • (ω : 𝔼) ∈ {x : 𝔼 | 1 < ‖x‖} :=
    fun r hr ω => by
      simp only [Set.mem_ofPred_eq, norm_smul, mem_unitSphere_iff.1 ω.2, mul_one, Real.norm_eq_abs]
      exact hr
  have hFc : ∀ r : ℝ, 1 < |r| →
      Continuous fun ω : unitSphere n => cliffordCoordinatesL2 g (r • (ω : 𝔼)) :=
    fun r hr => hgcont.comp_continuous (continuous_subtype_val.const_smul r) (hmaps r hr)
  let F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n) := fun r =>
    if h : 1 < |r| then ⟨_, hFc r h⟩ else 0
  have hFr : ∀ (r : ℝ) (hr : 1 < |r|) (ω : unitSphere n),
      F r ω = cliffordCoordinatesL2 g (r • (ω : 𝔼)) :=
    fun r hr ω => by simp only [F, hr, ↓reduceDIte]; rfl
  have habs : ∀ r : ℝ, 1 < r → 1 < |r| := fun r h1 => by
    rwa [abs_of_pos (zero_lt_one.trans h1)]
  refine ⟨F, fun r h1 ω => hFr r (habs r h1) ω, ?_⟩
  set P : ℕ ⊕ ℕ → CliffordSphereL2 n →L[ℝ] CliffordSphereL2 n := fun i =>
    (sphericalDiracPiece n i).starProjection
  have hPP : ∀ i j (v : CliffordSphereL2 n), (sphericalDiracPiece n i).starProjection
      ((sphericalDiracPiece n j).starProjection v) =
        if i = j then (sphericalDiracPiece n i).starProjection v else 0 := by
    intro i j v
    split_ifs with hij
    · subst hij
      exact Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)
    · exact (Submodule.starProjection_apply_eq_zero_iff _).2
        (hH.OrthogonalFamily.isOrtho (Ne.symm hij) (Submodule.starProjection_apply_mem _ _))
  set μ : ℝ → ℕ ⊕ ℕ → ℝ := fun r i => Sum.elim (fun _ => 0) (fun j => (r ^ (n - 1 + j))⁻¹) i
  have hproj : ∀ r : ℝ, 1 < r → ∀ i, P i (sphereContinuousL2 n (F r)) = μ r i • P i f := by
    intro r h1 i
    have hr0 : 0 < r := zero_lt_one.trans h1
    have hS : Tendsto (fun N => sphereRestrictCoord n
        (∑ k ∈ Finset.range N, (r ^ (n - 1 + k))⁻¹ • polynomialPosition (B k))) atTop
        (𝓝 (F r)) := by
      rw [ContinuousMap.tendsto_iff_tendstoUniformly, ← tendstoUniformlyOn_univ]
      have h := (hunif r h1).comp (fun ω : unitSphere n => r • (ω : 𝔼))
      have hpre : (fun ω : unitSphere n => r • (ω : 𝔼)) ⁻¹' {x : 𝔼 | r ≤ ‖x‖} = Set.univ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, norm_smul, mem_unitSphere_iff.1 ω.2,
          mul_one, Real.norm_eq_abs, abs_of_pos hr0, le_refl, Set.mem_univ]
      rw [hpre] at h
      refine h.congr (Eventually.of_forall fun N ω _ => ?_) |>.congr_right fun ω _ => ?_
      · show ∑ k ∈ Finset.range N, cliffordCoordinatesL2 (T k) (r • (ω : 𝔼)) =
          sphereRestrictCoord n (∑ k ∈ Finset.range N, (r ^ (n - 1 + k))⁻¹ •
            polynomialPosition (B k)) ω
        rw [sphereRestrictCoord_apply, sphereCoordinates_apply, sphereRestrict_apply, map_sum,
          Finset.sum_apply, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hω : euclideanNorm (euclideanSpaceEquiv n (ω : 𝔼)) = 1 := by
          rw [euclideanNorm_euclideanSpaceEquiv, mem_unitSphere_iff.1 ω.2]
        have h := outerMonogenicTerm_smul (by omega) (hhomB k) hr0 (euclideanSpaceEquiv n (ω : 𝔼))
        simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, map_smul, Pi.smul_apply]
        change euclideanCliffordCoordinateEquiv n (T k (r • euclideanSpaceEquiv n (ω : 𝔼))) = _
        rw [show T k (r • euclideanSpaceEquiv n (ω : 𝔼)) = _ from h]
        simp only [hω, one_pow, inv_one, one_smul, map_smul,
          cliffordPolynomialRealize_polynomialPosition, smoothPosition]
      · simp only [Function.comp_apply]
        exact (hFr r (habs r h1) ω).symm
    have hL := ((P i).continuous.tendsto _).comp
      (((sphereContinuousL2 n).continuous.tendsto (F r)).comp hS)
    refine tendsto_nhds_unique hL (tendsto_const_nhds.congr' ?_)
    cases i with
    | inl j =>
      refine Eventually.of_forall fun N => ?_
      simp only [Function.comp_apply]
      change μ r (.inl j) • P (.inl j) f = P (.inl j) (sphereRestrictL2 n _)
      simp only [P, map_sum, map_smul, hBf, hPP, reduceCtorEq, ite_false, smul_zero,
        Finset.sum_const_zero, μ, Sum.elim_inl, zero_smul]
    | inr j =>
      filter_upwards [eventually_gt_atTop j] with N hN
      simp only [Function.comp_apply]
      change μ r (.inr j) • P (.inr j) f = P (.inr j) (sphereRestrictL2 n _)
      simp only [P, map_sum, map_smul, hBf, hPP, Sum.inr.injEq, smul_ite, smul_zero,
        Finset.sum_ite_eq, Finset.mem_range, hN, ite_true, μ, Sum.elim_inr]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun r => ‖sphereContinuousL2 n (F r) - f‖ ^ 2) (𝓝[>] 1) (𝓝 0) := by
    have hbound := (hasSum_norm_sq_starProjection_of_isHilbertSum hH f).summable
    have hfin := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (1 : ℝ))
      (f := fun r i => ((μ r i - 1) ^ 2 * ‖P i f‖ ^ 2 : ℝ)) (g := fun _ => (0 : ℝ))
      (bound := fun i => ‖P i f‖ ^ 2) hbound ?_ ?_
    · rw [tsum_zero] at hfin
      refine hfin.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
      refine ((hasSum_norm_sq_starProjection_of_isHilbertSum hH _).tsum_eq.symm.trans ?_).symm
      refine tsum_congr fun i => ?_
      change ‖P i (sphereContinuousL2 n (F r) - f)‖ ^ 2 = _
      rw [map_sub, hproj r hr i,
        show ∀ (a : ℝ) (x : CliffordSphereL2 n), a • x - x = (a - 1) • x from
          fun a x => by rw [sub_smul, one_smul],
        norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    · intro i
      cases i with
      | inl j =>
        simp only [μ, Sum.elim_inl, zero_sub, even_two, Even.neg_pow, one_pow, one_mul]
        change Tendsto (fun _ => ‖(sphericalDiracPiece n (.inl j)).starProjection f‖ ^ 2) _ _
        rw [hinl j, norm_zero]
        simp
      | inr j =>
        have hcont : ContinuousAt (fun r : ℝ => ((r ^ (n - 1 + j))⁻¹ - 1) ^ 2 *
            ‖P (.inr j) f‖ ^ 2) 1 := by fun_prop (disch := simp)
        have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
        simpa [μ] using h
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r) i
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_of_le_one_left (by positivity) ?_
      cases i with
      | inl j => simp [μ]
      | inr j =>
        have h1 : 1 ≤ r ^ (n - 1 + j) := one_le_pow₀ hr.le
        have h2 : (r ^ (n - 1 + j))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
        have h3 : 0 ≤ (r ^ (n - 1 + j))⁻¹ := by positivity
        simp only [μ, Sum.elim_inr]
        nlinarith
  have h := (hsq.sqrt).congr' (Eventually.of_forall fun r => Real.sqrt_sq (norm_nonneg _))
  simpa using h

/-- **`M_{0,2}` is the space of `L²` boundary values of monogenic functions outside the ball vanishing
at infinity** [DSS92, II.1.8.2, Theorem 3, p. 198], `n ≥ 3`. -/
theorem mem_hardyOuterL2_iff (hn : 3 ≤ n) {f : CliffordSphereL2 n} :
    f ∈ hardyOuterL2 n ↔ ∃ g : EuclideanPoint n → EuclideanCliffordAlgebra n,
      CliffordContDiffOn 2 g {y | 1 < euclideanNorm y} ∧
      Set.EqOn (smoothDirac g) 0 {y | 1 < euclideanNorm y} ∧
      Tendsto (cliffordCoordinates g) (cocompact _) (𝓝 0) ∧
      ∃ F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n),
        (∀ r, 1 < r → ∀ ω : unitSphere n, F r ω = cliffordCoordinatesL2 g (r • (ω : 𝔼))) ∧
        Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[>] 1) (𝓝 f) :=
  ⟨exists_monogenic_tendsto_of_mem_hardyOuterL2 hn, fun ⟨_, hg, hD, hlim, F, hF, hf⟩ =>
    mem_hardyOuterL2_of_tendsto hn one_pos le_rfl hg hD hlim F hF hf⟩

end CliffordAnalysis

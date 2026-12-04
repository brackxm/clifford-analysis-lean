/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.SphericalTransformNormal

/-!
# Normal convergence of the Taylor series of the printed transform of an outer function

The proof of [BDS82, 13.11, p. 107] is "analogous to the proof of the preceding Lemma 13.10": for
`g` left monogenic in `ℝ^{m+1} ∖ B̄(0, ρ)` with `lim_{y→∞} g(y) = 0` and Laurent series `g = ∑ₖ Qₖ
g`, the printed transform `s g` has the series `s g(u) = ∑ₖ s(Qₖ g)(u)` ([BDS82, 13.8, p. 106]),
which converges normally in `B(0, 1/ρ)`; the weighted series of the Lemma then converges normally a
fortiori. `AnalyticFunctional/SphericalTransformNormal.lean` treats the weighted series on the
punctured balls. Here the unweighted series converges normally, in the same reading: in coordinates
its terms are bounded on every `0 < |u| ≤ r`, `r < 1/ρ`, by a summable sequence, and its partial
sums converge to `s g` locally uniformly on `0 < |u| < 1/ρ`.

The terms are `((m + 2k + 1)/(1 − m)) (I* I* Bₖ)‾` (`smul_sphericalTransformDirac_smoothInversion`),
with a factor growing linearly in `k`; the `Bₖ` decay geometrically on `|u| ≤ r`: `u = q w` with
`|w| ≤ r'`, `r < r' < 1/ρ`, `q < 1`, and the `Bₖ` are bounded on `|w| ≤ r'`
(`exists_summable_norm_realize_le_of_outer`).
The series of the printed transform is taken through a *given* Laurent series with normally
bounded terms (`hasSum_sphericalTransformDirac_of_hasSum_outer`,
`AnalyticFunctional/SphericalTransformDirac.lean`), so that it and the bound below concern the
same `Bₖ`.

## Main results

* `exists_geometric_norm_realize_le_of_outer` — `|Bₖ(u)| ≤ M qᵏ` on `0 < |u| ≤ r < 1/ρ`, `q < 1`.
* `exists_hasSum_sphericalTransformDirac_outer_normal` — **the series of 13.11 without the
  weights converges normally** [BDS82, 13.11, proof, p. 107].

## Deviations from the source

`u = 0` is excluded, as in `AnalyticFunctional/SphericalTransformNormal.lean`: the printed transform
of the outer terms is taken at `u ≠ 0` only.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- **The inner terms decay geometrically inside the inverted ball**, `n ≥ 2`: for `Bₖ ∈ M⁺(k)`
whose outer terms `I* Bₖ` are bounded on every `|y| ≥ ρ' > ρ` by a summable sequence and
`r < 1/ρ`, there are `M ≥ 0` and `0 ≤ q < 1` with `|Bₖ(u)| ≤ M qᵏ` on `0 < |u| ≤ r`, in
coordinates: `u = q w` with `|w| ≤ r'`, `r < r' < 1/ρ`, and the `Bₖ` are bounded on `|w| ≤ r'`
(`exists_summable_norm_realize_le_of_outer`). -/
theorem exists_geometric_norm_realize_le_of_outer (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ)
    {B : ℕ → CliffordPolynomial n} (hB : ∀ k, B k ∈ homogeneousMonogenicSubmodule n k)
    (hnorm : ∀ ρ', ρ < ρ' → ∃ C : ℕ → ℝ, Summable C ∧ ∀ j (y : EuclideanPoint n),
      ρ' ≤ euclideanNorm y → ‖euclideanCliffordCoordinateEquiv n
        ((euclideanNorm y ^ (n + 2 * j))⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm n) y *
          cliffordPolynomialRealize n (B j) y))‖ ≤ C j)
    {r : ℝ} (hr : r < ρ⁻¹) :
    ∃ M q : ℝ, 0 ≤ M ∧ 0 ≤ q ∧ q < 1 ∧ ∀ (k : ℕ) (u : EuclideanPoint n), u ≠ 0 →
      euclideanNorm u ≤ r →
        ‖euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n (B k) u)‖ ≤
          M * q ^ k := by
  have hρ' : 0 < ρ⁻¹ := inv_pos.2 hρ
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = max r 0 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hsdef ▸ le_max_right _ _
  have hsρ : s < ρ⁻¹ := hsdef ▸ max_lt hr hρ'
  obtain ⟨r', hr'def⟩ : ∃ r' : ℝ, r' = (s + ρ⁻¹) / 2 := ⟨_, rfl⟩
  have hsr' : s < r' := by rw [hr'def]; linarith
  have hr'ρ : r' < ρ⁻¹ := by rw [hr'def]; linarith
  have hr'0 : 0 < r' := hs0.trans_lt hsr'
  obtain ⟨C, hC, hCb⟩ := exists_summable_norm_realize_le_of_outer hn hρ hB hnorm hr'ρ
  have hC0 : ∀ k, 0 ≤ C k := fun k => (norm_nonneg _).trans (hCb k 0 (by
    simp [euclideanNorm, euclideanNormSq, hr'0.le]))
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ∑' k, C k := ⟨_, rfl⟩
  have hM : ∀ k, C k ≤ M := fun k => hMdef ▸ hC.le_tsum k fun j _ => hC0 j
  have hM0 : 0 ≤ M := hMdef ▸ tsum_nonneg hC0
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = s / r' := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := hqdef ▸ div_nonneg hs0 hr'0.le
  have hq1 : q < 1 := hqdef ▸ (div_lt_one hr'0).2 hsr'
  refine ⟨M, q, hM0, hq0, hq1, fun k u hu0 hu => ?_⟩
  have hun : 0 < euclideanNorm u := Real.sqrt_pos.2
    (lt_of_le_of_ne (euclideanNormSq_nonneg u) (euclideanNormSq_ne_zero hu0).symm)
  have hus : euclideanNorm u ≤ s := hu.trans (hsdef ▸ le_max_left _ _)
  have hs : 0 < s := hun.trans_le hus
  have hqp : 0 < q := hqdef ▸ div_pos hs hr'0
  have hw : euclideanNorm (q⁻¹ • u) ≤ r' := by
    rw [euclideanNorm_smul, abs_of_pos (inv_pos.2 hqp), hqdef, inv_div]
    exact (mul_le_mul_of_nonneg_left hus (div_nonneg hr'0.le hs0)).trans_eq
      (div_mul_cancel₀ _ hs.ne')
  have huw : u = q • (q⁻¹ • u) := by rw [smul_smul, mul_inv_cancel₀ hqp.ne', one_smul]
  rw [huw, cliffordPolynomialRealize_smul_of_mem_homogeneous
    ((mem_homogeneousMonogenicSubmodule _).1 (hB k)).1, map_smul, norm_smul,
    Real.norm_of_nonneg (pow_nonneg hq0 k), mul_comm M]
  exact mul_le_mul_of_nonneg_left ((hCb k _ hw).trans (hM k)) (pow_nonneg hq0 k)

/-- **13.11 without the weights, normally** [BDS82, 13.11, proof, p. 107], `n ≥ 3`: for `g`
monogenic on `|y| > ρ` with `lim_{y→∞} g(y) = 0`, with Laurent series `g = ∑ₖ Qₖ g`,
`Qₖ g = I* Bₖ` outer spherical monogenics of order `k`, the terms `s(Qₖ g)(u)` of the series
`s g(u) = ∑ₖ s(Qₖ g)(u)`, `s` the printed transform, are bounded on every `0 < |u| ≤ r`,
`r < 1/ρ`, by a summable sequence, and the partial sums converge to `s g` locally uniformly on
`0 < |u| < 1/ρ`, in coordinates. The terms are `((m + 2k + 1)/(1 − m)) (I* I* Bₖ)‾`, `m = n − 1`,
bounded by `((m + 2k + 1)/(m − 1)) ‖·‾‖ M qᵏ` (`exists_geometric_norm_realize_le_of_outer`). -/
theorem exists_hasSum_sphericalTransformDirac_outer_normal (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hD : Set.EqOn (smoothDirac g) 0 {y | ρ < euclideanNorm y})
    (hlim : Tendsto (cliffordCoordinates g) (Filter.cocompact _) (𝓝 0)) :
    ∃ B : ℕ → CliffordPolynomial n, (∀ k, B k ∈ homogeneousMonogenicSubmodule n k) ∧
      (∀ y, ρ < euclideanNorm y → HasSum (fun k => euclideanCliffordCoordinateEquiv n
        (smoothInversion (cliffordPolynomialRealize n (B k)) y)) (cliffordCoordinates g y)) ∧
      (∀ r, r < ρ⁻¹ → ∃ C : ℕ → ℝ, Summable C ∧ ∀ (k : ℕ) (u : EuclideanPoint n), u ≠ 0 →
        euclideanNorm u ≤ r → ‖cliffordCoordinates
          (sphericalTransformDirac (smoothInversion (cliffordPolynomialRealize n (B k)))) u‖ ≤
            C k) ∧
      (∀ u : EuclideanPoint n, u ≠ 0 → euclideanNorm u < ρ⁻¹ →
        HasSum (fun k : ℕ => cliffordCoordinates
          (sphericalTransformDirac (smoothInversion (cliffordPolynomialRealize n (B k)))) u)
          (cliffordCoordinates (sphericalTransformDirac g) u)) ∧
      TendstoLocallyUniformlyOn (fun N u => ∑ k ∈ Finset.range N, cliffordCoordinates
            (sphericalTransformDirac (smoothInversion (cliffordPolynomialRealize n (B k)))) u)
        (cliffordCoordinates (sphericalTransformDirac g)) atTop
        {u | u ≠ 0 ∧ euclideanNorm u < ρ⁻¹} := by
  obtain ⟨B, hB, hsum, hnorm⟩ := exists_hasSum_outerMonogenic hn hρ hg hD hlim
  have hsum' : ∀ y, ρ < euclideanNorm y → HasSum (fun k => euclideanCliffordCoordinateEquiv n
      (smoothInversion (cliffordPolynomialRealize n (B k)) y)) (cliffordCoordinates g y) :=
    fun y hy => by
      simpa only [smoothInversion_realize_eq ((mem_homogeneousMonogenicSubmodule _).1 (hB _)).1]
        using hsum y hy
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (0 : ℝ) < n - 2 := by linarith
  have hbd : ∀ r, r < ρ⁻¹ → ∃ C : ℕ → ℝ, Summable C ∧ ∀ (k : ℕ) (u : EuclideanPoint n), u ≠ 0 →
      euclideanNorm u ≤ r → ‖cliffordCoordinates
        (sphericalTransformDirac (smoothInversion (cliffordPolynomialRealize n (B k)))) u‖ ≤
          C k := fun r hr => by
    obtain ⟨M, q, hM, hq0, hq1, hMb⟩ :=
      exists_geometric_norm_realize_le_of_outer (by omega) hρ hB hnorm hr
    have hq' : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
    obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = ‖cliffordConjCoord n‖ * M / ((n : ℝ) - 2) := ⟨_, rfl⟩
    refine ⟨fun k => K * ((n : ℝ) * q ^ k + 2 * ((k : ℝ) ^ 1 * q ^ k)),
      (((summable_geometric_of_lt_one hq0 hq1).mul_left _).add
        ((summable_pow_mul_geometric_of_norm_lt_one 1 hq').mul_left 2)).mul_left _,
      fun k u hu0 hu => ?_⟩
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hw : (0 : ℝ) < (n : ℝ) + 2 * k := by linarith
    have h2n : (2 : ℝ) - n ≠ 0 := by linarith
    have heq : cliffordCoordinates
        (sphericalTransformDirac (smoothInversion (cliffordPolynomialRealize n (B k)))) u =
        (((n : ℝ) + 2 * k) / (2 - (n : ℝ))) • cliffordCoordinates
          (sphericalTransform (smoothInversion (cliffordPolynomialRealize n (B k)))) u := by
      rw [cliffordCoordinates_apply, cliffordCoordinates_apply, ← map_smul,
        ← smul_sphericalTransformDirac_smoothInversion hn (hB k) hu0, smul_smul,
        show ((n : ℝ) + 2 * k) / (2 - (n : ℝ)) * ((2 - (n : ℝ)) / ((n : ℝ) + 2 * k)) = 1 by
          field_simp, one_smul]
    have hnorm2 : ‖((n : ℝ) + 2 * k) / (2 - (n : ℝ))‖ = ((n : ℝ) + 2 * k) / ((n : ℝ) - 2) := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hw, abs_of_neg (by linarith), neg_sub]
    rw [heq, norm_smul, hnorm2]
    have hB' : ‖cliffordCoordinates
        (sphericalTransform (smoothInversion (cliffordPolynomialRealize n (B k)))) u‖ ≤
        ‖cliffordConjCoord n‖ * (M * q ^ k) :=
      (norm_cliffordCoordinates_sphericalTransform_smoothInversion_le
        (cliffordPolynomialRealize n (B k)) hu0).trans (mul_le_mul_of_nonneg_left
          (by simpa only [cliffordCoordinates_apply] using hMb k u hu0 hu) (norm_nonneg _))
    calc _ ≤ ((n : ℝ) + 2 * k) / ((n : ℝ) - 2) * (‖cliffordConjCoord n‖ * (M * q ^ k)) :=
          mul_le_mul_of_nonneg_left hB' (div_nonneg hw.le hn2.le)
      _ = K * ((n : ℝ) * q ^ k + 2 * ((k : ℝ) ^ 1 * q ^ k)) := by rw [hKdef]; field_simp
  have hs : ∀ u : EuclideanPoint n, u ≠ 0 → euclideanNorm u < ρ⁻¹ →
      HasSum (fun k : ℕ => cliffordCoordinates
        (sphericalTransformDirac (smoothInversion (cliffordPolynomialRealize n (B k)))) u)
        (cliffordCoordinates (sphericalTransformDirac g) u) := fun u hu0 hu =>
    hasSum_sphericalTransformDirac_of_hasSum_outer hn hρ hg hD hB hsum hnorm hu0 hu
  refine ⟨B, hB, hsum', hbd, hs, tendstoLocallyUniformlyOn_sum_of_hasSum
    (fun u hu => hs u hu.1 hu.2) fun x hx => ?_⟩
  obtain ⟨hx0, hx⟩ := hx
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = (euclideanNorm x + ρ⁻¹) / 2 := ⟨_, rfl⟩
  obtain ⟨C, hC, hCb⟩ := hbd r (by rw [hrdef]; linarith)
  have ho : IsOpen {u : EuclideanPoint n | euclideanNorm u < r} :=
    isOpen_lt continuous_euclideanNorm continuous_const
  refine ⟨{u | u ≠ 0 ∧ euclideanNorm u < ρ⁻¹} ∩ {u | euclideanNorm u < r},
    inter_mem_nhdsWithin _ (ho.mem_nhds (show euclideanNorm x < r by rw [hrdef]; linarith)),
    inter_subset_left, C, hC, fun k u hu => hCb k u hu.1.1 hu.2.le⟩

end CliffordAnalysis
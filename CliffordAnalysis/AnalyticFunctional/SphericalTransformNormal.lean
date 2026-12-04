/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.SphericalTransformAdjoint

/-!
# Normal convergence of the series of the printed spherical transform

[BDS82, 13.10–13.12, pp. 107–108]: the proof of 13.10 says the Laurent series of `s f` converges
normally outside `B̄(0, 1/R)`, so that the weighted series "will a fortiori converge normally";
13.11 is proved "analogously"; 13.12 takes the two Laurent series of `f` normally convergent in
`B(0, R₂)` and outside `B̄(0, R₁)`. `AnalyticFunctional/SphericalTransformDirac.lean` and
`AnalyticFunctional/SphericalTransformAdjoint.lean` prove these series pointwise. Here they converge
normally in the sense of `exists_summable_norm_cliffordTaylorTerm_le`: in coordinates, the terms are
bounded by a summable sequence on every closed set reaching to the boundary from inside — `|u| ≥ r`
for `r > 1/R` (13.10), `0 < |u| ≤ r` for `r < 1/ρ` (13.11), `r₂ ≤ |u| ≤ r₁` for `1/R₂ < r₂`, `r₁ <
1/R₁` (13.12) — and the partial sums converge locally uniformly on the open set.

The weighted terms are the conjugated inversions `(I* Pₖ)‾` and `(I* I* Bₖ)‾ = −B̄ₖ`
(`smul_sphericalTransformDirac_of_mem_homogeneousMonogenic`,
`smul_sphericalTransformDirac_smoothInversion`). The first is bounded by `|E(u)|` times a Taylor
term at `u/|u|² ∈ B̄(0, 1/r)` (`exists_summable_norm_cliffordTaylorTerm_le`); the second by
`|Bₖ(u)|`, which homogeneity carries to the sphere `|z| = r`, where `Bₖ(z) = −E(z) (I* Bₖ)(z/|z|²)` and
`|z/|z|²| = 1/r > ρ` (`exists_summable_norm_realize_le_of_outer`, the bound behind
`exists_hasSum_smul_sphericalTransform_outer`).

## Main results

* `tendstoLocallyUniformlyOn_weighted_sphericalTransformDirac_cliffordTaylorTerm` — **13.10,
  normally** [BDS82, 13.10, p. 107]: for `f` monogenic on an open set containing `B(0, R)`, the
  terms `((m − 1)/(m + 2k − 1)) s(Pₖ f)(u)` are bounded on `|u| ≥ r > 1/R` by a summable sequence,
  and the partial sums converge to `(I* f)‾` locally uniformly on `|u| > 1/R`.
* `exists_hasSum_weighted_sphericalTransformDirac_outer_normal` — **13.11, normally** [BDS82, 13.11,
  p. 107]: for `g` monogenic on `|y| > ρ`, vanishing at infinity, with Laurent terms
  `Qₖ g = I* Bₖ`, the terms `((1 − m)/(m + 2k + 1)) s(Qₖ g)(u)` are bounded on `0 < |u| ≤ r < 1/ρ`
  by a summable sequence, and the partial sums converge to `(I* g)‾` locally uniformly on
  `0 < |u| < 1/ρ`.
* `exists_hasSum_adjoint_sphericalTransformDirac_normal`,
  `exists_hasSum_adjoint_sphericalTransformDirac_annulus_normal` — **the adjoint of 13.12,
  normally** [BDS82, 13.12, Definition, pp. 107–108]: the series of the adjoint `f̃` has terms
  bounded on `r₂ ≤ |u| ≤ r₁` by a summable sequence, `1/R₂ < r₂`, `r₁ < 1/R₁`, and its partial sums
  converge to `(I* f)‾` locally uniformly on `1/R₂ < |u| < 1/R₁`.

## Not covered

The series of 13.11 at `u = 0` (see `AnalyticFunctional/SphericalTransformAdjoint.lean`): the bounds
are on the punctured balls. The series `∑ₖ s Pₖ f` of the proof of 13.10 without the weights is
`AnalyticFunctional/SphericalTransformUnweightedNormal.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The Weierstrass test -/

/-- **The Weierstrass test, locally**: if a series of functions converges pointwise on `s` and
near each point of `s` its terms are bounded by a summable sequence, its partial sums converge
locally uniformly on `s`. -/
theorem tendstoLocallyUniformlyOn_sum_of_hasSum {α V : Type*} [TopologicalSpace α]
    [NormedAddCommGroup V] [CompleteSpace V] {f : ℕ → α → V} {F : α → V} {s : Set α}
    (hs : ∀ x ∈ s, HasSum (fun k => f k x) (F x))
    (hb : ∀ x ∈ s, ∃ t ∈ 𝓝[s] x, t ⊆ s ∧
      ∃ C : ℕ → ℝ, Summable C ∧ ∀ k, ∀ y ∈ t, ‖f k y‖ ≤ C k) :
    TendstoLocallyUniformlyOn (fun N x => ∑ k ∈ Finset.range N, f k x) F atTop s :=
  tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx => by
    obtain ⟨t, ht, hts, C, hC, hCb⟩ := hb x hx
    exact ⟨t, ht, (tendstoUniformlyOn_tsum_nat hC hCb).congr_right fun y hy =>
      (hs y (hts hy)).tsum_eq⟩

/-! ## Bounds on one term -/

/-- `|(I* g)‾(u)| ≤ ‖·‾‖ ‖·‖ |E(u)| |g(u/|u|²)|` in coordinates, the norms of the conjugation and
of the product in coordinates. -/
theorem norm_cliffordCoordinates_sphericalTransform_le
    (g : EuclideanPoint n → EuclideanCliffordAlgebra n) (u : EuclideanPoint n) :
    ‖cliffordCoordinates (sphericalTransform g) u‖ ≤
      ‖cliffordConjCoord n‖ * ‖cliffordMulCoord n‖ * ‖cliffordCoordinates (cauchyKernel n) u‖ *
        ‖cliffordCoordinates g (inversionMap u)‖ := by
  have h : cliffordCoordinates (sphericalTransform g) u = cliffordConjCoord n
      (cliffordMulCoord n (cliffordCoordinates (cauchyKernel n) u)
        (cliffordCoordinates g (inversionMap u))) := by
    simp only [cliffordCoordinates_apply, cliffordMulCoord_apply, cliffordConjCoord_apply,
      sphericalTransform, smoothConj, smoothInversion]
  rw [h]
  refine ((cliffordConjCoord n).le_opNorm _).trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← mul_assoc]
  exact (cliffordMulCoord n).le_opNorm₂ _ _

/-- `|(I* I* B)‾(u)| = |B̄(u)| ≤ ‖·‾‖ |B(u)|` in coordinates, `u ≠ 0`. -/
theorem norm_cliffordCoordinates_sphericalTransform_smoothInversion_le
    (g : EuclideanPoint n → EuclideanCliffordAlgebra n) {u : EuclideanPoint n} (hu : u ≠ 0) :
    ‖cliffordCoordinates (sphericalTransform (smoothInversion g)) u‖ ≤
      ‖cliffordConjCoord n‖ * ‖cliffordCoordinates g u‖ := by
  have h : cliffordCoordinates (sphericalTransform (smoothInversion g)) u =
      -cliffordConjCoord n (cliffordCoordinates g u) := by
    have hinv := smoothInversion_smoothInversion (f := g) hu
    simp only [cliffordCoordinates_apply, cliffordConjCoord_apply, sphericalTransform, smoothConj,
      hinv, map_neg]
  rw [h, norm_neg]
  exact (cliffordConjCoord n).le_opNorm _

/-! ## 13.10, normally -/

/-- **The Laurent series of `(I* f)‾` converges normally outside a ball** [BDS82, 13.10, p. 107],
`n ≥ 2`: for `f` monogenic of class `C²` on an open set containing `B(0, R)` and `r > 1/R`, the
terms `(I* (T_k f/k!))‾(u)`, `T_k f` the Taylor terms at `0`, are bounded on `|u| ≥ r` by a
summable sequence: `|E(u)| ≤ C r^{1−n}` there, and `u/|u|²` lies in `B̄(0, 1/r)`, where the Taylor
terms are (`exists_summable_norm_cliffordTaylorTerm_le`). -/
theorem exists_summable_norm_sphericalTransform_cliffordTaylorTerm_le (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
    (hR : 0 < R) (hB : ball (0 : EuclideanSpace ℝ (Fin n)) R ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    {r : ℝ} (hr : R⁻¹ < r) :
    ∃ C : ℕ → ℝ, Summable C ∧ ∀ (k : ℕ) (u : EuclideanPoint n), r ≤ euclideanNorm u →
      ‖((k.factorial : ℝ))⁻¹ •
        cliffordCoordinates (sphericalTransform (cliffordTaylorTerm f 0 k)) u‖ ≤ C k := by
  have hr0 : 0 < r := (inv_pos.2 hR).trans hr
  obtain ⟨C₀, hC₀, hC₀b⟩ := exists_summable_norm_cliffordTaylorTerm_le hn hΩ hf hD (y₀ := 0) hB
    (ρ := r⁻¹) (by rwa [inv_lt_comm₀ hr0 hR])
  obtain ⟨CE, hCE0, hCE⟩ := exists_norm_cliffordCoordinates_cauchyKernel_le n
  have hc0 : 0 ≤ ‖cliffordConjCoord n‖ * ‖cliffordMulCoord n‖ * (CE * r ^ (1 - (n : ℝ))) :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (cliffordMulCoord n).opNorm_nonneg)
      (mul_nonneg hCE0 (Real.rpow_nonneg hr0.le _))
  refine ⟨fun k => ‖cliffordConjCoord n‖ * ‖cliffordMulCoord n‖ * (CE * r ^ (1 - (n : ℝ))) *
    C₀ k, hC₀.mul_left _, fun k u hu => ?_⟩
  have hu0 : 0 < euclideanNorm u := hr0.trans_le hu
  set x : EuclideanSpace ℝ (Fin n) := (euclideanSpaceEquiv n).symm (inversionMap u)
  have hx : x ∈ closedBall 0 r⁻¹ := by
    rw [mem_closedBall_zero_iff, norm_euclideanSpaceEquiv_symm, euclideanNorm_inversionMap]
    exact inv_anti₀ hr0 hu
  have hb := hC₀b k x hx
  rw [sub_zero] at hb
  have hK : ‖cliffordCoordinates (cauchyKernel n) u‖ ≤ CE * r ^ (1 - (n : ℝ)) := by
    have h1 : (1 : ℝ) - n ≤ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact (hCE u).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr0 hu h1) hCE0)
  have hxe : cliffordCoordinates (((k.factorial : ℝ))⁻¹ • cliffordTaylorTerm f 0 k)
      (inversionMap u) = ((k.factorial : ℝ))⁻¹ •
        cliffordCoordinatesL2 (cliffordTaylorTerm f 0 k) x := by
    simp [x, cliffordCoordinatesL2, cliffordCoordinates_apply]
  rw [cliffordCoordinates_apply, ← map_smul, ← sphericalTransform_smul,
    ← cliffordCoordinates_apply]
  refine (norm_cliffordCoordinates_sphericalTransform_le _ u).trans ?_
  rw [hxe]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hK
    (mul_nonneg (norm_nonneg _) (cliffordMulCoord n).opNorm_nonneg)) hb (norm_nonneg _) hc0

/-- The weighted printed transform of a Taylor term is the conjugated inversion, `u ≠ 0`:
`((m − 1)/(m + 2k − 1)) s(T_k f/k!)(u) = (I* (T_k f/k!))‾(u)`, `m = n − 1`. -/
theorem weighted_sphericalTransformDirac_cliffordTaylorTerm_eq (hn : 3 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω)
    (h0 : (0 : EuclideanPoint n) ∈ Ω) (k : ℕ) {u : EuclideanPoint n} (hu : u ≠ 0) :
    (((n : ℝ) - 2) / ((n : ℝ) - 2 + 2 * k) * ((k.factorial : ℝ))⁻¹) •
        cliffordCoordinates (sphericalTransformDirac (cliffordTaylorTerm f 0 k)) u =
      ((k.factorial : ℝ))⁻¹ •
        cliffordCoordinates (sphericalTransform (cliffordTaylorTerm f 0 k)) u := by
  obtain ⟨Q, hQ, hQeq⟩ := exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm (by omega)
    hΩ hf hD (y₀ := 0) (by rw [map_zero]; exact h0) k
  rw [← hQeq, mul_comm, ← smul_smul, cliffordCoordinates_apply, ← map_smul,
    smul_sphericalTransformDirac_of_mem_homogeneousMonogenic hn hQ hu, cliffordCoordinates_apply]

/-- **13.10 for the printed transform, normally** [BDS82, 13.10, p. 107], `n ≥ 3`: for `f`
monogenic on an open set containing `B(0, R)`, with Taylor terms `Pₖ f = T_k f/k!` at `0`, the terms
`((m − 1)/(m + 2k − 1)) s(Pₖ f)(u)`, `s` the printed transform, `m = n − 1`, are bounded on every
`|u| ≥ r`, `r > 1/R`, by a summable sequence, and the partial sums of the series converge to
`(I* f)‾` (`sphericalTransform`) locally uniformly on `|u| > 1/R`, in coordinates — the source's
"a fortiori converge normally" (`hasSum_weighted_sphericalTransformDirac_cliffordTaylorTerm` for
the pointwise sums, right monogenic and vanishing at infinity). -/
theorem tendstoLocallyUniformlyOn_weighted_sphericalTransformDirac_cliffordTaylorTerm (hn : 3 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf : SmoothMonogenicOnNhd f Ω) {R : ℝ} (hR : 0 < R)
    (hB : ball (0 : EuclideanSpace ℝ (Fin n)) R ⊆ euclideanSpaceEquiv n ⁻¹' Ω) :
    (∀ r, R⁻¹ < r → ∃ C : ℕ → ℝ, Summable C ∧ ∀ (k : ℕ) (u : EuclideanPoint n),
      r ≤ euclideanNorm u → ‖(((n : ℝ) - 2) / ((n : ℝ) - 2 + 2 * k) * ((k.factorial : ℝ))⁻¹) •
        cliffordCoordinates (sphericalTransformDirac (cliffordTaylorTerm f 0 k)) u‖ ≤ C k) ∧
    TendstoLocallyUniformlyOn (fun N u => ∑ k ∈ Finset.range N,
        (((n : ℝ) - 2) / ((n : ℝ) - 2 + 2 * k) * ((k.factorial : ℝ))⁻¹) •
          cliffordCoordinates (sphericalTransformDirac (cliffordTaylorTerm f 0 k)) u)
      (cliffordCoordinates (sphericalTransform f)) atTop {u | R⁻¹ < euclideanNorm u} := by
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 hf
  have hf2 : CliffordContDiffOn 2 f Ω := hs.cliffordContDiffOn 2
  have h0 : (0 : EuclideanPoint n) ∈ Ω := by
    have h := hB (mem_ball_self hR)
    rwa [Set.mem_preimage, map_zero] at h
  have hbd : ∀ r, R⁻¹ < r → ∃ C : ℕ → ℝ, Summable C ∧ ∀ (k : ℕ) (u : EuclideanPoint n),
      r ≤ euclideanNorm u →
      ‖(((n : ℝ) - 2) / ((n : ℝ) - 2 + 2 * k) * ((k.factorial : ℝ))⁻¹) •
        cliffordCoordinates (sphericalTransformDirac (cliffordTaylorTerm f 0 k)) u‖ ≤ C k := by
    intro r hr
    obtain ⟨C, hC, hCb⟩ :=
      exists_summable_norm_sphericalTransform_cliffordTaylorTerm_le (by omega) hΩ hf2 hD hR hB hr
    refine ⟨C, hC, fun k u hu => ?_⟩
    have hu0 : u ≠ 0 := fun h => by
      rw [h, show euclideanNorm (0 : EuclideanPoint n) = 0 by
        simp [euclideanNorm, euclideanNormSq]] at hu
      linarith [inv_pos.2 hR]
    rw [weighted_sphericalTransformDirac_cliffordTaylorTerm_eq hn hΩ hf2 hD h0 k hu0]
    exact hCb k u hu
  refine ⟨hbd, tendstoLocallyUniformlyOn_sum_of_hasSum
    (fun u hu => (hasSum_weighted_sphericalTransformDirac_cliffordTaylorTerm hn hΩ hf hR hB).2.2
      u hu) fun x hx => ?_⟩
  have hx' : R⁻¹ < euclideanNorm x := hx
  set r := (R⁻¹ + euclideanNorm x) / 2
  obtain ⟨C, hC, hCb⟩ := hbd r (by simp only [r]; linarith)
  have ho : IsOpen {u : EuclideanPoint n | r < euclideanNorm u} :=
    isOpen_lt continuous_const continuous_euclideanNorm
  refine ⟨{u | r < euclideanNorm u}, mem_nhdsWithin_of_mem_nhds
    (ho.mem_nhds (show r < euclideanNorm x by simp only [r]; linarith)),
    fun u (hu : r < euclideanNorm u) => show R⁻¹ < euclideanNorm u by
      simp only [r] at hu; linarith, C, hC, fun k u (hu : r < euclideanNorm u) =>
      hCb k u hu.le⟩

/-! ## 13.11, normally -/

/-- **13.11 for the printed transform, normally** [BDS82, 13.11, p. 107], `n ≥ 3`: for `g` monogenic
on `|y| > ρ` with `lim_{y→∞} g(y) = 0`, with Laurent series `g = ∑ₖ Qₖ g`, `Qₖ g = I* Bₖ` outer
spherical monogenics of order `k`, the terms `((1 − m)/(m + 2k + 1)) s(Qₖ g)(u)`, `s` the printed
transform, `m = n − 1`, are bounded on every `0 < |u| ≤ r`, `r < 1/ρ`, by a summable sequence; the
series converges to `(I* g)‾(u)` on `0 < |u| < 1/ρ`, locally uniformly there, and `(I* g)‾`
extends to a function `h` right monogenic on all of `B(0, 1/ρ)`
(`exists_hasSum_weighted_sphericalTransformDirac_outer`). -/
theorem exists_hasSum_weighted_sphericalTransformDirac_outer_normal (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hD : Set.EqOn (smoothDirac g) 0 {y | ρ < euclideanNorm y})
    (hlim : Tendsto (cliffordCoordinates g) (Filter.cocompact _) (𝓝 0)) :
    ∃ B : ℕ → CliffordPolynomial n, (∀ k, B k ∈ homogeneousMonogenicSubmodule n k) ∧
      (∀ y, ρ < euclideanNorm y → HasSum (fun k => euclideanCliffordCoordinateEquiv n
        (smoothInversion (cliffordPolynomialRealize n (B k)) y)) (cliffordCoordinates g y)) ∧
      (∀ r, r < ρ⁻¹ → ∃ C : ℕ → ℝ, Summable C ∧ ∀ (k : ℕ) (u : EuclideanPoint n), u ≠ 0 →
        euclideanNorm u ≤ r → ‖((2 - (n : ℝ)) / ((n : ℝ) + 2 * k)) • cliffordCoordinates
          (sphericalTransformDirac (smoothInversion (cliffordPolynomialRealize n (B k)))) u‖ ≤
            C k) ∧
      (∀ u : EuclideanPoint n, u ≠ 0 → euclideanNorm u < ρ⁻¹ →
        HasSum (fun k : ℕ => ((2 - (n : ℝ)) / ((n : ℝ) + 2 * k)) • cliffordCoordinates
          (sphericalTransformDirac (smoothInversion (cliffordPolynomialRealize n (B k)))) u)
          (cliffordCoordinates (sphericalTransform g) u)) ∧
      TendstoLocallyUniformlyOn (fun N u => ∑ k ∈ Finset.range N,
          ((2 - (n : ℝ)) / ((n : ℝ) + 2 * k)) • cliffordCoordinates
            (sphericalTransformDirac (smoothInversion (cliffordPolynomialRealize n (B k)))) u)
        (cliffordCoordinates (sphericalTransform g)) atTop
        {u | u ≠ 0 ∧ euclideanNorm u < ρ⁻¹} ∧
      ∃ h : EuclideanPoint n → EuclideanCliffordAlgebra n,
        SmoothRightMonogenicOnNhd h {u | euclideanNorm u < ρ⁻¹} ∧
        ∀ u : EuclideanPoint n, u ≠ 0 → euclideanNorm u < ρ⁻¹ → h u = sphericalTransform g u := by
  obtain ⟨B, hB, hsum, hnorm⟩ := exists_hasSum_outerMonogenic hn hρ hg hD hlim
  have hsum' : ∀ y, ρ < euclideanNorm y → HasSum (fun k => euclideanCliffordCoordinateEquiv n
      (smoothInversion (cliffordPolynomialRealize n (B k)) y)) (cliffordCoordinates g y) :=
    fun y hy => by
      simpa only [smoothInversion_realize_eq ((mem_homogeneousMonogenicSubmodule _).1 (hB _)).1]
        using hsum y hy
  have hterm : ∀ (k : ℕ) (u : EuclideanPoint n), u ≠ 0 →
      ((2 - (n : ℝ)) / ((n : ℝ) + 2 * k)) • cliffordCoordinates
        (sphericalTransformDirac (smoothInversion (cliffordPolynomialRealize n (B k)))) u =
      cliffordCoordinates
        (sphericalTransform (smoothInversion (cliffordPolynomialRealize n (B k)))) u :=
    fun k u hu => by
      rw [cliffordCoordinates_apply, ← map_smul,
        smul_sphericalTransformDirac_smoothInversion hn (hB k) hu, cliffordCoordinates_apply]
  have hbd : ∀ r, r < ρ⁻¹ → ∃ C : ℕ → ℝ, Summable C ∧ ∀ (k : ℕ) (u : EuclideanPoint n), u ≠ 0 →
      euclideanNorm u ≤ r → ‖((2 - (n : ℝ)) / ((n : ℝ) + 2 * k)) • cliffordCoordinates
        (sphericalTransformDirac (smoothInversion (cliffordPolynomialRealize n (B k)))) u‖ ≤
          C k := by
    intro r hr
    obtain ⟨C, hC, hCb⟩ := exists_summable_norm_realize_le_of_outer (by omega) hρ hB hnorm hr
    refine ⟨fun k => ‖cliffordConjCoord n‖ * C k, hC.mul_left _, fun k u hu0 hu => ?_⟩
    rw [hterm k u hu0]
    exact (norm_cliffordCoordinates_sphericalTransform_smoothInversion_le _ hu0).trans
      (mul_le_mul_of_nonneg_left (hCb k u hu) (norm_nonneg _))
  have hs : ∀ u : EuclideanPoint n, u ≠ 0 → euclideanNorm u < ρ⁻¹ →
      HasSum (fun k : ℕ => ((2 - (n : ℝ)) / ((n : ℝ) + 2 * k)) • cliffordCoordinates
        (sphericalTransformDirac (smoothInversion (cliffordPolynomialRealize n (B k)))) u)
        (cliffordCoordinates (sphericalTransform g) u) := fun u hu0 hu => by
    simpa only [hterm _ u hu0] using hasSum_sphericalTransform_smoothInversion_of_hasSum hρ hsum'
      hu0 hu
  obtain ⟨_, _, _, h, hh, hhu⟩ := exists_hasSum_weighted_sphericalTransformDirac_outer hn hρ hg hD
    hlim
  refine ⟨B, hB, hsum', hbd, hs, tendstoLocallyUniformlyOn_sum_of_hasSum
    (fun u hu => hs u hu.1 hu.2) fun x hx => ?_, h, hh, fun u hu0 hu => (hhu u hu0 hu).1⟩
  obtain ⟨hx0, hx⟩ := hx
  set r := (euclideanNorm x + ρ⁻¹) / 2
  obtain ⟨C, hC, hCb⟩ := hbd r (by simp only [r]; linarith)
  have ho : IsOpen {u : EuclideanPoint n | euclideanNorm u < r} :=
    isOpen_lt continuous_euclideanNorm continuous_const
  refine ⟨{u | u ≠ 0 ∧ euclideanNorm u < ρ⁻¹} ∩ {u | euclideanNorm u < r},
    inter_mem_nhdsWithin _ (ho.mem_nhds (show euclideanNorm x < r by simp only [r]; linarith)),
    inter_subset_left, C, hC, fun k u hu => hCb k u hu.1.1 hu.2.le⟩

/-! ## The adjoint of 13.12, normally -/

/-- **The adjoint through the printed transform, normally** [BDS82, 13.12, Definition,
pp. 107–108], `n ≥ 3`: for `f₁` monogenic on an open set containing `B(0, R₂)`, with Taylor terms
`Pₖ f₁ = T_k/k!` at `0`, and `f₂` monogenic of class `C²` on `|y| > R₁` and vanishing at infinity,
with Laurent terms `Qₖ f₂ = I* Bₖ`, the terms of the adjoint
`f̃(u) = ∑ₖ [((m − 1)/(m + 2k − 1)) s(Pₖ f₁)(u) + ((1 − m)/(m + 2k + 1)) s(Qₖ f₂)(u)]`,
`s` the printed transform, `m = n − 1`, are bounded on every `r₂ ≤ |u| ≤ r₁`, `1/R₂ < r₂`,
`r₁ < 1/R₁`, by a summable sequence, and the series converges to `(I* (f₁ + f₂))‾`, right monogenic
there, locally uniformly on `1/R₂ < |u| < 1/R₁` (`exists_hasSum_adjoint_sphericalTransformDirac`
for the pointwise sums). -/
theorem exists_hasSum_adjoint_sphericalTransformDirac_normal (hn : 3 ≤ n)
    {f₁ f₂ : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf₁ : SmoothMonogenicOnNhd f₁ Ω) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hB : ball (0 : EuclideanSpace ℝ (Fin n)) R₂ ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    (hf₂ : CliffordContDiffOn 2 f₂ {y | R₁ < euclideanNorm y})
    (hD₂ : Set.EqOn (smoothDirac f₂) 0 {y | R₁ < euclideanNorm y})
    (hlim : Tendsto (cliffordCoordinates f₂) (Filter.cocompact _) (𝓝 0)) :
    ∃ P B : ℕ → CliffordPolynomial n, (∀ k, P k ∈ homogeneousMonogenicSubmodule n k ∧
      B k ∈ homogeneousMonogenicSubmodule n k) ∧
      (∀ k, cliffordPolynomialRealize n (P k) =
        ((k.factorial : ℝ))⁻¹ • cliffordTaylorTerm f₁ 0 k) ∧
      (∀ y, R₁ < euclideanNorm y → HasSum (fun k => euclideanCliffordCoordinateEquiv n
        (smoothInversion (cliffordPolynomialRealize n (B k)) y)) (cliffordCoordinates f₂ y)) ∧
      SmoothRightMonogenicOnNhd (sphericalTransform fun x => f₁ x + f₂ x)
        {u | R₂⁻¹ < euclideanNorm u ∧ euclideanNorm u < R₁⁻¹} ∧
      (∀ r₂ r₁, R₂⁻¹ < r₂ → r₁ < R₁⁻¹ → ∃ C : ℕ → ℝ, Summable C ∧
        ∀ (k : ℕ) (u : EuclideanPoint n), r₂ ≤ euclideanNorm u → euclideanNorm u ≤ r₁ →
          ‖(((n : ℝ) - 2) / ((n : ℝ) - 2 + 2 * k)) •
              cliffordCoordinates (sphericalTransformDirac (cliffordPolynomialRealize n (P k))) u +
            ((2 - (n : ℝ)) / ((n : ℝ) + 2 * k)) • cliffordCoordinates
              (sphericalTransformDirac (smoothInversion (cliffordPolynomialRealize n (B k)))) u‖ ≤
            C k) ∧
      (∀ u : EuclideanPoint n, R₂⁻¹ < euclideanNorm u → euclideanNorm u < R₁⁻¹ →
        HasSum (fun k : ℕ =>
          (((n : ℝ) - 2) / ((n : ℝ) - 2 + 2 * k)) •
              cliffordCoordinates (sphericalTransformDirac (cliffordPolynomialRealize n (P k))) u +
            ((2 - (n : ℝ)) / ((n : ℝ) + 2 * k)) • cliffordCoordinates
              (sphericalTransformDirac (smoothInversion (cliffordPolynomialRealize n (B k)))) u)
          (cliffordCoordinates (sphericalTransform fun x => f₁ x + f₂ x) u)) ∧
      TendstoLocallyUniformlyOn (fun N u => ∑ k ∈ Finset.range N,
          ((((n : ℝ) - 2) / ((n : ℝ) - 2 + 2 * k)) •
              cliffordCoordinates (sphericalTransformDirac (cliffordPolynomialRealize n (P k))) u +
            ((2 - (n : ℝ)) / ((n : ℝ) + 2 * k)) • cliffordCoordinates
              (sphericalTransformDirac (smoothInversion (cliffordPolynomialRealize n (B k)))) u))
        (cliffordCoordinates (sphericalTransform fun x => f₁ x + f₂ x)) atTop
        {u | R₂⁻¹ < euclideanNorm u ∧ euclideanNorm u < R₁⁻¹} := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hs₁, hD₁⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 hf₁
  have hc₁ : CliffordContDiffOn 2 f₁ Ω := hs₁.cliffordContDiffOn 2
  obtain ⟨P, hP, hPr⟩ := exists_homogeneousMonogenic_realize_eq_smul_cliffordTaylorTerm hn2 hΩ hc₁
    hD₁ (hB (mem_ball_self hR₂)) fun k => ((k.factorial : ℝ))⁻¹
  obtain ⟨B, hBm, hBsum, hbd₂, -, -, -⟩ :=
    exists_hasSum_weighted_sphericalTransformDirac_outer_normal hn hR₁ hf₂ hD₂ hlim
  obtain ⟨-, -, -, -, -, hmon, -⟩ :=
    exists_hasSum_adjoint_sphericalTransformDirac hn hΩ hf₁ hR₁ hR₂ hB hf₂ hD₂ hlim
  have hbd : ∀ r₂ r₁, R₂⁻¹ < r₂ → r₁ < R₁⁻¹ → ∃ C : ℕ → ℝ, Summable C ∧
      ∀ (k : ℕ) (u : EuclideanPoint n), r₂ ≤ euclideanNorm u → euclideanNorm u ≤ r₁ →
        ‖(((n : ℝ) - 2) / ((n : ℝ) - 2 + 2 * k)) •
            cliffordCoordinates (sphericalTransformDirac (cliffordPolynomialRealize n (P k))) u +
          ((2 - (n : ℝ)) / ((n : ℝ) + 2 * k)) • cliffordCoordinates
            (sphericalTransformDirac (smoothInversion (cliffordPolynomialRealize n (B k)))) u‖ ≤
          C k := by
    intro r₂ r₁ hr₂ hr₁
    obtain ⟨C₁, hC₁, hC₁b⟩ :=
      exists_summable_norm_sphericalTransform_cliffordTaylorTerm_le hn2 hΩ hc₁ hD₁ hR₂ hB hr₂
    obtain ⟨C₂, hC₂, hC₂b⟩ := hbd₂ r₁ hr₁
    refine ⟨fun k => C₁ k + C₂ k, hC₁.add hC₂, fun k u hu₂ hu₁ => ?_⟩
    have hu0 : u ≠ 0 := fun h => by
      rw [h, show euclideanNorm (0 : EuclideanPoint n) = 0 by
        simp [euclideanNorm, euclideanNormSq]] at hu₂
      linarith [inv_pos.2 hR₂]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hC₂b k u hu0 hu₁))
    rw [weighted_sphericalTransformDirac_realize_eq hn (hP k) (hPr k) hu0]
    exact hC₁b k u hu₂
  have hs := fun u hu₂ hu₁ => hasSum_adjoint_sphericalTransformDirac hn hΩ hc₁ hD₁ hR₁ hR₂ hB hP
    hPr hBm hBsum (u := u) hu₂ hu₁
  refine ⟨P, B, fun k => ⟨hP k, hBm k⟩, hPr, hBsum, hmon, hbd, hs,
    tendstoLocallyUniformlyOn_sum_of_hasSum (fun u hu => hs u hu.1 hu.2) fun x hx => ?_⟩
  obtain ⟨hx₂, hx₁⟩ := hx
  set r₂ := (R₂⁻¹ + euclideanNorm x) / 2
  set r₁ := (euclideanNorm x + R₁⁻¹) / 2
  obtain ⟨C, hC, hCb⟩ := hbd r₂ r₁ (by simp only [r₂]; linarith) (by simp only [r₁]; linarith)
  have ho : IsOpen {u : EuclideanPoint n | r₂ < euclideanNorm u ∧ euclideanNorm u < r₁} :=
    (isOpen_lt continuous_const continuous_euclideanNorm).inter
      (isOpen_lt continuous_euclideanNorm continuous_const)
  refine ⟨{u | r₂ < euclideanNorm u ∧ euclideanNorm u < r₁}, mem_nhdsWithin_of_mem_nhds
    (ho.mem_nhds ⟨show r₂ < euclideanNorm x by simp only [r₂]; linarith,
      show euclideanNorm x < r₁ by simp only [r₁]; linarith⟩), fun u hu => ?_, C, hC,
    fun k u hu => hCb k u hu.1.le hu.2.le⟩
  obtain ⟨hu₂, hu₁⟩ := hu
  simp only [r₂, r₁] at hu₂ hu₁
  exact ⟨by linarith, by linarith⟩

local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **The adjoint of a monogenic function in an annulus, normally** [BDS82, 13.12, Definition,
pp. 107–108], `n + 1 ≥ 3`: for `f` monogenic of class `C¹` in `R₁ < |x| < R₂`, split
`f = f₁ + f₂` into its Laurent parts (`exists_laurent_split`), `Pₖ f₁` the Taylor terms of `f₁` and
`Qₖ f₂ = I* Bₖ` the Laurent terms of `f₂`, the terms of the adjoint
`f̃(u) = ∑ₖ [((m − 1)/(m + 2k − 1)) s(Pₖ f₁)(u) + ((1 − m)/(m + 2k + 1)) s(Qₖ f₂)(u)]`,
`s` the printed transform, `m = n`, are bounded on every `r₂ ≤ |u| ≤ r₁`, `1/R₂ < r₂`,
`r₁ < 1/R₁`, by a summable sequence, and the series converges to `(I* f)‾`, right monogenic there,
locally uniformly on `1/R₂ < |u| < 1/R₁` (`exists_hasSum_adjoint_sphericalTransformDirac_annulus`
for the pointwise sums). -/
theorem exists_hasSum_adjoint_sphericalTransformDirac_annulus_normal (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {R₁ R₂ : ℝ} (h1 : 0 < R₁)
    (h12 : R₁ < R₂) (hf : CliffordContDiffOn 1 f (euclideanAnnulus 0 R₁ R₂))
    (hD : EqOn (smoothDirac f) 0 (euclideanAnnulus 0 R₁ R₂)) :
    ∃ f₁ f₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      EqOn f (fun x => f₁ x + f₂ x) (euclideanAnnulus 0 R₁ R₂) ∧
      ∃ P B : ℕ → CliffordPolynomial (n + 1),
        (∀ k, P k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
          B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
        (∀ k, cliffordPolynomialRealize (n + 1) (P k) =
          ((k.factorial : ℝ))⁻¹ • cliffordTaylorTerm f₁ 0 k) ∧
        (∀ y, R₁ < euclideanNorm y → HasSum (fun k => euclideanCliffordCoordinateEquiv (n + 1)
          (smoothInversion (cliffordPolynomialRealize (n + 1) (B k)) y))
          (cliffordCoordinates f₂ y)) ∧
        SmoothRightMonogenicOnNhd (sphericalTransform f)
          {u | R₂⁻¹ < euclideanNorm u ∧ euclideanNorm u < R₁⁻¹} ∧
        (∀ r₂ r₁, R₂⁻¹ < r₂ → r₁ < R₁⁻¹ → ∃ C : ℕ → ℝ, Summable C ∧
          ∀ (k : ℕ) (u : EuclideanPoint (n + 1)), r₂ ≤ euclideanNorm u → euclideanNorm u ≤ r₁ →
            ‖((((n + 1 : ℕ) : ℝ) - 2) / (((n + 1 : ℕ) : ℝ) - 2 + 2 * k)) • cliffordCoordinates
                (sphericalTransformDirac (cliffordPolynomialRealize (n + 1) (P k))) u +
              ((2 - ((n + 1 : ℕ) : ℝ)) / (((n + 1 : ℕ) : ℝ) + 2 * k)) • cliffordCoordinates
                (sphericalTransformDirac
                  (smoothInversion (cliffordPolynomialRealize (n + 1) (B k)))) u‖ ≤ C k) ∧
        (∀ u : EuclideanPoint (n + 1), R₂⁻¹ < euclideanNorm u → euclideanNorm u < R₁⁻¹ →
          HasSum (fun k : ℕ =>
            ((((n + 1 : ℕ) : ℝ) - 2) / (((n + 1 : ℕ) : ℝ) - 2 + 2 * k)) • cliffordCoordinates
                (sphericalTransformDirac (cliffordPolynomialRealize (n + 1) (P k))) u +
              ((2 - ((n + 1 : ℕ) : ℝ)) / (((n + 1 : ℕ) : ℝ) + 2 * k)) • cliffordCoordinates
                (sphericalTransformDirac
                  (smoothInversion (cliffordPolynomialRealize (n + 1) (B k)))) u)
            (cliffordCoordinates (sphericalTransform f) u)) ∧
        TendstoLocallyUniformlyOn (fun N u => ∑ k ∈ Finset.range N,
            (((((n + 1 : ℕ) : ℝ) - 2) / (((n + 1 : ℕ) : ℝ) - 2 + 2 * k)) • cliffordCoordinates
                (sphericalTransformDirac (cliffordPolynomialRealize (n + 1) (P k))) u +
              ((2 - ((n + 1 : ℕ) : ℝ)) / (((n + 1 : ℕ) : ℝ) + 2 * k)) • cliffordCoordinates
                (sphericalTransformDirac
                  (smoothInversion (cliffordPolynomialRealize (n + 1) (B k)))) u))
          (cliffordCoordinates (sphericalTransform f)) atTop
          {u | R₂⁻¹ < euclideanNorm u ∧ euclideanNorm u < R₁⁻¹} := by
  obtain ⟨f₁, f₂, hm₁, hc₂, hd₂, hlim, heq, hst⟩ :=
    exists_laurent_split_sphericalTransform hn h1 h12 hf hD
  obtain ⟨P, B, hPB, hPr, hBsum, hmon, hbd, hsum, hconv⟩ :=
    exists_hasSum_adjoint_sphericalTransformDirac_normal (by omega)
      (isOpen_ball.preimage (𝔢).symm.continuous) hm₁ h1 (h1.trans h12)
      (fun y hy => by simpa using hy) hc₂ hd₂ hlim
  have hO : IsOpen {u : EuclideanPoint (n + 1) | R₂⁻¹ < euclideanNorm u ∧
      euclideanNorm u < R₁⁻¹} :=
    (isOpen_lt continuous_const continuous_euclideanNorm).inter
      (isOpen_lt continuous_euclideanNorm continuous_const)
  refine ⟨f₁, f₂, heq, P, B, hPB, hPr, hBsum, fun u hu => ?_, hbd, fun u hu₂ hu₁ => ?_,
    hconv.congr_right fun u hu => ?_⟩
  · refine (hmon u hu).congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hu] with v hv
    exact (hst hv).symm
  · rw [cliffordCoordinates_apply, hst ⟨hu₂, hu₁⟩, ← cliffordCoordinates_apply]
    exact hsum u hu₂ hu₁
  · rw [cliffordCoordinates_apply, cliffordCoordinates_apply, hst hu]

end CliffordAnalysis

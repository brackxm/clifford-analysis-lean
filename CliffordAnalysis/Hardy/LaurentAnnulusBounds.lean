/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Hardy.LaurentSplitting
import CliffordAnalysis.Hardy.PuncturedLaurentGrowth

/-!
# Growth of the Laurent coefficients in an annulus

[BDS82, 32.2, (32.1), pp. 265–266; 32.5, p. 268; 32.7, (32.2), pp. 268–269], `n + 1 ≥ 3`.
For `f` monogenic in the annulus `R₁ < |x| < R₂` with Laurent series
`f = ∑ Aₖ + ∑ x Bₖ(x)/|x|^{n+1+2k}` (`exists_hasSum_laurent_open_annulus`), the source's estimate
(32.1): for every `δ > 0` there is `K` with

`‖Aₖ|_S‖ ≤ K (1 + δ)ᵏ/R₂ᵏ`,   `‖(x Bₖ)|_S‖ ≤ K ((1 + δ) R₁)ᵏ`
(`exists_laurent_coeff_le_of_annulus`). The source writes the annulus as `R₂ < |x| < R₁`, the
series as `∑ |x|ᵏ Pₖf(ω) + ∑ |x|^{−(k+m)} Qₖf(ω)`, so `Pₖf = Aₖ|_S` and `Qₖf = (x Bₖ)|_S`.

If `f` is moreover the restriction of a function monogenic in a larger annulus
`R₁' < |x| < R₂'`, `R₁' < R₁`, `R₂ < R₂'` — a member of the source's `M̄_(r)` of 32.5, the
inductive limit over the annuli `R₁ − ε < |x| < R₂ + ε` — then there are `0 < η < 1` and `K` with

`‖Aₖ|_S‖ ≤ K (1 − η)ᵏ/R₂ᵏ`,   `‖(x Bₖ)|_S‖ ≤ K ((1 − η) R₁)ᵏ`
(`exists_laurent_coeff_le_of_extension`), the estimates (32.2) by which the Proposition of 32.7
characterizes the sequence space `S̄_(r)` of `M̄_(r)`. Conversely, coefficients with these estimates
give a function in `M̄_(r)`: the series `∑ Aₖ` is monogenic in `B(0, R₂/t)` and the series
`∑ x Bₖ(x)/|x|^{n+1+2k}` in `|x| > t R₁`, `t = 1 − η/2`
(`exists_laurent_parts_of_laurent_coeff_le`), so a function with this Laurent series in
`R₁ < |x| < R₂` is there the sum of two functions monogenic in a larger annulus
(`exists_extension_of_laurent_coeff_le`).

## The argument

The Cauchy-type bounds of `Hardy/LaurentAnnulus.lean` (`laurent_coeff_norm_le`),
`‖Aₖ|_S‖ ≤ r₂⁻ᵏ c M₂` and `‖(x Bₖ)|_S‖ ≤ r₁^{n+k} c M₁` for `M_i` bounds of `f` on the spheres
`|x| = r_i` of a closed annulus inside, are used at `r₁ = a R₁`, `r₂ = R₂/b` with
`1 < a, b ≤ 1 + δ`; the bounds `M_i` exist by compactness of the spheres
(`exists_norm_le_on_sphere`). For the extension, the coefficients of the larger function agree
with those of `f` (`laurent_coeff_unique` on a sphere inside), and `δ` with `(1 + δ) q = 1 − η`,
`q = max(R₂/R₂', R₁'/R₁) < 1 − η`, turns the first bounds into the second. Conversely the terms
are bounded by homogeneity and the sup constant `√(dim H_k/σ) = O((1 + δ)ᵏ)`
(`exists_sphericalHarmonicSupConst_le`, `(1 + δ)(1 − η) = t`), the series converge locally
uniformly as geometric series, and their sums are monogenic by 11.3.6
(`monogenic_and_taylor_of_tendstoLocallyUniformlyOn`) and Weierstrass' theorem for series of the
inverted terms (`smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum`), as in
`Hardy/LaurentSplitting.lean`.

## Deviations

The coefficients are measured by their `L²` norms on the unit sphere (as in
`Hardy/PuncturedLaurentGrowth.lean`), the source by sup norms; the two differ by at most the factor
`√(dim H_k/σ)`, polynomial in `k`. The source's topologies and the sequence spaces `S_(r)`, `S̄_(r)`
are not formalized: a sequence is a family `(Aₖ, Bₖ)` of homogeneous monogenic polynomials, its
surface spherical monogenics being `Aₖ|_S` and `(x Bₖ)|_S`.

See the reference key in `references.md`.
-/

noncomputable section

open Filter Topology Metric Set

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-- A function continuous on a set containing the sphere of radius `r` is bounded on it. -/
theorem exists_norm_le_on_sphere {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {Ω : Set (EuclideanPoint (n + 1))} (hf : ContinuousOn (cliffordCoordinates f) Ω) (r : ℝ)
    (hmem : ∀ ω : unitSphere (n + 1), r • 𝔢 ω ∈ Ω) :
    ∃ M, 0 ≤ M ∧ ∀ ω : unitSphere (n + 1), ‖cliffordCoordinates f (r • 𝔢 ω)‖ ≤ M := by
  have : CompactSpace (unitSphere (n + 1)) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have hc : Continuous fun ω : unitSphere (n + 1) => cliffordCoordinates f (r • 𝔢 ω) :=
    hf.comp_continuous (((𝔢).continuous.comp continuous_subtype_val).const_smul r) hmem
  obtain ⟨M, hM⟩ := (isCompact_range hc).isBounded.exists_norm_le
  exact ⟨max M 0, le_max_right _ _, fun ω => (hM _ ⟨ω, rfl⟩).trans (le_max_left _ _)⟩

/-- The point `ρω` lies in the annulus `R₁ < |x| < R₂` when `R₁ < ρ < R₂`. -/
theorem smul_euclideanSpaceEquiv_mem_euclideanAnnulus {R₁ R₂ ρ : ℝ} (hρ : ρ ∈ Ioo R₁ R₂)
    (h1 : 0 ≤ R₁) (ω : unitSphere (n + 1)) :
    ρ • 𝔢 ω ∈ euclideanAnnulus (0 : EuclideanPoint (n + 1)) R₁ R₂ := by
  show R₁ < euclideanNorm (ρ • 𝔢 ω - 0) ∧ euclideanNorm (ρ • 𝔢 ω - 0) < R₂
  rw [sub_zero, euclideanNorm_smul_euclideanSpaceEquiv (h1.trans hρ.1.le)]
  exact hρ

/-- **The Laurent coefficients in an annulus** [BDS82, 32.2, (32.1), pp. 265–266], `n + 1 ≥ 3`:
for `f` monogenic of class `C¹` in `R₁ < |x| < R₂` with Laurent series
`∑ Aₖ + ∑ x Bₖ(x)/|x|^{n+1+2k}` there, for every `δ > 0` there is `K` with
`‖Aₖ|_S‖ ≤ K (1 + δ)ᵏ/R₂ᵏ` and `‖(x Bₖ)|_S‖ ≤ K ((1 + δ) R₁)ᵏ`: the Cauchy-type bounds on the
spheres of radius `a R₁` and `R₂/b`, `1 < a, b ≤ 1 + δ`. -/
theorem exists_laurent_coeff_le_of_annulus (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {R₁ R₂ : ℝ} (h1 : 0 < R₁)
    (h12 : R₁ < R₂) (hf : CliffordContDiffOn 1 f (euclideanAnnulus 0 R₁ R₂))
    (hD : EqOn (smoothDirac f) 0 (euclideanAnnulus 0 R₁ R₂))
    {A B : ℕ → CliffordPolynomial (n + 1)}
    (hAB : ∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hC : ∀ ρ ∈ Ioo R₁ R₂, ∃ C : ℕ → ℝ, Summable C ∧ ∀ k (ω : unitSphere (n + 1)),
      ‖𝔈 (cliffordPolynomialRealize (n + 1) (A k) (ρ • 𝔢 ω))‖ ≤ C k ∧
      ‖𝔈 ((euclideanNorm (ρ • 𝔢 ω) ^ (n + 1 + 2 * k))⁻¹ •
        (ι (ρ • 𝔢 ω) * cliffordPolynomialRealize (n + 1) (B k) (ρ • 𝔢 ω)))‖ ≤ C k)
    (hsum : ∀ x ∈ euclideanAnnulus 0 R₁ R₂, ∃ a b,
      HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x)) a ∧
      HasSum (fun k => 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
        (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) b ∧
      a + b = cliffordCoordinates f x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K, ∀ k, ‖sphereRestrictL2 (n + 1) (A k)‖ ≤ K * (1 + δ) ^ k / R₂ ^ k ∧
      ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖ ≤ K * ((1 + δ) * R₁) ^ k := by
  have h2 : 0 < R₂ := h1.trans h12
  set m₁ := (2 * R₁ + R₂) / 3
  set m₂ := (R₁ + 2 * R₂) / 3
  set a := min (1 + δ) (m₁ / R₁)
  set b := min (1 + δ) (R₂ / m₂)
  have hm₂ : 0 < m₂ := by simp only [m₂]; linarith
  have ha1 : 1 < a := lt_min (by linarith) (by rw [one_lt_div h1]; simp only [m₁]; linarith)
  have hb1 : 1 < b := lt_min (by linarith) (by rw [one_lt_div hm₂]; simp only [m₂]; linarith)
  have hab : a ≤ 1 + δ := min_le_left _ _
  have hbb : b ≤ 1 + δ := min_le_left _ _
  set r₁ := R₁ * a
  set r₂ := R₂ / b
  have hb0 : 0 < b := one_pos.trans hb1
  have hr₁ : R₁ < r₁ := by simp only [r₁]; nlinarith
  have hr₁m : r₁ ≤ m₁ := by
    simp only [r₁]
    calc R₁ * a ≤ R₁ * (m₁ / R₁) := mul_le_mul_of_nonneg_left (min_le_right _ _) h1.le
      _ = m₁ := by field_simp [h1.ne']
  have hr₂ : r₂ < R₂ := by simp only [r₂]; rw [div_lt_iff₀ hb0]; nlinarith
  have hr₂m : m₂ ≤ r₂ := by
    simp only [r₂]
    rw [le_div_iff₀ hb0]
    calc m₂ * b ≤ m₂ * (R₂ / m₂) := mul_le_mul_of_nonneg_left (min_le_right _ _) hm₂.le
      _ = R₂ := by field_simp [hm₂.ne']
  have hr₁r₂ : r₁ < r₂ := by
    have : m₁ < m₂ := by simp only [m₁, m₂]; linarith
    linarith
  have hr₁0 : 0 < r₁ := h1.trans hr₁
  have hcont : ContinuousOn (cliffordCoordinates f) (euclideanAnnulus 0 R₁ R₂) :=
    ContDiffOn.continuousOn hf
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_norm_le_on_sphere hcont r₁
    (smul_euclideanSpaceEquiv_mem_euclideanAnnulus ⟨hr₁, hr₁r₂.trans hr₂⟩ h1.le)
  obtain ⟨M₂, hM₂0, hM₂⟩ := exists_norm_le_on_sphere hcont r₂
    (smul_euclideanSpaceEquiv_mem_euclideanAnnulus ⟨hr₁.trans hr₁r₂, hr₂⟩ h1.le)
  set ρ := (r₁ + r₂) / 2
  have hρ : ρ ∈ Ioo R₁ R₂ := ⟨by simp only [ρ]; linarith, by simp only [ρ]; linarith⟩
  obtain ⟨C, hCs, hCb⟩ := hC ρ hρ
  have hsub : euclideanClosedAnnulus (0 : EuclideanPoint (n + 1)) r₁ r₂ ⊆
      euclideanAnnulus 0 R₁ R₂ := fun x hx => ⟨hr₁.trans_le hx.1, hx.2.trans_lt hr₂⟩
  have hsumρ : ∀ ω : unitSphere (n + 1), HasSum (fun k => laurentTerm (A k) (B k) k (ρ • 𝔢 ω))
      (cliffordCoordinates f (ρ • 𝔢 ω)) := fun ω => by
    obtain ⟨a', b', ha', hb', hab'⟩ :=
      hsum _ (smul_euclideanSpaceEquiv_mem_euclideanAnnulus hρ h1.le ω)
    rw [← hab']
    exact ha'.add hb'
  have hbd := laurent_coeff_norm_le hn (isOpen_euclideanAnnulus 0 R₁ R₂) hf hD hAB hr₁0 hr₁r₂
    hsub hCs hCb hsumρ hM₁0 hM₂0 hM₁ hM₂
  set c := ‖sphereContinuousL2 (n + 1)‖
  have hc0 : 0 ≤ c := norm_nonneg (sphereContinuousL2 (n + 1))
  refine ⟨max (c * M₂) (r₁ ^ n * (c * M₁)), fun k => ⟨(hbd k).1.trans ?_, (hbd k).2.trans ?_⟩⟩
  · have e : r₂⁻¹ ^ k = b ^ k / R₂ ^ k := by
      simp only [r₂]; rw [inv_div, div_pow]
    rw [e, mul_comm, mul_div_assoc]
    exact mul_le_mul (le_max_left _ _) (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hb0.le hbb k) (pow_nonneg h2.le k))
      (div_nonneg (pow_nonneg hb0.le k) (pow_nonneg h2.le k))
      ((mul_nonneg hc0 hM₂0).trans (le_max_left _ _))
  · have e : r₁ ^ (n + k) * (c * M₁) = r₁ ^ n * (c * M₁) * (a * R₁) ^ k := by
      simp only [r₁]; ring
    rw [e]
    have haR : 0 ≤ a * R₁ := (mul_pos (one_pos.trans ha1) h1).le
    exact mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ haR
      (mul_le_mul_of_nonneg_right hab h1.le) k) (pow_nonneg haR k)
      ((mul_nonneg (pow_nonneg hr₁0.le n) (mul_nonneg hc0 hM₁0)).trans (le_max_right _ _))

/-- **The Laurent coefficients of a function monogenic near a closed annulus** [BDS82, 32.7,
Proposition, (32.2), pp. 268–269, from the function to its sequence; 32.5, p. 268], `n + 1 ≥ 3`:
if `f` has the Laurent series `∑ Aₖ + ∑ x Bₖ(x)/|x|^{n+1+2k}` in `R₁ < |x| < R₂` and agrees there
with a function `g` monogenic of class `C¹` in a larger annulus `R₁' < |x| < R₂'`, then there are
`0 < η < 1` and `K` with `‖Aₖ|_S‖ ≤ K (1 − η)ᵏ/R₂ᵏ` and `‖(x Bₖ)|_S‖ ≤ K ((1 − η) R₁)ᵏ`. -/
theorem exists_laurent_coeff_le_of_extension (hn : 2 ≤ n)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {R₁' R₁ R₂ R₂' : ℝ}
    (h1' : 0 < R₁') (h11 : R₁' < R₁) (h12 : R₁ < R₂) (h22 : R₂ < R₂')
    (hg : CliffordContDiffOn 1 g (euclideanAnnulus 0 R₁' R₂'))
    (hDg : EqOn (smoothDirac g) 0 (euclideanAnnulus 0 R₁' R₂'))
    (hfg : EqOn f g (euclideanAnnulus 0 R₁ R₂))
    {A B : ℕ → CliffordPolynomial (n + 1)}
    (hAB : ∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hC : ∀ ρ ∈ Ioo R₁ R₂, ∃ C : ℕ → ℝ, Summable C ∧ ∀ k (ω : unitSphere (n + 1)),
      ‖𝔈 (cliffordPolynomialRealize (n + 1) (A k) (ρ • 𝔢 ω))‖ ≤ C k ∧
      ‖𝔈 ((euclideanNorm (ρ • 𝔢 ω) ^ (n + 1 + 2 * k))⁻¹ •
        (ι (ρ • 𝔢 ω) * cliffordPolynomialRealize (n + 1) (B k) (ρ • 𝔢 ω)))‖ ≤ C k)
    (hsum : ∀ x ∈ euclideanAnnulus 0 R₁ R₂, ∃ a b,
      HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x)) a ∧
      HasSum (fun k => 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
        (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) b ∧
      a + b = cliffordCoordinates f x) :
    ∃ η K, 0 < η ∧ η < 1 ∧ ∀ k, ‖sphereRestrictL2 (n + 1) (A k)‖ ≤ K * (1 - η) ^ k / R₂ ^ k ∧
      ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖ ≤ K * ((1 - η) * R₁) ^ k := by
  have h1 : 0 < R₁ := h1'.trans h11
  have h2 : 0 < R₂ := h1.trans h12
  have h2' : 0 < R₂' := h2.trans h22
  obtain ⟨A', B', hAB', hC', hsum'⟩ :=
    exists_hasSum_laurent_open_annulus hn h1' ((h11.trans h12).trans h22) hg hDg
  -- the coefficients of `g` are those of `f`
  set ρ := (R₁ + R₂) / 2
  have hρ : ρ ∈ Ioo R₁ R₂ := ⟨by simp only [ρ]; linarith, by simp only [ρ]; linarith⟩
  have hρ' : ρ ∈ Ioo R₁' R₂' := ⟨h11.trans hρ.1, hρ.2.trans h22⟩
  obtain ⟨C, hCs, hCb⟩ := hC ρ hρ
  obtain ⟨C', hCs', hCb'⟩ := hC' ρ hρ'
  have hsame := laurent_coeff_unique (fun k => (hAB' k).1) (fun k => (hAB' k).2)
    (fun k => (hAB k).1) (fun k => (hAB k).2) (h1.trans hρ.1) hCs' hCs hCb' hCb
    (F := fun ω => cliffordCoordinates f (ρ • 𝔢 ω))
    (fun ω => by
      have hx := smul_euclideanSpaceEquiv_mem_euclideanAnnulus hρ h1.le ω
      obtain ⟨a', b', ha', hb', hab'⟩ :=
        hsum' _ (smul_euclideanSpaceEquiv_mem_euclideanAnnulus hρ' h1'.le ω)
      have hfx : cliffordCoordinates f (ρ • 𝔢 ω) = cliffordCoordinates g (ρ • 𝔢 ω) := by
        rw [cliffordCoordinates_apply, cliffordCoordinates_apply, hfg hx]
      rw [hfx, ← hab']
      exact ha'.add hb')
    (fun ω => by
      obtain ⟨a', b', ha', hb', hab'⟩ :=
        hsum _ (smul_euclideanSpaceEquiv_mem_euclideanAnnulus hρ h1.le ω)
      rw [← hab']
      exact ha'.add hb')
  -- the choice of `η` and `δ`
  set q := max (R₂ / R₂') (R₁' / R₁)
  have hq0 : 0 < q := lt_max_of_lt_left (div_pos h2 h2')
  have hq1 : q < 1 := max_lt ((div_lt_one h2').2 h22) ((div_lt_one h1).2 h11)
  set η := (1 - q) / 2
  have hη : 0 < η := by simp only [η]; linarith
  have hη1 : η < 1 := by simp only [η]; linarith
  have hqη : q < 1 - η := by simp only [η]; linarith
  set δ := (1 - η) / q - 1
  have hδ : 0 < δ := by
    simp only [δ]; rw [sub_pos, one_lt_div hq0]; exact hqη
  have h1δ : 1 + δ = (1 - η) / q := by simp only [δ]; ring
  obtain ⟨K, hK⟩ := exists_laurent_coeff_le_of_annulus hn h1' ((h11.trans h12).trans h22) hg hDg
    hAB' hC' hsum' hδ
  have hK0 : 0 ≤ K := by
    have h := (hK 0).1
    simp only [pow_zero, div_one, mul_one] at h
    exact (norm_nonneg _).trans h
  have hqR₂ : R₂ ≤ q * R₂' := by
    rw [← div_le_iff₀ h2']; exact le_max_left _ _
  have hqR₁ : R₁' ≤ q * R₁ := by
    rw [← div_le_iff₀ h1]; exact le_max_right _ _
  refine ⟨η, K, hη, hη1, fun k => ?_⟩
  rw [← (hsame k).1, ← (hsame k).2]
  refine ⟨(hK k).1.trans ?_, (hK k).2.trans ?_⟩
  · rw [mul_div_assoc, mul_div_assoc, ← div_pow, ← div_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_pos (by linarith) h2').le ?_ k) hK0
    rw [h1δ, div_div, div_le_div_iff₀ (mul_pos hq0 h2') h2]
    exact mul_le_mul_of_nonneg_left hqR₂ (by linarith)
  · refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos (by linarith) h1').le ?_ k) hK0
    rw [h1δ, div_mul_eq_mul_div, div_le_iff₀ hq0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [mul_comm q R₁]) (by linarith)

/-- **The Laurent parts from coefficients with the estimates (32.2)** [BDS82, 32.7, Proposition,
(32.2), pp. 268–269, from the sequence to the function], `n + 1 ≥ 3`: if `0 < η < 1`,
`‖Aₖ|_S‖ ≤ K (1 − η)ᵏ/R₂ᵏ` and `‖(x Bₖ)|_S‖ ≤ K ((1 − η) R₁)ᵏ`, then with `t = 1 − η/2` the series
`∑ Aₖ` converges in `B(0, R₂/t)` to a monogenic `f₁`, and the series `∑ x Bₖ(x)/|x|^{n+1+2k}`
converges in `|x| > t R₁` to a monogenic `f₂`: the terms are bounded by homogeneity and the sup
constant `√(dim H_k/σ) = O((1 + δ)ᵏ)`, `(1 + δ)(1 − η) = t`, and Weierstrass' theorem. -/
theorem exists_laurent_parts_of_laurent_coeff_le (hn : 2 ≤ n)
    {A B : ℕ → CliffordPolynomial (n + 1)}
    (hAB : ∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    {R₁ R₂ η K : ℝ} (h1 : 0 < R₁) (h2 : 0 < R₂) (hη : 0 < η) (hη1 : η < 1)
    (hK : ∀ k, ‖sphereRestrictL2 (n + 1) (A k)‖ ≤ K * (1 - η) ^ k / R₂ ^ k ∧
      ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖ ≤ K * ((1 - η) * R₁) ^ k) :
    ∃ f₁ f₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (CliffordContDiffOn 2 f₁ ((𝔢).symm ⁻¹' ball 0 (R₂ / (1 - η / 2))) ∧
        EqOn (smoothDirac f₁) 0 ((𝔢).symm ⁻¹' ball 0 (R₂ / (1 - η / 2)))) ∧
      (CliffordContDiffOn 2 f₂ {y | (1 - η / 2) * R₁ < euclideanNorm y} ∧
        EqOn (smoothDirac f₂) 0 {y | (1 - η / 2) * R₁ < euclideanNorm y}) ∧
      (∀ x, euclideanNorm x < R₂ / (1 - η / 2) →
        HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x)) (𝔈 (f₁ x))) ∧
      ∀ x, (1 - η / 2) * R₁ < euclideanNorm x →
        HasSum (fun k => 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
          (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) (𝔈 (f₂ x)) := by
  set t := 1 - η / 2
  have ht0 : 0 < t := by simp only [t]; linarith
  have hηt : 1 - η < t := by simp only [t]; linarith
  have hη0 : 0 < 1 - η := by linarith
  set δ := t / (1 - η) - 1
  have hδ : 0 < δ := by simp only [δ]; rw [sub_pos, one_lt_div hη0]; exact hηt
  have htδ : (1 + δ) * (1 - η) = t := by
    have hne : (1 - η) ≠ 0 := hη0.ne'
    simp only [δ]
    field_simp
    ring
  obtain ⟨S, hS0, hS⟩ := exists_sphericalHarmonicSupConst_le (n := n) hδ
  have hK0 : 0 ≤ K := by
    have h := (hK 0).1
    simp only [pow_zero, div_one, mul_one] at h
    exact (norm_nonneg _).trans h
  have hAh : ∀ k, A k ∈ homogeneousCliffordSubmodule (n + 1) k := fun k =>
    ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).1).1
  have hBh : ∀ k, B k ∈ homogeneousCliffordSubmodule (n + 1) k := fun k =>
    ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).2).1
  -- the terms on the sphere of radius `ρ`
  have hAρ : ∀ k {ρ : ℝ}, 0 ≤ ρ → ∀ ω : unitSphere (n + 1),
      ‖𝔈 (cliffordPolynomialRealize (n + 1) (A k) (ρ • 𝔢 ω))‖ ≤ S * K * (ρ * t / R₂) ^ k := by
    intro k ρ hρ ω
    refine (norm_realize_smul_le (hAB k).1 hρ ω).trans ?_
    calc ρ ^ k * (sphericalHarmonicSupConst (n + 1) k * ‖sphereRestrictL2 (n + 1) (A k)‖)
        ≤ ρ ^ k * ((S * (1 + δ) ^ k) * (K * (1 - η) ^ k / R₂ ^ k)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (hS k).1 (hK k).1 (norm_nonneg _)
            (mul_nonneg hS0 (pow_nonneg (by linarith) k))) (pow_nonneg hρ k)
      _ = S * K * (ρ * t / R₂) ^ k := by
          rw [← htδ]; simp only [div_pow, mul_pow]; ring
  have hBρ : ∀ k {ρ : ℝ}, 0 < ρ → ∀ ω : unitSphere (n + 1),
      ‖𝔈 ((euclideanNorm (ρ • 𝔢 ω) ^ (n + 1 + 2 * k))⁻¹ •
        (ι (ρ • 𝔢 ω) * cliffordPolynomialRealize (n + 1) (B k) (ρ • 𝔢 ω)))‖ ≤
        S * K * (ρ ^ n)⁻¹ * (t * R₁ / ρ) ^ k := by
    intro k ρ hρ ω
    refine (norm_outerTerm_le (hAB k).2 hρ ω).trans ?_
    calc (ρ ^ (n + k))⁻¹ * (sphericalHarmonicSupConst (n + 1) (k + 1) *
          ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖)
        ≤ (ρ ^ (n + k))⁻¹ * ((S * (1 + δ) ^ k) * (K * ((1 - η) * R₁) ^ k)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (hS k).2 (hK k).2 (norm_nonneg _)
            (mul_nonneg hS0 (pow_nonneg (by linarith) k))) (inv_nonneg.2 (pow_nonneg hρ.le _))
      _ = S * K * (ρ ^ n)⁻¹ * (t * R₁ / ρ) ^ k := by
          rw [← htδ]; simp only [div_pow, mul_pow, pow_add]; ring
  have hgeom : ∀ {q : ℝ}, 0 ≤ q → q < 1 → ∀ c : ℝ, Summable fun k : ℕ => c * q ^ k :=
    fun hq0 hq1 c => (summable_geometric_of_lt_one hq0 hq1).mul_left c
  set R₂' := R₂ / t
  set R₁' := t * R₁
  have hR₁' : 0 < R₁' := mul_pos ht0 h1
  -- the inner part
  have hin : ∀ r, 0 ≤ r → ∀ k, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r,
      ‖cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) (A k)) y‖ ≤
        S * K * (r * t / R₂) ^ k := by
    intro r hr k y hy
    obtain ⟨ω, hω⟩ := exists_norm_realize_le (hAh k) hr (mem_closedBall_zero_iff.1 hy)
    rw [cliffordCoordinatesL2, cliffordCoordinates_apply]
    exact hω.trans (hAρ k hr ω)
  have hratio : ∀ {r : ℝ}, 0 ≤ r → r < R₂' → 0 ≤ r * t / R₂ ∧ r * t / R₂ < 1 := by
    intro r hr hrR
    refine ⟨div_nonneg (mul_nonneg hr ht0.le) h2.le, (div_lt_one h2).2 ?_⟩
    simp only [R₂'] at hrR
    rwa [lt_div_iff₀ ht0] at hrR
  obtain ⟨f₁, hf₁⟩ : ∃ f₁ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      f₁ = fun x => (𝔈).symm (∑' k, cliffordCoordinatesL2
        (cliffordPolynomialRealize (n + 1) (A k)) ((𝔢).symm x)) := ⟨_, rfl⟩
  have hf₁L2 : cliffordCoordinatesL2 f₁ = fun x => ∑' k,
      cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) (A k)) x := by
    funext x
    rw [hf₁]
    simp [cliffordCoordinatesL2, cliffordCoordinates]
  have hR₂' : 0 < R₂' := div_pos h2 ht0
  have hconv₁ : TendstoLocallyUniformlyOn (fun N x => ∑ k ∈ Finset.range N,
      cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) (A k)) x)
      (cliffordCoordinatesL2 f₁) atTop (ball 0 R₂') := by
    rw [hf₁L2]
    refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx => ?_
    have hxR : ‖x‖ < R₂' := by simpa using hx
    set r := (‖x‖ + R₂') / 2
    have hr0 : 0 ≤ r := by simp only [r]; linarith [norm_nonneg x]
    obtain ⟨hq0, hq1⟩ := hratio hr0 (show r < R₂' by simp only [r]; linarith)
    refine ⟨closedBall 0 r, mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (isOpen_ball.mem_nhds (by
        rw [mem_ball, dist_zero_right]; simp only [r]; linarith)) ball_subset_closedBall),
      tendstoUniformlyOn_tsum_nat (hgeom hq0 hq1 (S * K)) fun k y hy => hin r hr0 k y hy⟩
  obtain ⟨hmono₁, -⟩ := monogenic_and_taylor_of_tendstoLocallyUniformlyOn (by omega : 2 ≤ n + 1)
    (fun k => (hAB k).1) hR₂' hconv₁
  -- the outer part
  have hΩ₂ : IsOpen {y : EuclideanPoint (n + 1) | R₁' < euclideanNorm y} :=
    isOpen_lt continuous_const continuous_euclideanNorm
  obtain ⟨G, hG⟩ : ∃ G : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      G = fun k x => (euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
        (ι x * cliffordPolynomialRealize (n + 1) (B k) x) := ⟨_, rfl⟩
  have hGm : ∀ k, CliffordContDiffOn 2 (G k) {y | R₁' < euclideanNorm y} ∧
      EqOn (smoothDirac (G k)) 0 {y | R₁' < euclideanNorm y} := fun k => by
    have hGk : G k = smoothInversion (cliffordPolynomialRealize (n + 1) (B k)) := by
      funext x
      rw [hG]
      exact outerTerm_eq_smoothInversion (hBh k) x
    have hmon := (polynomialMonogenic_realize_smoothMonogenic
      ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).2).2).smoothInversion
    have hmon' : SmoothMonogenicOnNhd (G k) {y | R₁' < euclideanNorm y} := fun y hy => by
      rw [hGk]
      refine hmon y fun h0 => ?_
      rw [Set.mem_singleton_iff.mp h0] at hy
      simp [euclideanNorm, euclideanNormSq] at hy
      linarith
    obtain ⟨hs, hd⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ₂).1 hmon'
    exact ⟨hs.cliffordContDiffOn 2, hd⟩
  have hout : ∀ ρ, 0 < ρ → ∀ k, ∀ y : EuclideanSpace ℝ (Fin (n + 1)), ρ ≤ ‖y‖ →
      ‖cliffordCoordinatesL2 (G k) y‖ ≤
        (ρ / ‖y‖) ^ n * (S * K * (ρ ^ n)⁻¹ * (R₁' / ρ) ^ k) := by
    intro ρ hρ k y hy
    obtain ⟨ω, hω⟩ := exists_norm_outerTerm_le (hBh k) hρ hy
    rw [cliffordCoordinatesL2, cliffordCoordinates_apply, hG]
    exact hω.trans (mul_le_mul_of_nonneg_left (hBρ k hρ ω)
      (pow_nonneg (div_nonneg hρ.le (norm_nonneg _)) _))
  obtain ⟨f₂, hf₂⟩ : ∃ f₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      f₂ = fun x => (𝔈).symm (∑' k, cliffordCoordinatesL2 (G k) ((𝔢).symm x)) := ⟨_, rfl⟩
  have hf₂L2 : cliffordCoordinatesL2 f₂ = fun x => ∑' k, cliffordCoordinatesL2 (G k) x := by
    funext x
    rw [hf₂]
    simp [cliffordCoordinatesL2, cliffordCoordinates]
  have hpart : ∀ N, cliffordCoordinatesL2 (fun x => ∑ k ∈ Finset.range N, G k x) =
      fun y => ∑ k ∈ Finset.range N, cliffordCoordinatesL2 (G k) y := fun N => by
    funext y
    simp [cliffordCoordinatesL2, cliffordCoordinates, map_sum]
  have horatio : ∀ {ρ : ℝ}, R₁' < ρ → 0 ≤ R₁' / ρ ∧ R₁' / ρ < 1 := fun hρ =>
    ⟨div_nonneg hR₁'.le (hR₁'.trans hρ).le, (div_lt_one (hR₁'.trans hρ)).2 hρ⟩
  have hconv₂ : TendstoLocallyUniformlyOn
      (fun N => cliffordCoordinatesL2 (fun x => ∑ k ∈ Finset.range N, G k x))
      (cliffordCoordinatesL2 f₂) atTop (𝔢 ⁻¹' {y | R₁' < euclideanNorm y}) := by
    simp_rw [hpart]
    rw [hf₂L2]
    refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun y hy => ?_
    have hyR : R₁' < ‖y‖ := by
      simpa [euclideanNorm_euclideanSpaceEquiv] using hy
    set ρ := (R₁' + ‖y‖) / 2
    have hρ : R₁' < ρ := by simp only [ρ]; linarith
    have hρ0 : 0 < ρ := hR₁'.trans hρ
    obtain ⟨hq0, hq1⟩ := horatio hρ
    refine ⟨{z | ρ < ‖z‖}, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const continuous_norm).mem_nhds (by
        show _ < ‖y‖; simp only [ρ]; linarith)),
      tendstoUniformlyOn_tsum_nat (hgeom hq0 hq1 (S * K * (ρ ^ n)⁻¹)) fun k z hz => ?_⟩
    have hz' : ρ ≤ ‖z‖ := le_of_lt hz
    refine (hout ρ hρ0 k z hz').trans ?_
    have hq : (ρ / ‖z‖) ^ n ≤ 1 := pow_le_one₀ (div_nonneg hρ0.le (norm_nonneg _))
      ((div_le_one (hρ0.trans_le hz')).2 hz')
    have hc : 0 ≤ S * K * (ρ ^ n)⁻¹ * (R₁' / ρ) ^ k := mul_nonneg (mul_nonneg (mul_nonneg hS0 hK0)
      (inv_nonneg.2 (pow_nonneg hρ0.le n))) (pow_nonneg hq0 k)
    calc (ρ / ‖z‖) ^ n * (S * K * (ρ ^ n)⁻¹ * (R₁' / ρ) ^ k)
        ≤ 1 * (S * K * (ρ ^ n)⁻¹ * (R₁' / ρ) ^ k) := mul_le_mul_of_nonneg_right hq hc
      _ = _ := one_mul _
  obtain ⟨hmono₂, -⟩ := smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum
    (by omega : 2 ≤ n + 1) hΩ₂ hGm hconv₂
  refine ⟨f₁, f₂, hmono₁, hmono₂, fun x hx => ?_, fun x hx => ?_⟩
  · have hx' : (𝔢).symm x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (euclideanNorm x) := by
      rw [mem_closedBall_zero_iff, norm_euclideanSpaceEquiv_symm]
    have hx0 : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _
    obtain ⟨hq0, hq1⟩ := hratio hx0 hx
    have e₁ : (fun k => cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) (A k))
        ((𝔢).symm x)) = fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x) := by
      funext k
      rw [cliffordCoordinatesL2, cliffordCoordinates_apply, ContinuousLinearEquiv.apply_symm_apply]
    have hs : Summable fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x) := by
      rw [← e₁]
      exact Summable.of_norm_bounded (hgeom hq0 hq1 (S * K)) fun k => hin _ hx0 k _ hx'
    rw [hf₁]
    simp only [LinearEquiv.apply_symm_apply]
    rw [e₁]
    exact hs.hasSum
  · have hx' : euclideanNorm x ≤ ‖(𝔢).symm x‖ := by rw [norm_euclideanSpaceEquiv_symm]
    obtain ⟨hq0, hq1⟩ := horatio hx
    have hρ0 : 0 < euclideanNorm x := hR₁'.trans hx
    have e₂ : (fun k => cliffordCoordinatesL2 (G k) ((𝔢).symm x)) = fun k =>
        𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
          (ι x * cliffordPolynomialRealize (n + 1) (B k) x)) := by
      funext k
      rw [cliffordCoordinatesL2, cliffordCoordinates_apply, ContinuousLinearEquiv.apply_symm_apply,
        hG]
    have hs : Summable fun k => cliffordCoordinatesL2 (G k) ((𝔢).symm x) := by
      refine Summable.of_norm_bounded
        ((hgeom hq0 hq1 (S * K * (euclideanNorm x ^ n)⁻¹)).mul_left
          ((euclideanNorm x / ‖(𝔢).symm x‖) ^ n)) fun k => ?_
      exact hout _ hρ0 k _ hx'
    rw [hf₂]
    simp only [LinearEquiv.apply_symm_apply]
    rw [← e₂]
    exact hs.hasSum

/-- **A function with the estimates (32.2) on its Laurent coefficients is monogenic near the closed
annulus** [BDS82, 32.7, Proposition, (32.2), pp. 268–269; 32.5, p. 268], `n + 1 ≥ 3`: if `f` has
the Laurent series `∑ Aₖ + ∑ x Bₖ(x)/|x|^{n+1+2k}` in `R₁ < |x| < R₂` and
`‖Aₖ|_S‖ ≤ K (1 − η)ᵏ/R₂ᵏ`, `‖(x Bₖ)|_S‖ ≤ K ((1 − η) R₁)ᵏ` for some `0 < η < 1`, then `f`
agrees in `R₁ < |x| < R₂` with `f₁ + f₂`, `f₁` monogenic in `B(0, R₂')` and `f₂` monogenic in
`|x| > R₁'`, for some `R₁' < R₁` and `R₂' > R₂`: the converse of
`exists_laurent_coeff_le_of_extension`. -/
theorem exists_extension_of_laurent_coeff_le (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {R₁ R₂ : ℝ} (h1 : 0 < R₁)
    (h12 : R₁ < R₂) {A B : ℕ → CliffordPolynomial (n + 1)}
    (hAB : ∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hsum : ∀ x ∈ euclideanAnnulus 0 R₁ R₂, ∃ a b,
      HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x)) a ∧
      HasSum (fun k => 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
        (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) b ∧
      a + b = cliffordCoordinates f x)
    {η K : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (hK : ∀ k, ‖sphereRestrictL2 (n + 1) (A k)‖ ≤ K * (1 - η) ^ k / R₂ ^ k ∧
      ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖ ≤ K * ((1 - η) * R₁) ^ k) :
    ∃ R₁' R₂', 0 < R₁' ∧ R₁' < R₁ ∧ R₂ < R₂' ∧
      ∃ f₁ f₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        (CliffordContDiffOn 2 f₁ ((𝔢).symm ⁻¹' ball 0 R₂') ∧
          EqOn (smoothDirac f₁) 0 ((𝔢).symm ⁻¹' ball 0 R₂')) ∧
        (CliffordContDiffOn 2 f₂ {y | R₁' < euclideanNorm y} ∧
          EqOn (smoothDirac f₂) 0 {y | R₁' < euclideanNorm y}) ∧
        EqOn f (fun x => f₁ x + f₂ x) (euclideanAnnulus 0 R₁ R₂) := by
  have h2 : 0 < R₂ := h1.trans h12
  obtain ⟨f₁, f₂, hm₁, hm₂, hs₁, hs₂⟩ :=
    exists_laurent_parts_of_laurent_coeff_le hn hAB h1 h2 hη hη1 hK
  have ht0 : 0 < 1 - η / 2 := by linarith
  have hR₂ : R₂ < R₂ / (1 - η / 2) := (lt_div_iff₀ ht0).2 (by nlinarith)
  have hR₁ : (1 - η / 2) * R₁ < R₁ := by nlinarith
  refine ⟨(1 - η / 2) * R₁, R₂ / (1 - η / 2), mul_pos ht0 h1, hR₁, hR₂, f₁, f₂, hm₁, hm₂,
    fun x hx => ?_⟩
  have hx' : R₁ < euclideanNorm x ∧ euclideanNorm x < R₂ := by
    have h : R₁ < euclideanNorm (x - 0) ∧ euclideanNorm (x - 0) < R₂ := hx
    rwa [sub_zero] at h
  obtain ⟨a, b, ha, hb, hab⟩ := hsum x hx
  have ha' := ha.unique (hs₁ x (hx'.2.trans hR₂))
  have hb' := hb.unique (hs₂ x (hR₁.trans hx'.1))
  apply (𝔈).injective
  show 𝔈 (f x) = 𝔈 (f₁ x + f₂ x)
  rw [map_add, ← ha', ← hb', hab, cliffordCoordinates_apply]

end CliffordAnalysis

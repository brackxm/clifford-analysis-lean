/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.AxialHarmonicUniqueness
public import CliffordAnalysis.Axial.HarmonicAppellPolynomial

/-!
# The harmonic Appell polynomials `H⁰_k`, `H¹_k`

[DG26, Proposition 3.3, (3.9), p. 11; Theorem 6.8, (6.13), p. 22; Theorem 6.12, p. 24;
Proposition 6.13, p. 25; Theorem 6.15, p. 26] (the paper's `m` is `n`). For real initial
functions the harmonic generalized CK extension splits into a scalar and a vector part:

* (3.9): `HGCK[a₀, a₁] = [GCK[a₀]]₀ + m [GCK[𝒜]]₁` for a primitive `𝒜` of `a₁`, because the even
  powers of `x` are scalars and the odd ones vectors (`gradeProj_zero_ι_pow`,
  `harmonicGeneralizedCK_smul_one_eq_gradeProj`, `exists_eqOn_harmonicGeneralizedCK_smul_one`).
* Theorem 6.12: `H⁰_k = HGCK[x₀ᵏ, 0] = [Q_k]₀` and `H¹_k = HGCK[0, x₀ᵏ] = (m/(k + 1)) [Q_{k+1}]₁`
  on all of `ℝ^{n+1}` (`harmonicAppellScalar`, `harmonicAppellVector`,
  `harmonicAppellScalar_eq_gradeProj`, `harmonicAppellVector_eq_gradeProj`), `Q_k` the
  Clifford–Appell polynomials, with (6.22) `Q_k = H⁰_k + (k/m) H¹_{k−1}`
  (`ckRealize_ckAppellPolynomial_eq_add`); and they generate: for `A₀ = ∑ₖ x₀ᵏ aₖ`,
  `A₁ = ∑ₖ x₀ᵏ bₖ`, `HGCK[A₀, A₁] = ∑ₖ H⁰_k aₖ + ∑ₖ H¹_k bₖ` where the power series converge
  (`harmonicGeneralizedCK_eq_tsum_harmonicAppell`), so every axially harmonic function is such a
  sum near the origin (`exists_eq_tsum_harmonicAppell_of_axial`).
* Theorem 6.8, (6.13) and Proposition 6.13, (6.19): `H⁰_k = P_k`, the harmonic Appell polynomial,
  near every axis point, `n ≥ 2` (`exists_eqOn_harmonicAppellScalar`), by the uniqueness of the
  harmonic extension: `P_k` is axial, harmonic, with initial functions `x₀ᵏ` and `0`.
* Proposition 6.13, corrected: `H¹_k = m/((k + 1)(m + k)) ∑_s C(k+1, s) (…)(k + 1 − 2s)
  x^{k+1−s} x̄ˢ` near the axis (`exists_eqOn_harmonicAppellVector`); the printed `x^{k−s}` is a
  misprint (`H¹_k` has degree `k + 1`; (6.20) has `x^{k+1−s}`).
* Theorem 6.15, corrected: `∂₀ H⁰_{k+1} = ((k + 1)/m) ⟨∂_x, H¹_k⟩`,
  `∂_x H⁰_{k+1} = −((k + 1)/m) ∂₀ H¹_k`, `∂_x ∧ H¹_k = 0`, with `⟨∂_x, F⟩ = −[∂_x F]₀` and
  `∂_x ∧ F = [∂_x F]₂`, from the true relations `∂₀ H⁰_{k+1} = (k + 1) H⁰_k`,
  `∂₀ H¹_{k+1} = (k + 1) H¹_k`, `⟨∂_x, H¹_k⟩ = m H⁰_k`, `∂_x H⁰_{k+1} = −((k + 1)k/m) H¹_{k−1}`.
  In the paper's proof (6.23) drops the factor `k/m` of `[∂_x Q_k]₀ = −(k/m)⟨∂_x, H¹_{k−1}⟩` and
  (6.27) has `∂₀ Q_k = −k Q_{k−1}` (it is `+k Q_{k−1}`); the first two printed lines are refuted
  at `k = 1` (`∂₀ H⁰₁ = 1`, `−⟨∂_x, H¹₀⟩ = −m`) and at `k = 2`
  (`∂_x H⁰₂ = −(2/m) x`, printed `+(2/m) x`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## Real initial functions -/

private theorem iteratedDeriv_smul_one {a : ℝ → ℝ} {t : ℝ} (ha : ContDiffAt ℝ ∞ a t) (j : ℕ) :
    iteratedDeriv j (fun s => a s • 𝔈 1) t = iteratedDeriv j a t • 𝔈 1 :=
  iteratedDeriv_smul_const (ha.of_le (by exact_mod_cast le_top)) _

/-- For a real initial function `a 𝟙`, the term `xʲ (a𝟙)⁽ʲ⁾/P(j)` is `a⁽ʲ⁾/P(j) xʲ`. -/
theorem generalizedCKAxisTerm_smul_one {a : ℝ → ℝ} {t : ℝ} (ha : ContDiffAt ℝ ∞ a t)
    (x : EuclideanPoint n) (j : ℕ) :
    generalizedCKAxisTerm (fun s => a s • 𝔈 1) t x j =
      (iteratedDeriv j a t / appellDenominator n j) • 𝔈 (ιₙ x ^ j) := by
  rw [generalizedCKAxisTerm, iteratedDeriv_smul_one ha, smul_smul, map_smul,
    LinearEquiv.symm_apply_apply, mul_smul_comm, mul_one, map_smul, div_eq_inv_mul]

private theorem one_mem_euclideanGrade_zero :
    (1 : EuclideanCliffordAlgebra n) ∈ euclideanGrade n 0 := by
  rw [euclideanGrade_zero]; exact Submodule.mem_span_singleton_self 1

private theorem ι_mem_euclideanGrade_one (x : EuclideanPoint n) : ιₙ x ∈ euclideanGrade n 1 := by
  rw [← range_ι_eq_euclideanGrade_one]; exact LinearMap.mem_range_self _ x

/-- `[xʲ]₀ = ½(1 + (−1)ʲ) xʲ`: the even powers of `x` are scalars, the odd ones vectors. -/
theorem gradeProj_zero_ι_pow (x : EuclideanPoint n) (j : ℕ) :
    gradeProj n 0 (ιₙ x ^ j) = ((1 + (-1 : ℝ) ^ j) / 2) • ιₙ x ^ j := by
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [ι_pow_even, map_smul, gradeProj_of_mem one_mem_euclideanGrade_zero, pow_mul]
    norm_num
  · rw [ι_pow_odd, map_smul, gradeProj_of_mem_of_ne (ι_mem_euclideanGrade_one x) one_ne_zero,
      pow_succ, pow_mul]
    norm_num

/-- `[xʲ]₁ = ½(1 − (−1)ʲ) xʲ`. -/
theorem gradeProj_one_ι_pow (x : EuclideanPoint n) (j : ℕ) :
    gradeProj n 1 (ιₙ x ^ j) = ((1 - (-1 : ℝ) ^ j) / 2) • ιₙ x ^ j := by
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [ι_pow_even, map_smul, gradeProj_of_mem_of_ne one_mem_euclideanGrade_zero zero_ne_one,
      pow_mul]
    norm_num
  · rw [ι_pow_odd, map_smul, gradeProj_of_mem (ι_mem_euclideanGrade_one x), pow_succ, pow_mul]
    norm_num

/-- `[·]_r` read in coordinates, as a continuous linear map. -/
private def coordGradeProj (n r : ℕ) :
    EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap ((euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ
    gradeProj n r ∘ₗ (euclideanCliffordCoordinateEquiv n).symm.toLinearMap)

private theorem coordGradeProj_apply (r : ℕ) (w : EuclideanCliffordCoordinates n) :
    coordGradeProj n r w = 𝔈 (gradeProj n r ((𝔈).symm w)) := by
  simp [coordGradeProj]

private theorem eq_tsum_generalizedCKAxisTerm (f : ℝ → EuclideanCliffordCoordinates n)
    (p : ℝ × EuclideanPoint n) :
    generalizedCKAnalytic f p = (𝔈).symm (∑' j, generalizedCKAxisTerm f p.1 p.2 j) := rfl

/-- **The scalar part of `GCK[a𝟙]` is its even part** in `x`, for real `a`. -/
theorem gradeProj_zero_generalizedCKAnalytic_smul_one {a : ℝ → ℝ} {p : ℝ × EuclideanPoint n}
    (ha : ContDiffAt ℝ ∞ a p.1)
    (hs : Summable (generalizedCKAxisTerm (fun s => a s • 𝔈 1) p.1 p.2)) :
    𝔈 (gradeProj n 0 (generalizedCKAnalytic (fun s => a s • 𝔈 1) p)) =
      (1 / 2 : ℝ) • (∑' j, generalizedCKAxisTerm (fun s => a s • 𝔈 1) p.1 p.2 j +
        ∑' j, generalizedCKAxisTerm (fun s => a s • 𝔈 1) p.1 (-p.2) j) := by
  rw [eq_tsum_generalizedCKAxisTerm, ← coordGradeProj_apply, (coordGradeProj n 0).map_tsum hs,
    ← hs.tsum_add (summable_generalizedCKAxisTerm_neg hs), ← tsum_const_smul'']
  refine tsum_congr fun j => ?_
  rw [coordGradeProj_apply, generalizedCKAxisTerm_neg, generalizedCKAxisTerm_smul_one ha,
    map_smul, LinearEquiv.symm_apply_apply, map_smul, gradeProj_zero_ι_pow]
  simp only [map_smul]
  module

/-- **The vector part of `GCK[a𝟙]` is its odd part** in `x`, for real `a`. -/
theorem gradeProj_one_generalizedCKAnalytic_smul_one {a : ℝ → ℝ} {p : ℝ × EuclideanPoint n}
    (ha : ContDiffAt ℝ ∞ a p.1)
    (hs : Summable (generalizedCKAxisTerm (fun s => a s • 𝔈 1) p.1 p.2)) :
    𝔈 (gradeProj n 1 (generalizedCKAnalytic (fun s => a s • 𝔈 1) p)) =
      (1 / 2 : ℝ) • (∑' j, generalizedCKAxisTerm (fun s => a s • 𝔈 1) p.1 p.2 j -
        ∑' j, generalizedCKAxisTerm (fun s => a s • 𝔈 1) p.1 (-p.2) j) := by
  rw [eq_tsum_generalizedCKAxisTerm, ← coordGradeProj_apply, (coordGradeProj n 1).map_tsum hs,
    ← hs.tsum_sub (summable_generalizedCKAxisTerm_neg hs), ← tsum_const_smul'']
  refine tsum_congr fun j => ?_
  rw [coordGradeProj_apply, generalizedCKAxisTerm_neg, generalizedCKAxisTerm_smul_one ha,
    map_smul, LinearEquiv.symm_apply_apply, map_smul, gradeProj_one_ι_pow]
  simp only [map_smul]
  module

/-- **[DG26, Proposition 3.3, (3.9), p. 11], at a point**: for real initial functions `a₀`, `a₁`
and a primitive `𝒜` of `a₁`, `HGCK[a₀, a₁] = [GCK[a₀]]₀ + m [GCK[𝒜]]₁` wherever the two series
converge. -/
theorem harmonicGeneralizedCK_smul_one_eq_gradeProj {a₀ a₁ 𝒜 : ℝ → ℝ}
    {p : ℝ × EuclideanPoint n} (h₀ : ContDiffAt ℝ ∞ a₀ p.1) (h𝒜 : ContDiffAt ℝ ∞ 𝒜 p.1)
    (hd : ∀ᶠ s in 𝓝 p.1, HasDerivAt 𝒜 (a₁ s) s)
    (hs₀ : Summable (generalizedCKAxisTerm (fun s => a₀ s • 𝔈 1) p.1 p.2))
    (hs₁ : Summable (generalizedCKAxisTerm (fun s => 𝒜 s • 𝔈 1) p.1 p.2)) :
    harmonicGeneralizedCK n (fun s => a₀ s • 𝔈 1) (fun s => a₁ s • 𝔈 1) p =
      gradeProj n 0 (generalizedCKAnalytic (fun s => a₀ s • 𝔈 1) p) +
        (n : ℝ) • gradeProj n 1 (generalizedCKAnalytic (fun s => 𝒜 s • 𝔈 1) p) := by
  have hg : deriv (fun s => 𝒜 s • 𝔈 1) =ᶠ[𝓝 p.1] fun s => a₁ s • 𝔈 1 :=
    hd.mono fun s hs => (hs.smul_const _).deriv
  obtain ⟨t, x⟩ := p
  apply (𝔈).injective
  rw [map_add, map_smul, gradeProj_zero_generalizedCKAnalytic_smul_one h₀ hs₀,
    gradeProj_one_generalizedCKAnalytic_smul_one h𝒜 hs₁,
    harmonicGeneralizedCK_eq_half (t := t) (x := x) EventuallyEq.rfl hg hs₀ hs₁]
  module

private theorem generalizedCKAxisTerm_congr {f g : ℝ → EuclideanCliffordCoordinates n} {t : ℝ}
    (h : f =ᶠ[𝓝 t] g) (x : EuclideanPoint n) :
    generalizedCKAxisTerm f t x = generalizedCKAxisTerm g t x := by
  funext j
  rw [generalizedCKAxisTerm, generalizedCKAxisTerm, iteratedDeriv_eq_iteratedFDeriv,
    iteratedDeriv_eq_iteratedFDeriv, (h.iteratedFDeriv ℝ j).eq_of_nhds]

/-- **[DG26, Proposition 3.3, (3.9), p. 11]**, `n ≥ 1`: for real initial functions `a₀`, `a₁`
analytic at `t₀` and a primitive `𝒜` of `a₁` (analytic at `t₀`, `𝒜′ = a₁` near `t₀`),
`HGCK[a₀, a₁] = [GCK[a₀]]₀ + m [GCK[𝒜]]₁` near `(t₀, 0)`. -/
theorem exists_eqOn_harmonicGeneralizedCK_smul_one (hn : n ≠ 0) {a₀ a₁ 𝒜 : ℝ → ℝ} {t₀ : ℝ}
    (h₀ : AnalyticAt ℝ a₀ t₀) (h𝒜 : AnalyticAt ℝ 𝒜 t₀)
    (hd : ∀ᶠ s in 𝓝 t₀, HasDerivAt 𝒜 (a₁ s) s) :
    ∃ ε > 0, EqOn (harmonicGeneralizedCK n (fun s => a₀ s • 𝔈 1) (fun s => a₁ s • 𝔈 1))
      (fun p => gradeProj n 0 (generalizedCKAnalytic (fun s => a₀ s • 𝔈 1) p) +
        (n : ℝ) • gradeProj n 1 (generalizedCKAnalytic (fun s => 𝒜 s • 𝔈 1) p))
      (axialDomain n (Metric.ball (t₀, 0) ε)) := by
  obtain ⟨δ, hδ, hδs⟩ :=
    Metric.eventually_nhds_iff.1 ((h₀.eventually_analyticAt.and h𝒜.eventually_analyticAt).and hd)
  obtain ⟨R₀, hR₀, c, hc, hfc⟩ := exists_powSeries_of_analyticAt
    (h₀.smul analyticAt_const : AnalyticAt ℝ (fun s => a₀ s • 𝔈 1) t₀)
  obtain ⟨R₁, hR₁, d, hd', hgd⟩ := exists_powSeries_of_analyticAt
    (h𝒜.smul analyticAt_const : AnalyticAt ℝ (fun s => 𝒜 s • 𝔈 1) t₀)
  set R := min δ (min R₀ R₁)
  have hR : 0 < R := lt_min hδ (lt_min hR₀ hR₁)
  have hRδ : R ≤ δ := min_le_left _ _
  have hR0 : R ≤ R₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hR1 : R ≤ R₁ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨generalizedCKRadius R, generalizedCKRadius_pos hR, fun p hp => ?_⟩
  have hpR := abs_add_euclideanNorm_lt_of_mem hR le_rfl hp
  have hp1 : |p.1 - t₀| < R :=
    lt_of_le_of_lt (le_add_of_nonneg_right (euclideanNorm_nonneg _)) hpR
  have hI : IsOpen {s : ℝ | |s - t₀| < R} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  have hδ' : ∀ s, |s - t₀| < R → dist s t₀ < δ := fun s hs => by
    rw [Real.dist_eq]; exact hs.trans_le hRδ
  obtain ⟨⟨ha₀, ha𝒜⟩, -⟩ := hδs (hδ' _ hp1)
  have hdp : ∀ᶠ s in 𝓝 p.1, HasDerivAt 𝒜 (a₁ s) s := by
    filter_upwards [hI.mem_nhds hp1] with s hs
    exact (hδs (hδ' s hs)).2
  have hs₀ : Summable (generalizedCKAxisTerm (fun s => a₀ s • 𝔈 1) p.1 p.2) := by
    have h := summable_generalizedCKAxisTerm hn t₀
      (fun r hr hrR => hc r hr (hrR.trans_le hR0)) hpR
    refine (generalizedCKAxisTerm_congr ?_ p.2) ▸ h
    filter_upwards [hI.mem_nhds hp1] with s hs
    exact (hfc s (hs.trans_le hR0)).symm
  have hs₁ : Summable (generalizedCKAxisTerm (fun s => 𝒜 s • 𝔈 1) p.1 p.2) := by
    have h := summable_generalizedCKAxisTerm hn t₀
      (fun r hr hrR => hd' r hr (hrR.trans_le hR1)) hpR
    refine (generalizedCKAxisTerm_congr ?_ p.2) ▸ h
    filter_upwards [hI.mem_nhds hp1] with s hs
    exact (hgd s (hs.trans_le hR1)).symm
  exact harmonicGeneralizedCK_smul_one_eq_gradeProj ha₀.contDiffAt ha𝒜.contDiffAt hdp hs₀ hs₁

/-! ## The polynomials `H⁰_k` and `H¹_k` -/

/-- **The scalar harmonic Appell polynomial** `H⁰_k = HGCK[x₀ᵏ, 0]` [DG26, Theorem 6.12, (6.18),
p. 24]. -/
def harmonicAppellScalar (n k : ℕ) : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  harmonicGeneralizedCK n (fun t => t ^ k • euclideanCliffordCoordinateEquiv n 1) 0

/-- **The vector harmonic Appell polynomial** `H¹_k = HGCK[0, x₀ᵏ]` [DG26, Theorem 6.12, (6.18),
p. 24]. -/
def harmonicAppellVector (n k : ℕ) : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  harmonicGeneralizedCK n 0 (fun t => t ^ k • euclideanCliffordCoordinateEquiv n 1)

private theorem summable_generalizedCKAxisTerm_of_iteratedDeriv {a : ℝ → ℝ} {t : ℝ}
    (ha : ContDiffAt ℝ ∞ a t) (N : ℕ) (h : ∀ j, N < j → iteratedDeriv j a t = 0)
    (x : EuclideanPoint n) : Summable (generalizedCKAxisTerm (fun s => a s • 𝔈 1) t x) := by
  refine summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun j hj => ?_
  rw [generalizedCKAxisTerm_smul_one ha, h j (by simp at hj; omega), zero_div, zero_smul]

private theorem iteratedDeriv_pow_eq_zero {k j : ℕ} (h : k < j) (t : ℝ) :
    iteratedDeriv j (fun s : ℝ => s ^ k) t = 0 := by
  rw [iteratedDeriv_eq_iterate, iter_deriv_pow,
    Finset.prod_eq_zero (Finset.mem_range.2 h) (sub_self _), zero_mul]

private theorem summable_generalizedCKAxisTerm_pow (k : ℕ) (t : ℝ) (x : EuclideanPoint n) :
    Summable (generalizedCKAxisTerm (fun s => s ^ k • 𝔈 1) t x) :=
  summable_generalizedCKAxisTerm_of_iteratedDeriv (a := fun s => s ^ k) (by fun_prop) k
    (fun _ hj => iteratedDeriv_pow_eq_zero hj t) x

private theorem generalizedCKAnalytic_zero' (p : ℝ × EuclideanPoint n) :
    generalizedCKAnalytic (0 : ℝ → EuclideanCliffordCoordinates n) p = 0 := by
  rw [eq_tsum_generalizedCKAxisTerm]
  simp [generalizedCKAxisTerm_zero]

private theorem smul_one_zero :
    (fun _ : ℝ => (0 : ℝ) • 𝔈 1) = (0 : ℝ → EuclideanCliffordCoordinates n) := by
  funext s; simp

/-- **[DG26, Theorem 6.12, p. 24], first formula**: `H⁰_k = [Q_k]₀`, `Q_k` the Clifford–Appell
polynomial, on all of `ℝ^{n+1}`, `n ≥ 1`. -/
theorem harmonicAppellScalar_eq_gradeProj (hn : n ≠ 0) (k : ℕ) (p : ℝ × EuclideanPoint n) :
    harmonicAppellScalar n k p = gradeProj n 0 (ckRealize n (ckAppellPolynomial n k) p) := by
  have h := harmonicGeneralizedCK_smul_one_eq_gradeProj (n := n) (p := p) (a₀ := fun s => s ^ k)
    (a₁ := fun _ => 0) (𝒜 := fun _ => 0) (by fun_prop) contDiffAt_const
    (Eventually.of_forall fun s => hasDerivAt_const s 0) (summable_generalizedCKAxisTerm_pow k _ _)
    (summable_generalizedCKAxisTerm_of_iteratedDeriv contDiffAt_const 0
      (fun j hj => by simp) _)
  simp only [smul_one_zero, generalizedCKAnalytic_zero', map_zero, smul_zero, add_zero,
    generalizedCKAnalytic_pow_smul_one hn] at h
  exact h

/-- **[DG26, Theorem 6.12, p. 24], second formula**: `H¹_k = m/(k + 1) [Q_{k+1}]₁` on all of
`ℝ^{n+1}`, `n ≥ 1`. -/
theorem harmonicAppellVector_eq_gradeProj (hn : n ≠ 0) (k : ℕ) (p : ℝ × EuclideanPoint n) :
    harmonicAppellVector n k p =
      ((n : ℝ) / (k + 1)) • gradeProj n 1 (ckRealize n (ckAppellPolynomial n (k + 1)) p) := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ((k : ℝ) + 1)⁻¹ * s ^ (k + 1)) (s ^ k) s := by
    intro s
    convert (hasDerivAt_pow (k + 1) s).const_mul ((k : ℝ) + 1)⁻¹ using 1
    push_cast
    field_simp
  have hA : (fun s : ℝ => (((k : ℝ) + 1)⁻¹ * s ^ (k + 1)) • 𝔈 1) =
      fun s => ((k : ℝ) + 1)⁻¹ • (s ^ (k + 1) • 𝔈 1) := funext fun s => by rw [smul_smul]
  have h := harmonicGeneralizedCK_smul_one_eq_gradeProj (n := n) (p := p) (a₀ := fun _ => 0)
    (a₁ := fun s => s ^ k) (𝒜 := fun s => ((k : ℝ) + 1)⁻¹ * s ^ (k + 1)) contDiffAt_const
    (by fun_prop) (Eventually.of_forall hderiv)
    (summable_generalizedCKAxisTerm_of_iteratedDeriv contDiffAt_const 0
      (fun j hj => by simp) _)
    (summable_generalizedCKAxisTerm_of_iteratedDeriv (by fun_prop) (k + 1)
      (fun j hj => by
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow_eq_zero hj, mul_zero]) _)
  simp only [smul_one_zero, generalizedCKAnalytic_zero', map_zero, zero_add, hA,
    generalizedCKAnalytic_const_smul, generalizedCKAnalytic_pow_smul_one hn, map_smul,
    smul_smul] at h
  rw [harmonicAppellVector, h, div_eq_mul_inv]

/-- `HGCK[0, c A] = c HGCK[0, A]`. -/
theorem harmonicGeneralizedCK_zero_const_smul (c : ℝ) (A : ℝ → EuclideanCliffordCoordinates n)
    (p : ℝ × EuclideanPoint n) :
    harmonicGeneralizedCK n 0 (fun s => c • A s) p = c • harmonicGeneralizedCK n 0 A p := by
  apply (𝔈).injective
  have he : generalizedCKBesselEvenOp n (euclideanNorm p.2)
      (0 : ℝ → EuclideanCliffordCoordinates n) p.1 = 0 := by
    simp [generalizedCKBesselEvenOp]
  have ho : generalizedCKBesselOddOp n (euclideanNorm p.2) (fun s => c • A s) p.1 =
      c • generalizedCKBesselOddOp n (euclideanNorm p.2) A p.1 := by
    simp only [generalizedCKBesselOddOp, iteratedDeriv_fun_const_smul_field]
    rw [← tsum_const_smul'']
    exact tsum_congr fun j => smul_comm _ _ _
  rw [map_smul, euclideanCliffordCoordinateEquiv_harmonicGeneralizedCK,
    euclideanCliffordCoordinateEquiv_harmonicGeneralizedCK, he, ho, map_smul, mul_smul_comm,
    map_smul, zero_add, zero_add, smul_comm]

/-- **[DG26, (6.22), p. 26]**: `Q_k = H⁰_k + (k/m) H¹_{k−1}` on all of `ℝ^{n+1}`, `n ≥ 1` (at
`k = 0`, `Q₀ = H⁰₀`): (3.10) for `A₀ = x₀ᵏ`. -/
theorem ckRealize_ckAppellPolynomial_eq_add (hn : n ≠ 0) (k : ℕ) (p : ℝ × EuclideanPoint n) :
    ckRealize n (ckAppellPolynomial n k) p =
      harmonicAppellScalar n k p + ((k : ℝ) / n) • harmonicAppellVector n (k - 1) p := by
  have h := generalizedCKAnalytic_eq_harmonicGeneralizedCK_add hn (fun s => s ^ k • 𝔈 1)
    (p := p) (summable_generalizedCKAxisTerm_pow k _ _)
  have hD : deriv (fun s : ℝ => s ^ k • 𝔈 1) = fun s => (k : ℝ) • (s ^ (k - 1) • 𝔈 1) :=
    funext fun s => by rw [((hasDerivAt_pow k s).smul_const (𝔈 1)).deriv, smul_smul]
  rw [generalizedCKAnalytic_pow_smul_one hn, hD, harmonicGeneralizedCK_zero_const_smul,
    smul_smul] at h
  rw [h, harmonicAppellScalar, harmonicAppellVector, one_div_mul_eq_div]

/-- **`H⁰₀ = 1`**. -/
theorem harmonicAppellScalar_zero (p : ℝ × EuclideanPoint n) : harmonicAppellScalar n 0 p = 1 := by
  apply (𝔈).injective
  have ho : generalizedCKBesselOddOp n (euclideanNorm p.2)
      (0 : ℝ → EuclideanCliffordCoordinates n) p.1 = 0 := by
    simp [generalizedCKBesselOddOp]
  rw [harmonicAppellScalar, euclideanCliffordCoordinateEquiv_harmonicGeneralizedCK, ho]
  simp only [pow_zero, one_smul, map_zero, mul_zero, smul_zero, add_zero, generalizedCKBesselEvenOp,
    iteratedDeriv_const]
  rw [tsum_eq_single 0 fun j hj => by simp [hj]]
  simp [generalizedCKEvenCoeff, appellDenominator]

/-- **`H¹₀ = x`**, `n ≥ 1`. -/
theorem harmonicAppellVector_zero (hn : n ≠ 0) (p : ℝ × EuclideanPoint n) :
    harmonicAppellVector n 0 p = ιₙ p.2 := by
  apply (𝔈).injective
  have he : generalizedCKBesselEvenOp n (euclideanNorm p.2)
      (0 : ℝ → EuclideanCliffordCoordinates n) p.1 = 0 := by
    simp [generalizedCKBesselEvenOp]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [harmonicAppellVector, euclideanCliffordCoordinateEquiv_harmonicGeneralizedCK, he]
  simp only [pow_zero, one_smul, generalizedCKBesselOddOp, iteratedDeriv_const]
  rw [tsum_eq_single 0 fun j hj => by simp [hj]]
  simp only [mul_zero, ↓reduceIte, pow_zero, mul_one, map_smul, LinearEquiv.symm_apply_apply,
    mul_smul_comm, zero_add, smul_smul]
  have h1 : (n : ℝ) * generalizedCKOddCoeff n 0 = 1 := by
    simp [generalizedCKOddCoeff, appellDenominator, positionPowerDiracConstant, hn']
  rw [h1, one_smul]

/-- `HGCK[A, 0]` is even in `x`. -/
theorem harmonicGeneralizedCK_neg_of_zero (A : ℝ → EuclideanCliffordCoordinates n) (t : ℝ)
    (x : EuclideanPoint n) :
    harmonicGeneralizedCK n A 0 (t, -x) = harmonicGeneralizedCK n A 0 (t, x) := by
  apply (𝔈).injective
  have ho : ∀ r, generalizedCKBesselOddOp n r (0 : ℝ → EuclideanCliffordCoordinates n) t = 0 :=
    fun r => by simp [generalizedCKBesselOddOp]
  simp only [euclideanCliffordCoordinateEquiv_harmonicGeneralizedCK, euclideanNorm_neg, ho,
    map_zero, mul_zero, smul_zero]

/-- `HGCK[0, A]` is odd in `x`. -/
theorem harmonicGeneralizedCK_zero_neg (A : ℝ → EuclideanCliffordCoordinates n) (t : ℝ)
    (x : EuclideanPoint n) :
    harmonicGeneralizedCK n 0 A (t, -x) = -harmonicGeneralizedCK n 0 A (t, x) := by
  apply (𝔈).injective
  have he : ∀ r, generalizedCKBesselEvenOp n r (0 : ℝ → EuclideanCliffordCoordinates n) t = 0 :=
    fun r => by simp [generalizedCKBesselEvenOp]
  simp only [euclideanCliffordCoordinateEquiv_harmonicGeneralizedCK, euclideanNorm_neg, he,
    map_neg, neg_mul, smul_neg, zero_add]

/-! ## `H⁰_k` is the harmonic Appell polynomial `P_k` -/

private theorem paravectorPowAxial_axis (j : ℕ) (t : ℝ) :
    (paravectorPowAxial j).1 (t, 0) = t ^ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
      show t * (paravectorPowAxial j).1 (t, 0) - 0 * (paravectorPowAxial j).2 (t, 0) = t ^ (j + 1)
      rw [ih]; ring

/-- **`P_k(x₀, 0) = x₀ᵏ`** [DG26, proof of Theorem 6.8, p. 22], `n ≥ 2`: `∑_s T̃_s^k = 1`. -/
theorem ckRealize_harmonicAppellPolynomial_axis (hn : 2 ≤ n) (k : ℕ) (t : ℝ) :
    ckRealize n (harmonicAppellPolynomial n k) (t, 0) =
      t ^ k • (1 : EuclideanCliffordAlgebra n) := by
  have h0 : euclideanNormSq (0 : EuclideanPoint n) = 0 := by simp [euclideanNormSq]
  rw [ckRealize_harmonicAppellPolynomial, smoothAxial]
  simp only [zero_smul, add_zero, h0]
  congr 1
  rw [harmonicAppellAxial]
  simp only [paravectorPowAxial_axis, zero_mul, add_zero]
  rw [Finset.sum_congr rfl (g := fun s => harmonicPochhammerCoeff n k s * t ^ k) fun s hs => by
      rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs))],
    ← Finset.sum_mul, sum_harmonicPochhammerCoeff hn, one_mul]

/-- **[DG26, Theorem 6.8, (6.13), p. 22, and Proposition 6.13, (6.19), p. 25]**, `n ≥ 2`:
`H⁰_k = HGCK[x₀ᵏ, 0] = P_k` near every axis point. `P_k` is axial with `b = 0` and harmonic, with
the initial functions `P_k(x₀, 0) = x₀ᵏ` and `0`, so the uniqueness of the harmonic extension
applies; the paper's long computation of the second initial function is not needed. -/
theorem exists_eqOn_harmonicAppellScalar (hn : 2 ≤ n) (k : ℕ) (t₀ : ℝ) :
    ∃ ε > 0, EqOn (harmonicAppellScalar n k) (ckRealize n (harmonicAppellPolynomial n k))
      (axialDomain n (Metric.ball (t₀, 0) ε)) := by
  classical
  have hn0 : n ≠ 0 := by omega
  set a : Finset (Fin n) → ℝ × ℝ → ℝ := fun S q => if S = ∅ then harmonicAppellAxial n k q else 0
  set b : Finset (Fin n) → ℝ × ℝ → ℝ := fun _ _ => 0
  have hF : ∀ p, ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S =
      ckRealize n (harmonicAppellPolynomial n k) p := by
    intro p
    rw [Finset.sum_eq_single ∅ (fun S _ hS => by simp [a, b, hS, smoothAxial]) (by simp),
      euclideanCliffordBasis_empty, mul_one, ckRealize_harmonicAppellPolynomial]
    simp [a, b]
  have ha : ∀ S, ContDiffOn ℝ ∞ (a S) univ := fun S => by
    by_cases hS : S = ∅
    · simpa [a, hS] using (contDiff_harmonicAppellAxial n k).contDiffOn
    · simpa [a, hS] using (contDiffOn_const (c := (0 : ℝ)) (s := univ))
  have hb : ∀ S, ContDiffOn ℝ ∞ (b S) univ := fun _ => contDiffOn_const
  have hH : SmoothCKHarmonicOnNhd (fun p => ∑ S, smoothAxial n (a S) (b S) p *
      euclideanCliffordBasis n S) (axialDomain n univ) := by
    intro p _
    rw [show (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S) =
      ckRealize n (harmonicAppellPolynomial n k) from funext hF]
    exact ⟨(ckRealize_ckSmooth _).contDiffAt,
      congrFun (smoothCKLaplacian_ckRealize_harmonicAppellPolynomial hn0 k) p⟩
  obtain ⟨-, -, ε, hε, hEq⟩ :=
    eqOn_harmonicGeneralizedCK_of_axial hn0 isOpen_univ ha hb hH (mem_univ (t₀, 0))
  refine ⟨ε, hε, fun p hp => ?_⟩
  have h := hEq hp
  simp only [hF, b, zero_smul, Finset.sum_const_zero, map_zero,
    ckRealize_harmonicAppellPolynomial_axis hn, map_smul] at h
  rw [harmonicAppellScalar]
  exact h.symm

/-! ## Proposition 6.13: `H¹_k` in `x` and `x̄` -/

/-- **[DG26, Proposition 6.13, p. 25], corrected**, `n ≥ 2`: near every axis point
`H¹_k = m/((k + 1)(m + k)) ∑_{s ≤ k+1} C(k + 1, s) ((m−1)/2)_s ((m−1)/2)_{k+1−s}/(m − 1)_{k+1}
(k + 1 − 2s) x^{k+1−s} x̄ˢ`, `x = x₀ + x`, `x̄ = x₀ − x`. The printed statement has `x^{k−s}`; the
exponent `k + 1 − s` is that of (6.20). From (6.22), `H⁰_{k+1} = P_{k+1}` and (6.20)–(6.21)
(`ckAppellPolynomial_sub_harmonicAppellPolynomial`). -/
theorem exists_eqOn_harmonicAppellVector (hn : 2 ≤ n) (k : ℕ) (t₀ : ℝ) :
    ∃ ε > 0, EqOn (harmonicAppellVector n k)
      (ckRealize n (∑ s ∈ Finset.range (k + 2),
        ((n : ℝ) / ((k + 1) * (n + k)) * (((k + 1).choose s : ℝ) *
          ((ascPochhammer ℝ s).eval (((n : ℝ) - 1) / 2) *
            (ascPochhammer ℝ (k + 1 - s)).eval (((n : ℝ) - 1) / 2)) /
          (ascPochhammer ℝ (k + 1)).eval ((n : ℝ) - 1)) * ((k : ℝ) + 1 - 2 * s)) •
          (ckPosition n ^ (k + 1 - s) * ckConjPosition n ^ s)))
      (axialDomain n (Metric.ball (t₀, 0) ε)) := by
  have hn0 : n ≠ 0 := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  obtain ⟨ε, hε, h⟩ := exists_eqOn_harmonicAppellScalar hn (k + 1) t₀
  refine ⟨ε, hε, fun p hp => ?_⟩
  have hdec := ckRealize_ckAppellPolynomial_eq_add hn0 (k + 1) p
  rw [h hp, Nat.add_sub_cancel] at hdec
  have hpoly : (∑ s ∈ Finset.range (k + 2),
        ((n : ℝ) / ((k + 1) * (n + k)) * (((k + 1).choose s : ℝ) *
          ((ascPochhammer ℝ s).eval (((n : ℝ) - 1) / 2) *
            (ascPochhammer ℝ (k + 1 - s)).eval (((n : ℝ) - 1) / 2)) /
          (ascPochhammer ℝ (k + 1)).eval ((n : ℝ) - 1)) * ((k : ℝ) + 1 - 2 * s)) •
          (ckPosition n ^ (k + 1 - s) * ckConjPosition n ^ s)) =
      ((n : ℝ) / (k + 1)) •
        (ckAppellPolynomial n (k + 1) - harmonicAppellPolynomial n (k + 1)) := by
    rw [ckAppellPolynomial_sub_harmonicAppellPolynomial hn, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_smul, harmonicPochhammerCoeff]
    congr 1
    have h1 : (0 : ℝ) < (n : ℝ) + k := by positivity
    field_simp
  rw [hpoly, map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, hdec, add_sub_cancel_left,
    smul_smul]
  push_cast
  rw [show (n : ℝ) / (k + 1) * ((k + 1) / n) = 1 by field_simp, one_smul]

/-! ## The polynomials `H⁰_k`, `H¹_k` generate the axially harmonic functions -/

/-- `Q_k(x₀, −x) = H⁰_k(x₀, x) − (k/m) H¹_{k−1}(x₀, x)`, `n ≥ 1`. -/
theorem ckRealize_ckAppellPolynomial_reflect (hn : n ≠ 0) (k : ℕ) (t : ℝ) (x : EuclideanPoint n) :
    ckRealize n (ckAppellPolynomial n k) (t, -x) =
      harmonicAppellScalar n k (t, x) - ((k : ℝ) / n) • harmonicAppellVector n (k - 1) (t, x) := by
  rw [ckRealize_ckAppellPolynomial_eq_add hn, harmonicAppellScalar, harmonicAppellVector,
    harmonicGeneralizedCK_neg_of_zero, harmonicGeneralizedCK_zero_neg, smul_neg, ← sub_eq_add_neg]

private theorem summable_generalizedCKTerm_zero' (hn : n ≠ 0) {R : ℝ}
    {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k) {q : ℝ × EuclideanPoint n}
    (hq : |q.1 - 0| + euclideanNorm q.2 < R) :
    Summable fun k => 𝔈 (generalizedCKTerm 0 (c k) k q) := by
  obtain ⟨K, hK, hKx⟩ := exists_norm_ι_mul_le (n := n)
  exact Summable.of_norm_bounded ((hc _ (by positivity) hq).mul_left K) fun k =>
    (norm_generalizedCKTerm_le hn hK hKx 0 (c k) k q).trans (le_of_eq (by ring))

/-- **[DG26, Theorem 6.12, p. 24]: the `H⁰_k`, `H¹_k` generate**, `n ≥ 1`: if
`A₀(x₀) = ∑ₖ x₀ᵏ aₖ` and `A₁(x₀) = ∑ₖ x₀ᵏ bₖ` (Clifford coefficients, `∑ₖ |aₖ| rᵏ`,
`∑ₖ |bₖ| rᵏ` convergent for `r < R`), then on `|x₀| + |x| < R`
`HGCK[A₀, A₁] = ∑ₖ H⁰_k aₖ + ∑ₖ H¹_k bₖ`, both series convergent, in coordinates. Proof:
`HGCK[A₀, A₁] = ½(G_a + G_a ∘ ρ) + (m/2)(G_d − G_d ∘ ρ)` with `G_c = ∑ₖ Q_k cₖ` and `d` the
coefficients of the primitive of `A₁`, and `½(Q_k + Q_k ∘ ρ) = H⁰_k`,
`(m/2)(Q_k − Q_k ∘ ρ) = k H¹_{k−1}` by (6.22). -/
theorem harmonicGeneralizedCK_eq_tsum_harmonicAppell (hn : n ≠ 0) {R : ℝ}
    {a b : ℕ → EuclideanCliffordAlgebra n}
    (ha : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (a k)‖ * r ^ k)
    (hb : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (b k)‖ * r ^ k)
    {A₀ A₁ : ℝ → EuclideanCliffordCoordinates n} (hA₀ : ∀ s, |s| < R → A₀ s = ∑' k, s ^ k • 𝔈 (a k))
    (hA₁ : ∀ s, |s| < R → A₁ s = ∑' k, s ^ k • 𝔈 (b k)) {p : ℝ × EuclideanPoint n}
    (hp : |p.1| + euclideanNorm p.2 < R) :
    Summable (fun k => 𝔈 (harmonicAppellScalar n k p * a k)) ∧
      Summable (fun k => 𝔈 (harmonicAppellVector n k p * b k)) ∧
      𝔈 (harmonicGeneralizedCK n A₀ A₁ p) =
        ∑' k, 𝔈 (harmonicAppellScalar n k p * a k) +
          ∑' k, 𝔈 (harmonicAppellVector n k p * b k) := by
  obtain ⟨t, x⟩ := p
  have ht : |t| < R := lt_of_le_of_lt (le_add_of_nonneg_right (euclideanNorm_nonneg _)) hp
  -- the coefficients of the primitive of `A₁`
  set d : ℕ → EuclideanCliffordAlgebra n := fun k => (k : ℝ)⁻¹ • b (k - 1)
  have hds : ∀ j, d (j + 1) = ((j : ℝ) + 1)⁻¹ • b j := fun j => by simp [d]
  have hdsum : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (d k)‖ * r ^ k := by
    intro r hr hrR
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((hb r hr hrR).mul_left r)
    rw [hds, map_smul, norm_smul, pow_succ, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)]
    have h1 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [k.cast_nonneg (α := ℝ)])
    have h2 : 0 ≤ ‖𝔈 (b k)‖ * r ^ k := by positivity
    calc ((k : ℝ) + 1)⁻¹ * ‖𝔈 (b k)‖ * (r ^ k * r) ≤ 1 * ‖𝔈 (b k)‖ * (r ^ k * r) := by gcongr
      _ = r * (‖𝔈 (b k)‖ * r ^ k) := by ring
  set f₀ : ℝ → EuclideanCliffordCoordinates n := fun s => ∑' k, (s - 0) ^ k • 𝔈 (a k)
  set g : ℝ → EuclideanCliffordCoordinates n := fun s => ∑' k, (s - 0) ^ k • 𝔈 (d k)
  have hI : IsOpen {s : ℝ | |s| < R} := isOpen_lt continuous_abs continuous_const
  have hf : f₀ =ᶠ[𝓝 t] A₀ := by
    filter_upwards [hI.mem_nhds ht] with s hs
    simp only [f₀, sub_zero, hA₀ s hs]
  have hgd : ∀ s, |s| < R → HasDerivAt g (A₁ s) s := by
    intro s hs
    have h := hasDerivAt_powDerivSeries (t₀ := 0) (v := fun k => 𝔈 (d k)) hdsum 0
      (t := s) (by simpa using hs)
    have e0 : powDerivSeries 0 (fun k => 𝔈 (d k)) 0 = g := by
      funext s'
      simp [powDerivSeries, g]
    have e1 : powDerivSeries 0 (fun k => 𝔈 (d k)) 1 s = A₁ s := by
      rw [hA₁ s hs, powDerivSeries]
      refine tsum_congr fun j => ?_
      rw [hds, map_smul, smul_smul, Nat.descFactorial_one, sub_zero]
      congr 1
      push_cast
      field_simp
    rw [e0, e1] at h
    exact h
  have hg : deriv g =ᶠ[𝓝 t] A₁ := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact (hgd s hs).deriv
  have hq : |(t, x).1 - 0| + euclideanNorm (t, x).2 < R := by simpa using hp
  have hq' : |(t, -x).1 - 0| + euclideanNorm (t, -x).2 < R := by
    simpa [euclideanNorm_neg] using hp
  -- the four series
  set U := fun k => 𝔈 (generalizedCKTerm 0 (a k) k (t, x))
  set V := fun k => 𝔈 (generalizedCKTerm 0 (a k) k (t, -x))
  set U' := fun k => 𝔈 (generalizedCKTerm 0 (d k) k (t, x))
  set V' := fun k => 𝔈 (generalizedCKTerm 0 (d k) k (t, -x))
  have hU := summable_generalizedCKTerm_zero' hn ha hq
  have hV := summable_generalizedCKTerm_zero' hn ha hq'
  have hU' := summable_generalizedCKTerm_zero' hn hdsum hq
  have hV' := summable_generalizedCKTerm_zero' hn hdsum hq'
  have eS : ∀ (c : ℕ → EuclideanCliffordAlgebra n) (q : ℝ × EuclideanPoint n),
      𝔈 (generalizedCKSeries 0 c q) = ∑' k, 𝔈 (generalizedCKTerm 0 (c k) k q) := fun c q => by
    rw [generalizedCKSeries, LinearEquiv.apply_symm_apply]
  have e1 : ∑' j, generalizedCKAxisTerm f₀ t x j = ∑' k, U k := by
    have h := generalizedCKSeries_eq_tsum_iteratedDeriv hn 0 ha hq
    rw [eS] at h
    rw [show (∑' k, U k) = ∑' k, 𝔈 (generalizedCKTerm 0 (a k) k (t, x)) from rfl, h]
    unfold generalizedCKAxisTerm
    rfl
  have e2 : ∑' j, generalizedCKAxisTerm f₀ t (-x) j = ∑' k, V k := by
    have h := generalizedCKSeries_eq_tsum_iteratedDeriv hn 0 ha hq'
    rw [eS] at h
    rw [show (∑' k, V k) = ∑' k, 𝔈 (generalizedCKTerm 0 (a k) k (t, -x)) from rfl, h]
    unfold generalizedCKAxisTerm
    rfl
  have e3 : ∑' j, generalizedCKAxisTerm g t x j = ∑' k, U' k := by
    have h := generalizedCKSeries_eq_tsum_iteratedDeriv hn 0 hdsum hq
    rw [eS] at h
    rw [show (∑' k, U' k) = ∑' k, 𝔈 (generalizedCKTerm 0 (d k) k (t, x)) from rfl, h]
    unfold generalizedCKAxisTerm
    rfl
  have e4 : ∑' j, generalizedCKAxisTerm g t (-x) j = ∑' k, V' k := by
    have h := generalizedCKSeries_eq_tsum_iteratedDeriv hn 0 hdsum hq'
    rw [eS] at h
    rw [show (∑' k, V' k) = ∑' k, 𝔈 (generalizedCKTerm 0 (d k) k (t, -x)) from rfl, h]
    unfold generalizedCKAxisTerm
    rfl
  have hS₀ : Summable (generalizedCKAxisTerm f₀ t x) :=
    summable_generalizedCKAxisTerm hn 0 ha (p := (t, x)) hq
  have hS₁ : Summable (generalizedCKAxisTerm g t x) :=
    summable_generalizedCKAxisTerm hn 0 hdsum (p := (t, x)) hq
  -- the terms
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have k1 : ∀ k, (1 / 2 : ℝ) • (U k + V k) = 𝔈 (harmonicAppellScalar n k (t, x) * a k) := by
    intro k
    simp only [U, V, generalizedCKTerm, sub_zero]
    rw [ckRealize_ckAppellPolynomial_reflect hn, ckRealize_ckAppellPolynomial_eq_add hn, ← map_add,
      ← add_mul, ← map_smul, ← smul_mul_assoc]
    congr 2
    module
  set W : ℕ → EuclideanCliffordCoordinates n := fun k =>
    𝔈 (((k : ℝ) * (k : ℝ)⁻¹) • (harmonicAppellVector n (k - 1) (t, x) * b (k - 1)))
  have hXY : ∀ (k : ℕ) (A B : EuclideanCliffordAlgebra n),
      ((n : ℝ) / 2) • ((A + ((k : ℝ) / n) • B) - (A - ((k : ℝ) / n) • B)) = (k : ℝ) • B := by
    intro k A B
    have hc : (n : ℝ) / 2 * (2 * ((k : ℝ) / n)) = k := by field_simp
    calc ((n : ℝ) / 2) • ((A + ((k : ℝ) / n) • B) - (A - ((k : ℝ) / n) • B))
        = ((n : ℝ) / 2 * (2 * ((k : ℝ) / n))) • B := by module
      _ = (k : ℝ) • B := by rw [hc]
  have k2 : ∀ k, ((n : ℝ) / 2) • (U' k - V' k) = W k := by
    intro k
    simp only [U', V', W, d, generalizedCKTerm, sub_zero]
    rw [ckRealize_ckAppellPolynomial_reflect hn, ckRealize_ckAppellPolynomial_eq_add hn, ← map_sub,
      ← sub_mul, ← map_smul, ← smul_mul_assoc, hXY, smul_mul_smul_comm]
  have s1 : Summable (fun k => 𝔈 (harmonicAppellScalar n k (t, x) * a k)) :=
    ((hU.add hV).const_smul (1 / 2 : ℝ)).congr k1
  have sW : Summable W := ((hU'.sub hV').const_smul ((n : ℝ) / 2)).congr k2
  have hW0 : W 0 = 0 := by simp [W]
  have hW1 : ∀ j, W (j + 1) = 𝔈 (harmonicAppellVector n j (t, x) * b j) := fun j => by
    simp only [W, Nat.add_sub_cancel]
    rw [mul_inv_cancel₀ (by positivity), one_smul]
  have s2 : Summable (fun j => 𝔈 (harmonicAppellVector n j (t, x) * b j)) :=
    ((summable_nat_add_iff 1).2 sW).congr hW1
  refine ⟨s1, s2, ?_⟩
  rw [harmonicGeneralizedCK_eq_half hf hg hS₀ hS₁, e1, e2, e3, e4, ← hU.tsum_add hV,
    ← tsum_const_smul'', tsum_congr k1, ← hU'.tsum_sub hV', ← tsum_const_smul'', tsum_congr k2,
    sW.tsum_eq_zero_add, hW0, zero_add, tsum_congr hW1]

/-- **[DG26, Theorem 6.12, p. 24]: every axially harmonic function is `∑ₖ H⁰_k aₖ + ∑ₖ H¹_k bₖ`
near the origin**, `n ≥ 1`: for `F = ∑_S (a_S(x₀, |x|²) + x b_S(x₀, |x|²)) e_S` with smooth `a_S`,
`b_S` on an open `U ∋ (0, 0)` and `F` harmonic on `axialDomain n U`, there are Clifford numbers
`cₖ`, `dₖ` (the Taylor coefficients at `0` of the two initial functions) with
`F = ∑ₖ H⁰_k cₖ + ∑ₖ H¹_k dₖ` near the origin, both series convergent, in coordinates. -/
theorem exists_eq_tsum_harmonicAppell_of_axial (hn : n ≠ 0) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {a b : Finset (Fin n) → ℝ × ℝ → ℝ} (ha : ∀ S, ContDiffOn ℝ ∞ (a S) U)
    (hb : ∀ S, ContDiffOn ℝ ∞ (b S) U)
    (hF : SmoothCKHarmonicOnNhd
      (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S) (axialDomain n U))
    (h0 : ((0 : ℝ), (0 : ℝ)) ∈ U) :
    ∃ ε > 0, ∃ c d : ℕ → EuclideanCliffordAlgebra n,
      ∀ p ∈ axialDomain n (Metric.ball (0, 0) ε),
        Summable (fun k => 𝔈 (harmonicAppellScalar n k p * c k)) ∧
        Summable (fun k => 𝔈 (harmonicAppellVector n k p * d k)) ∧
        𝔈 (∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S) =
          ∑' k, 𝔈 (harmonicAppellScalar n k p * c k) +
            ∑' k, 𝔈 (harmonicAppellVector n k p * d k) := by
  obtain ⟨hA₀, hA₁, ε₁, hε₁, hEq⟩ := eqOn_harmonicGeneralizedCK_of_axial hn hU ha hb hF h0
  obtain ⟨R₀, hR₀, c, hc, hfc⟩ := exists_powSeries_of_analyticAt hA₀
  obtain ⟨R₁, hR₁, d, hd, hgd⟩ := exists_powSeries_of_analyticAt hA₁
  have hR : 0 < min R₀ R₁ := lt_min hR₀ hR₁
  refine ⟨min ε₁ (generalizedCKRadius (min R₀ R₁)), lt_min hε₁ (generalizedCKRadius_pos hR), c, d,
    fun p hp => ?_⟩
  have hp1 : p ∈ axialDomain n (Metric.ball (0, 0) ε₁) :=
    Metric.ball_subset_ball (min_le_left _ _) hp
  have hpR := abs_add_euclideanNorm_lt_of_mem hR (min_le_right _ _) hp
  rw [sub_zero] at hpR
  have key := harmonicGeneralizedCK_eq_tsum_harmonicAppell hn (R := min R₀ R₁)
    (fun r hr hrR => hc r hr (hrR.trans_le (min_le_left _ _)))
    (fun r hr hrR => hd r hr (hrR.trans_le (min_le_right _ _)))
    (fun s hs => by
      simpa only [sub_zero] using hfc s (by rw [sub_zero]; exact hs.trans_le (min_le_left _ _)))
    (fun s hs => by
      simpa only [sub_zero] using hgd s (by rw [sub_zero]; exact hs.trans_le (min_le_right _ _)))
    hpR
  have h := hEq hp1
  simp only at h
  rw [h]
  exact key

/-! ## Theorem 6.15: the Appell-type relations -/

private theorem smoothCKTimeDerivative_gradeProj (r : ℕ)
    (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    smoothCKTimeDerivative (fun p => gradeProj n r (F p)) =
      fun p => gradeProj n r (smoothCKTimeDerivative F p) := by
  funext p
  apply (𝔈).injective
  funext A
  simp only [smoothCKTimeDerivative, LinearEquiv.apply_symm_apply, coord_gradeProj]
  split_ifs <;> simp

private theorem smoothCKTimeDerivative_const_smul (c : ℝ)
    (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    smoothCKTimeDerivative (fun p => c • F p) = fun p => c • smoothCKTimeDerivative F p := by
  funext p
  apply (𝔈).injective
  funext A
  simp only [smoothCKTimeDerivative, LinearEquiv.apply_symm_apply, map_smul, Pi.smul_apply,
    smul_eq_mul, deriv_const_mul_field']

/-- `∂₀ Q_{k+1} = (k + 1) Q_k`. -/
private theorem smoothCKTimeDerivative_ckRealize_ckAppellPolynomial (k : ℕ) :
    smoothCKTimeDerivative (ckRealize n (ckAppellPolynomial n (k + 1))) =
      ((k : ℝ) + 1) • ckRealize n (ckAppellPolynomial n k) := by
  rw [smoothCKTimeDerivative_ckRealize, ckTimeDerivative_ckAppellPolynomial, map_smul]

/-- `∂_x Q_{k+1} = −(k + 1) Q_k`, `n ≥ 1`. -/
private theorem smoothCKSpatialDirac_ckRealize_ckAppellPolynomial (hn : n ≠ 0) (k : ℕ) :
    smoothCKSpatialDirac (ckRealize n (ckAppellPolynomial n (k + 1))) =
      -(((k : ℝ) + 1) • ckRealize n (ckAppellPolynomial n k)) := by
  have h := ckDirac_ckAppellPolynomial hn (k + 1)
  rw [ckDirac, add_eq_zero_iff_eq_neg'] at h
  rw [smoothCKSpatialDirac_ckRealize, h, map_neg, ckTimeDerivative_ckAppellPolynomial, map_smul]

private theorem harmonicAppellScalar_eq_fun (hn : n ≠ 0) (k : ℕ) :
    harmonicAppellScalar n k = fun p => gradeProj n 0 (ckRealize n (ckAppellPolynomial n k) p) :=
  funext (harmonicAppellScalar_eq_gradeProj hn k)

private theorem harmonicAppellVector_eq_fun (hn : n ≠ 0) (k : ℕ) :
    harmonicAppellVector n k = fun p =>
      ((n : ℝ) / (k + 1)) • gradeProj n 1 (ckRealize n (ckAppellPolynomial n (k + 1)) p) :=
  funext (harmonicAppellVector_eq_gradeProj hn k)

/-- `H⁰_k` is scalar valued. -/
theorem harmonicAppellScalar_mem (hn : n ≠ 0) (k : ℕ) (p : ℝ × EuclideanPoint n) :
    harmonicAppellScalar n k p ∈ euclideanGrade n 0 := by
  rw [harmonicAppellScalar_eq_gradeProj hn]; exact gradeProj_mem _ _

/-- `H¹_k` is vector valued. -/
theorem harmonicAppellVector_mem (hn : n ≠ 0) (k : ℕ) (p : ℝ × EuclideanPoint n) :
    harmonicAppellVector n k p ∈ euclideanGrade n 1 := by
  rw [harmonicAppellVector_eq_gradeProj hn]; exact Submodule.smul_mem _ _ (gradeProj_mem _ _)

/-- **[DG26, (6.28), corrected sign]**: `∂₀ H⁰_{k+1} = (k + 1) H⁰_k`, `n ≥ 1`. The paper prints
`−(k + 1)`. -/
theorem smoothCKTimeDerivative_harmonicAppellScalar (hn : n ≠ 0) (k : ℕ) :
    smoothCKTimeDerivative (harmonicAppellScalar n (k + 1)) =
      ((k : ℝ) + 1) • harmonicAppellScalar n k := by
  rw [harmonicAppellScalar_eq_fun hn, harmonicAppellScalar_eq_fun hn,
    smoothCKTimeDerivative_gradeProj, smoothCKTimeDerivative_ckRealize_ckAppellPolynomial]
  funext p
  simp only [Pi.smul_apply, map_smul]

/-- **[DG26, (6.29), corrected sign]**: `∂₀ H¹_{k+1} = (k + 1) H¹_k`, `n ≥ 1`. The paper prints
`−(k + 1)`. -/
theorem smoothCKTimeDerivative_harmonicAppellVector (hn : n ≠ 0) (k : ℕ) :
    smoothCKTimeDerivative (harmonicAppellVector n (k + 1)) =
      ((k : ℝ) + 1) • harmonicAppellVector n k := by
  rw [harmonicAppellVector_eq_fun hn, harmonicAppellVector_eq_fun hn,
    smoothCKTimeDerivative_const_smul, smoothCKTimeDerivative_gradeProj,
    smoothCKTimeDerivative_ckRealize_ckAppellPolynomial]
  funext p
  simp only [Pi.smul_apply, map_smul, smul_smul]
  congr 1
  push_cast
  field_simp

private theorem contDiff_ckCoordinates_smul_gradeProj (c : ℝ) (r k : ℕ) :
    ContDiff ℝ ∞ (ckCoordinates fun p =>
      c • gradeProj n r (ckRealize n (ckAppellPolynomial n k) p)) := by
  have h := ((c • coordGradeProj n r).contDiff (n := ∞)).comp
    (ckRealize_ckSmooth (ckAppellPolynomial n k))
  convert h using 1
  funext p
  simp [ckCoordinates, coordGradeProj_apply]

private theorem differentiableAt_slice {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hG : ContDiff ℝ ∞ (ckCoordinates G)) (t : ℝ) (y : EuclideanPoint n) :
    DifferentiableAt ℝ (cliffordCoordinates fun y => G (t, y)) y :=
  ((hG.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) y

private theorem differentiableAt_slice_harmonicAppellScalar (hn : n ≠ 0) (k : ℕ) (t : ℝ)
    (y : EuclideanPoint n) :
    DifferentiableAt ℝ (cliffordCoordinates fun y => harmonicAppellScalar n k (t, y)) y := by
  have h := contDiff_ckCoordinates_smul_gradeProj (n := n) 1 0 k
  simp only [one_smul] at h
  rw [harmonicAppellScalar_eq_fun hn]
  exact differentiableAt_slice h t y

private theorem differentiableAt_slice_harmonicAppellVector (hn : n ≠ 0) (k : ℕ) (t : ℝ)
    (y : EuclideanPoint n) :
    DifferentiableAt ℝ (cliffordCoordinates fun y => harmonicAppellVector n k (t, y)) y := by
  rw [harmonicAppellVector_eq_fun hn]
  exact differentiableAt_slice (contDiff_ckCoordinates_smul_gradeProj _ 1 (k + 1)) t y

/-- The three grade parts of `∂_x Q_{k+1} = −(k + 1) Q_k` with `Q = H⁰ + (k/m) H¹`. -/
private theorem smoothCKSpatialDirac_harmonicAppell_split (hn : n ≠ 0) (k : ℕ)
    (p : ℝ × EuclideanPoint n) :
    gradeProj n 0 (smoothCKSpatialDirac (harmonicAppellVector n k) p) =
        -((n : ℝ) • harmonicAppellScalar n k p) ∧
      smoothCKSpatialDirac (harmonicAppellScalar n (k + 1)) p =
        -((((k : ℝ) + 1) * k / n) • harmonicAppellVector n (k - 1) p) ∧
      gradeProj n 2 (smoothCKSpatialDirac (harmonicAppellVector n k) p) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hsl0 : ∀ y, harmonicAppellScalar n (k + 1) (p.1, y) ∈ euclideanGrade n 0 := fun y =>
    harmonicAppellScalar_mem hn _ _
  have hsl1 : ∀ y, harmonicAppellVector n k (p.1, y) ∈ euclideanGrade n 1 := fun y =>
    harmonicAppellVector_mem hn _ _
  set D0 := smoothCKSpatialDirac (harmonicAppellScalar n (k + 1)) p
  set D1 := smoothCKSpatialDirac (harmonicAppellVector n k) p
  set I := smoothDiracInner (fun y => harmonicAppellVector n k (p.1, y)) p.2
  set O := smoothDiracOuter (fun y => harmonicAppellVector n k (p.1, y)) p.2
  have hD0 : D0 ∈ euclideanGrade n 1 := by
    have e := smoothDiracInner_add_smoothDiracOuter (fun y => harmonicAppellScalar n (k + 1)
      (p.1, y)) p.2
    rw [smoothDiracInner_of_grade_zero hsl0, zero_add] at e
    change smoothDirac (fun y => harmonicAppellScalar n (k + 1) (p.1, y)) p.2 ∈ _
    rw [← e]
    exact smoothDiracOuter_mem_euclideanGrade hsl0 p.2
  have hI : I ∈ euclideanGrade n 0 := smoothDiracInner_mem_euclideanGrade hsl1 p.2
  have hO : O ∈ euclideanGrade n 2 := smoothDiracOuter_mem_euclideanGrade hsl1 p.2
  have hD1 : D1 = I + O := (smoothDiracInner_add_smoothDiracOuter _ _).symm
  have hH0 := harmonicAppellScalar_mem hn k p
  have hH1 := harmonicAppellVector_mem hn (k - 1) p
  -- `∂_x Q_{k+1} = −(k + 1) Q_k`, split
  have hid : D0 + (((k : ℝ) + 1) / n) • D1 = -(((k : ℝ) + 1) •
      (harmonicAppellScalar n k p + ((k : ℝ) / n) • harmonicAppellVector n (k - 1) p)) := by
    have h := congrFun (smoothCKSpatialDirac_ckRealize_ckAppellPolynomial hn k) p
    have hQ : ckRealize n (ckAppellPolynomial n (k + 1)) = fun q =>
        harmonicAppellScalar n (k + 1) q + (((k : ℝ) + 1) / n) • harmonicAppellVector n k q := by
      funext q
      rw [ckRealize_ckAppellPolynomial_eq_add hn, Nat.add_sub_cancel]
      push_cast
      rfl
    rw [hQ, Pi.neg_apply, Pi.smul_apply, ckRealize_ckAppellPolynomial_eq_add hn] at h
    rw [← h]
    have hs := smoothDirac_smul_add_smul_apply
      (differentiableAt_slice_harmonicAppellScalar hn (k + 1) p.1 p.2)
      (differentiableAt_slice_harmonicAppellVector hn k p.1 p.2) 1 (((k : ℝ) + 1) / n)
    simp only [one_smul] at hs
    exact hs.symm
  rw [hD1] at hid
  have h0 := congrArg (gradeProj n 0) hid
  have h1 := congrArg (gradeProj n 1) hid
  have h2 := congrArg (gradeProj n 2) hid
  simp only [map_add, map_neg, map_smul, gradeProj_of_mem hI, gradeProj_of_mem hO,
    gradeProj_of_mem hD0, gradeProj_of_mem hH0, gradeProj_of_mem hH1,
    gradeProj_of_mem_of_ne hD0 (show 1 ≠ 0 by norm_num),
    gradeProj_of_mem_of_ne hD0 (show 1 ≠ 2 by norm_num),
    gradeProj_of_mem_of_ne hI (show 0 ≠ 1 by norm_num),
    gradeProj_of_mem_of_ne hI (show 0 ≠ 2 by norm_num),
    gradeProj_of_mem_of_ne hO (show 2 ≠ 0 by norm_num),
    gradeProj_of_mem_of_ne hO (show 2 ≠ 1 by norm_num),
    gradeProj_of_mem_of_ne hH0 (show 0 ≠ 1 by norm_num),
    gradeProj_of_mem_of_ne hH0 (show 0 ≠ 2 by norm_num),
    gradeProj_of_mem_of_ne hH1 (show 1 ≠ 0 by norm_num),
    gradeProj_of_mem_of_ne hH1 (show 1 ≠ 2 by norm_num),
    smul_zero, add_zero, zero_add, neg_zero] at h0 h1 h2
  have hc : ((k : ℝ) + 1) / n ≠ 0 := div_ne_zero (by positivity) hn'
  refine ⟨?_, ?_, ?_⟩
  · rw [hD1, map_add, gradeProj_of_mem hI, gradeProj_of_mem_of_ne hO (by norm_num), add_zero]
    apply smul_right_injective _ hc
    simp only [h0, smul_neg, smul_smul]
    congr 2
    field_simp
  · rw [h1, smul_smul]
    congr 2
    field_simp
  · rw [hD1, map_add, gradeProj_of_mem_of_ne hI (by norm_num), gradeProj_of_mem hO, zero_add]
    exact (smul_eq_zero.1 h2).resolve_left hc

/-- **[DG26, (6.25), first line, corrected]**: `⟨∂_x, H¹_k⟩ = m H⁰_k`, `n ≥ 1`, where
`⟨∂_x, F⟩ = −[∂_x F]₀` for a vector valued `F`. The paper prints
`⟨∂_x, H¹_{k−1}⟩ = k H⁰_{k−1}`, having dropped the factor `k/m` of `H¹_{k−1}` in (6.23). -/
theorem neg_gradeProj_zero_smoothCKSpatialDirac_harmonicAppellVector (hn : n ≠ 0) (k : ℕ)
    (p : ℝ × EuclideanPoint n) :
    -gradeProj n 0 (smoothCKSpatialDirac (harmonicAppellVector n k) p) =
      (n : ℝ) • harmonicAppellScalar n k p := by
  rw [(smoothCKSpatialDirac_harmonicAppell_split hn k p).1, neg_neg]

/-- **[DG26, (6.25), second line]**: `∂_x H⁰_{k+1} = −((k + 1)k/m) H¹_{k−1}`, `n ≥ 1`. -/
theorem smoothCKSpatialDirac_harmonicAppellScalar_succ (hn : n ≠ 0) (k : ℕ)
    (p : ℝ × EuclideanPoint n) :
    smoothCKSpatialDirac (harmonicAppellScalar n (k + 1)) p =
      -((((k : ℝ) + 1) * k / n) • harmonicAppellVector n (k - 1) p) :=
  (smoothCKSpatialDirac_harmonicAppell_split hn k p).2.1

/-- **[DG26, Theorem 6.15, third line, and (6.25)]**: `∂_x ∧ H¹_k = [∂_x H¹_k]₂ = 0`, `n ≥ 1`. -/
theorem gradeProj_two_smoothCKSpatialDirac_harmonicAppellVector (hn : n ≠ 0) (k : ℕ)
    (p : ℝ × EuclideanPoint n) :
    gradeProj n 2 (smoothCKSpatialDirac (harmonicAppellVector n k) p) = 0 :=
  (smoothCKSpatialDirac_harmonicAppell_split hn k p).2.2

/-- **[DG26, Theorem 6.15, p. 26, first line, corrected]**: `∂₀ H⁰_{k+1} = ((k + 1)/m)
⟨∂_x, H¹_k⟩`, `n ≥ 1`. The paper prints `∂₀ H⁰_k = −⟨∂_x, H¹_{k−1}⟩`, refuted by
`smoothCKTimeDerivative_harmonicAppellScalar_one_ne_printed`. -/
theorem smoothCKTimeDerivative_harmonicAppellScalar_eq_inner (hn : n ≠ 0) (k : ℕ)
    (p : ℝ × EuclideanPoint n) :
    smoothCKTimeDerivative (harmonicAppellScalar n (k + 1)) p =
      (((k : ℝ) + 1) / n) • -gradeProj n 0 (smoothCKSpatialDirac (harmonicAppellVector n k) p) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [neg_gradeProj_zero_smoothCKSpatialDirac_harmonicAppellVector hn,
    smoothCKTimeDerivative_harmonicAppellScalar hn, Pi.smul_apply, smul_smul]
  congr 1
  field_simp

/-- `∂₀ H¹₀ = ∂₀ x = 0`. -/
theorem smoothCKTimeDerivative_harmonicAppellVector_zero (hn : n ≠ 0) :
    smoothCKTimeDerivative (harmonicAppellVector n 0) = 0 := by
  rw [show harmonicAppellVector n 0 = fun p => ιₙ p.2 from funext (harmonicAppellVector_zero hn)]
  funext p
  simp [smoothCKTimeDerivative]
  rfl

/-- **[DG26, Theorem 6.15, p. 26, second line, corrected]**: `∂_x H⁰_{k+1} = −((k + 1)/m)
∂₀ H¹_k`, `n ≥ 1`. The paper prints `+(k/m)` (index `k`), refuted by
`smoothCKSpatialDirac_harmonicAppellScalar_two_ne_printed`. -/
theorem smoothCKSpatialDirac_harmonicAppellScalar_eq (hn : n ≠ 0) (k : ℕ)
    (p : ℝ × EuclideanPoint n) :
    smoothCKSpatialDirac (harmonicAppellScalar n (k + 1)) p =
      -((((k : ℝ) + 1) / n) • smoothCKTimeDerivative (harmonicAppellVector n k) p) := by
  rw [smoothCKSpatialDirac_harmonicAppellScalar_succ hn]
  rcases k with _ | j
  · simp [smoothCKTimeDerivative_harmonicAppellVector_zero hn]
  · rw [smoothCKTimeDerivative_harmonicAppellVector hn, Pi.smul_apply, smul_smul,
      Nat.add_sub_cancel]
    congr 2
    push_cast
    ring

/-- **[DG26, Theorem 6.15, p. 26], the printed first line fails at `k = 1`**, `n ≥ 1`:
`∂₀ H⁰₁ = 1` but `−⟨∂_x, H¹₀⟩ = [∂_x x]₀ = −m`, at every point. -/
theorem smoothCKTimeDerivative_harmonicAppellScalar_one_ne_printed (hn : n ≠ 0)
    (p : ℝ × EuclideanPoint n) :
    smoothCKTimeDerivative (harmonicAppellScalar n 1) p ≠
      gradeProj n 0 (smoothCKSpatialDirac (harmonicAppellVector n 0) p) := by
  intro h
  have h1 := neg_gradeProj_zero_smoothCKSpatialDirac_harmonicAppellVector hn 0 p
  rw [← h, smoothCKTimeDerivative_harmonicAppellScalar hn 0, Pi.smul_apply,
    harmonicAppellScalar_zero, Nat.cast_zero, zero_add, one_smul, ← add_eq_zero_iff_neg_eq'] at h1
  have h2 : ((n : ℝ) + 1) • (1 : EuclideanCliffordAlgebra n) = 0 := by
    rw [add_smul, one_smul]; exact h1
  exact euclideanClifford_one_ne_zero ((smul_eq_zero.1 h2).resolve_left (by positivity))

/-- **[DG26, Theorem 6.15, p. 26], the printed second line fails at `k = 2`**, `n ≥ 1`:
`∂_x H⁰₂ = −(2/m) x` but `(2/m) ∂₀ H¹₁ = (2/m) x`, at every point with `x ≠ 0`. -/
theorem smoothCKSpatialDirac_harmonicAppellScalar_two_ne_printed (hn : n ≠ 0)
    (p : ℝ × EuclideanPoint n) (hx : p.2 ≠ 0) :
    smoothCKSpatialDirac (harmonicAppellScalar n 2) p ≠
      ((2 : ℝ) / n) • smoothCKTimeDerivative (harmonicAppellVector n 1) p := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  intro h
  rw [smoothCKSpatialDirac_harmonicAppellScalar_eq hn 1, smoothCKTimeDerivative_harmonicAppellVector
    hn 0, Pi.smul_apply, harmonicAppellVector_zero hn] at h
  norm_num at h
  rw [← sub_eq_zero, ← neg_add', neg_eq_zero, ← two_smul ℝ, smul_smul] at h
  have h' := (smul_eq_zero.1 h).resolve_left (by positivity)
  exact hx (ι_euclidean_injective (h'.trans (map_zero _).symm))

end CliffordAnalysis

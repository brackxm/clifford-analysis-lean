/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.CKOrderSeries

/-!
# Theorem 5.4.2 for test functions analytic about several centres

[DSS92, II.5.4, Theorem 5.4.2 and its proof, p. 276; (5.5)–(5.6), p. 275], `q = 1`,
`p = n + 1`, in the `(x₀, x)` model. Here `φ` is analytic near `[c, d]` in the sense that it is
given about finitely many centres `tᵢ` by power series converging on `|t − tᵢ| < rᵢ`, and the
closed tube `[c, d] × B̄_{ρ₀}` lies in the union of the regions `|x₀ − tᵢ| + ‖𝕄‖ |x| < rᵢ`. The
extension `ψ = T_k⁻¹(φ) = ∑_j φ⁽ʲ⁾/Π_j P̃ₖ xʲ` (`generalizedCKOrderSeriesRight`,
`GeneralizedTaylor/CKOrderSeries.lean`) is right monogenic on that union, and:

* `sphereFlux_ckTubeField_of_smul_unit` — **the four pieces** for any `ψ` of the form
  `ρᵏ (A P̃ₖ(ξ) + B P̃ₖ(ξ) ξ)` on the sphere `{t} × S_ρ`.
* `integral_sphereFlux_ckTubeField_of_smul_unit` — the flux through the sphere bundle is
  `ρ^{n+k} (⟨A_ρ, f²_ρ⟩ − ⟨B_ρ, f¹_ρ⟩)` for `A_ρ`, `B_ρ` continuous on `[c, d]`.
* `abs_tsum_sub_le_of_abs_le_geometric` — `|∑ⱼ eⱼ − e₀| ≤ 2 M q` for `|eⱼ| ≤ M qʲ`, `q ≤ 1/2`.
* `exists_abs_iteratedDeriv_le_of_cover` — **a uniform Cauchy estimate** on `[c, d]`:
  `|φ⁽ʲ⁾(t)| ≤ M j! ε⁻ʲ`, from a Lebesgue number of the cover by the intervals of convergence;
  `exists_generalizedCKSeries_bound_of_cover`, `continuousOn_iteratedDeriv_of_cover`.
* `continuousOn_generalizedCKSeriesEvenCoeff`, `continuousOn_generalizedCKSeriesOddCoeff`,
  `abs_generalizedCKSeriesEvenCoeff_sub_le`, `abs_generalizedCKSeriesOddCoeff_le` (with
  `abs_generalizedCKSeriesEven_term_le`, `abs_generalizedCKSeriesOdd_term_le`) — `A_ρ`, `B_ρ` are
  continuous on `[c, d]`, and `|A_ρ − φ| ≤ 2 M ρ/ε`, `|B_ρ| ≤ 2 M ρ/ε` there: (5.5)–(5.6).
* `generalizedLaurentCoefficient_analytic_cover` — **Theorem 5.4.2 for analytic `φ`**: under the
  weak limits of `generalizedLaurentCoefficient_eq_of_tendsto`, the flux `∫_{∂V} ψ dσ f` through the
  tube `(c, d) × B_{ρ₀}` is `T²(φ)`. On the spheres of small radius `ψ = ρᵏ (A_ρ P̃ₖ + B_ρ P̃ₖ ξ)`
  with `A_ρ → φ` and `B_ρ → 0` uniformly on `[c, d]` ((5.5)–(5.6), from the Cauchy estimate), the
  caps are negligible (`tendsto_ckTubeLateral`), and Banach–Steinhaus
  (`tendsto_add_generalizedLaurent`) passes to the limit.

## Deviations from the source

The source's `φ` is analytic on a neighbourhood of `K` and `M_r^+(p, k; C)`-valued, and the tube
is any small neighbourhood of `K`; here `φ` is real, given by finitely many power series whose
regions cover the closed tube, times one `Pₖ`. The source's `φ` is analytic, hence locally a
power series, and finitely many centres cover a compact `K`; the cover is taken as hypothesis.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "ι₁" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-! ## Uniform estimates -/

theorem abs_tsum_sub_le_of_abs_le_geometric {e : ℕ → ℝ} {M q : ℝ} (hq0 : 0 ≤ q)
    (hq : q ≤ 1 / 2) (he : ∀ j, |e j| ≤ M * q ^ j) : |(∑' j, e j) - e 0| ≤ 2 * M * q := by
  have hq1 : q < 1 := by linarith
  have hM : 0 ≤ M := by
    have := he 0
    simp only [pow_zero, mul_one] at this
    linarith [abs_nonneg (e 0)]
  have hg : Summable fun j => M * q ^ j := (summable_geometric_of_lt_one hq0 hq1).mul_left M
  have hs : Summable e := Summable.of_norm_bounded hg fun j => by
    rw [Real.norm_eq_abs]; exact he j
  have hs1 : Summable fun j => ‖e (j + 1)‖ :=
    Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => by
      rw [Real.norm_eq_abs]; exact he (j + 1)) ((summable_nat_add_iff 1).2 hg)
  rw [hs.tsum_eq_zero_add, add_sub_cancel_left, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs1).trans ?_
  calc ∑' j, ‖e (j + 1)‖ ≤ ∑' j, M * q * q ^ j :=
        Summable.tsum_le_tsum (fun j => by
          rw [Real.norm_eq_abs, mul_assoc, ← pow_succ']; exact he (j + 1)) hs1
          ((summable_geometric_of_lt_one hq0 hq1).mul_left _)
    _ = M * q * (1 - q)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    _ ≤ M * q * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM hq0)
        rw [inv_le_comm₀ (by linarith) two_pos]
        linarith
    _ = 2 * M * q := by ring

/-- **A uniform Cauchy estimate on `[c, d]`**: if `φ` is given about the centres `tᵢ` by power
series converging on `|t − tᵢ| < rᵢ`, finitely many, whose intervals cover `[c, d]`, then
`|φ⁽ʲ⁾(t)| ≤ M j! ε⁻ʲ` on `[c, d]` for some `ε > 0`. -/
theorem exists_abs_iteratedDeriv_le_of_cover {ι : Type*} [Fintype ι] {φ : ℝ → ℝ}
    {t₀ r : ι → ℝ} {a : ι → ℕ → ℝ}
    (ha : ∀ i, ∀ s : ℝ, 0 ≤ s → s < r i → Summable fun m => |a i m| * s ^ m)
    (hφ : ∀ i t, |t - t₀ i| < r i → φ t = ∑' m, a i m * (t - t₀ i) ^ m) {c d : ℝ}
    (hcov : ∀ t ∈ Icc c d, ∃ i, |t - t₀ i| < r i) :
    ∃ ε > 0, ∃ M, ∀ t ∈ Icc c d, ∀ j, |iteratedDeriv j φ t| ≤ M * (j.factorial / ε ^ j) := by
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (c := fun i => ball (t₀ i) (r i))
    isCompact_Icc (fun i => isOpen_ball) fun t ht => by
      obtain ⟨i, hi⟩ := hcov t ht
      exact mem_iUnion.2 ⟨i, by rwa [mem_ball, Real.dist_eq]⟩
  set Mi : ι → ℝ := fun i => ∑' m, |a i m| * (max (r i - δ / 4) 0) ^ m with hMi
  have hMi0 : ∀ i, 0 ≤ Mi i := fun i => tsum_nonneg fun m => by positivity
  refine ⟨δ / 4, by positivity, ∑ i, Mi i, fun t ht j => ?_⟩
  obtain ⟨i, hi⟩ := hleb t ht
  have hp : t + δ / 2 ∈ ball (t₀ i) (r i) := hi (by
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)
  have hm : t - δ / 2 ∈ ball (t₀ i) (r i) := hi (by
    rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
    linarith)
  rw [mem_ball, Real.dist_eq] at hp hm
  have key : |t - t₀ i| + δ / 2 < r i := by
    rcases abs_cases (t - t₀ i) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · have := (abs_lt.1 hp).2; linarith
    · have := (abs_lt.1 hm).1; linarith
  have hr : max (r i - δ / 4) 0 = r i - δ / 4 :=
    max_eq_left (by linarith [abs_nonneg (t - t₀ i)])
  have h := abs_iteratedDeriv_le_of_tsum (ha i) (hφ i) j (le_refl |t - t₀ i|)
    (by positivity : (0 : ℝ) < δ / 4) (by linarith)
  refine h.trans ?_
  rw [mul_comm (∑ i, Mi i)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => hMi0 i) (Finset.mem_univ i))
  simp only [hMi, hr]
  exact Summable.tsum_le_tsum (fun m => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith) m) (abs_nonneg _))
    (ha i _ (by positivity) (by linarith)) (ha i _ (by linarith [abs_nonneg (t - t₀ i)])
      (by linarith))

/-! ## The coefficients `A_ρ`, `B_ρ` -/

section Coeff

variable {k : ℕ} {φ : ℝ → ℝ}

theorem abs_generalizedCKSeriesEven_term_le {ρ' : ℝ} (h0 : 0 ≤ ρ') (j : ℕ) (x : ℝ) :
    |ρ' ^ j * (if Odd j then 0 else (-1) ^ (j / 2) * x)| ≤ ρ' ^ j * |x| := by
  rw [abs_mul, abs_pow, abs_of_nonneg h0]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  split_ifs <;> simp [abs_mul]

theorem abs_generalizedCKSeriesOdd_term_le {ρ' : ℝ} (h0 : 0 ≤ ρ') (j : ℕ) (x : ℝ) :
    |ρ' ^ j * (if Odd j then (-1) ^ (j / 2) * x else 0)| ≤ ρ' ^ j * |x| := by
  rw [abs_mul, abs_pow, abs_of_nonneg h0]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  split_ifs <;> simp [abs_mul]

/-- `A_ρ` is continuous where the derivatives of `φ` are and the series is dominated. -/
theorem continuousOn_generalizedCKSeriesEvenCoeff {S : Set ℝ} {ρ' : ℝ} (h0 : 0 ≤ ρ')
    (hcont : ∀ j, ContinuousOn (iteratedDeriv j φ) S) {u : ℕ → ℝ} (hu : Summable u)
    (hb : ∀ t ∈ S, ∀ j, ρ' ^ j * |iteratedDeriv j φ t /
        generalizedCKOrderConst (n + 1) k j| ≤ u j) :
    ContinuousOn (generalizedCKSeriesEvenCoeff (n + 1) k φ ρ') S := by
  refine continuousOn_tsum (fun j => continuousOn_const.mul ?_) hu fun j t ht => ?_
  · by_cases hj : Odd j
    · simp only [hj, ↓reduceIte]; exact continuousOn_const
    · simp only [hj, ↓reduceIte]; exact continuousOn_const.mul ((hcont j).div_const _)
  · rw [Real.norm_eq_abs]
    exact (abs_generalizedCKSeriesEven_term_le h0 j _).trans (hb t ht j)

/-- `B_ρ` is continuous where the derivatives of `φ` are and the series is dominated. -/
theorem continuousOn_generalizedCKSeriesOddCoeff {S : Set ℝ} {ρ' : ℝ} (h0 : 0 ≤ ρ')
    (hcont : ∀ j, ContinuousOn (iteratedDeriv j φ) S) {u : ℕ → ℝ} (hu : Summable u)
    (hb : ∀ t ∈ S, ∀ j, ρ' ^ j * |iteratedDeriv j φ t /
        generalizedCKOrderConst (n + 1) k j| ≤ u j) :
    ContinuousOn (generalizedCKSeriesOddCoeff (n + 1) k φ ρ') S := by
  refine continuousOn_tsum (fun j => continuousOn_const.mul ?_) hu fun j t ht => ?_
  · by_cases hj : Odd j
    · simp only [hj, ↓reduceIte]; exact continuousOn_const.mul ((hcont j).div_const _)
    · simp only [hj, ↓reduceIte]; exact continuousOn_const
  · rw [Real.norm_eq_abs]
    exact (abs_generalizedCKSeriesOdd_term_le h0 j _).trans (hb t ht j)

/-- **(5.5)**: `|A_ρ(t) − φ(t)| ≤ 2 M q` when `ρʲ |φ⁽ʲ⁾(t)/Π_j| ≤ M qʲ`, `q ≤ 1/2`. -/
theorem abs_generalizedCKSeriesEvenCoeff_sub_le {ρ' t M q : ℝ} (h0 : 0 ≤ ρ') (hq0 : 0 ≤ q)
    (hq : q ≤ 1 / 2)
    (hb : ∀ j, ρ' ^ j * |iteratedDeriv j φ t / generalizedCKOrderConst (n + 1) k j| ≤ M * q ^ j) :
    |generalizedCKSeriesEvenCoeff (n + 1) k φ ρ' t - φ t| ≤ 2 * M * q := by
  have h := abs_tsum_sub_le_of_abs_le_geometric hq0 hq fun j =>
    (abs_generalizedCKSeriesEven_term_le h0 j (iteratedDeriv j φ t /
        generalizedCKOrderConst (n + 1) k j)).trans
      (hb j)
  simpa [generalizedCKSeriesEvenCoeff, generalizedCKOrderConst] using h

/-- **(5.6)**: `|B_ρ(t)| ≤ 2 M q` when `ρʲ |φ⁽ʲ⁾(t)/Π_j| ≤ M qʲ`, `q ≤ 1/2`. -/
theorem abs_generalizedCKSeriesOddCoeff_le {ρ' t M q : ℝ} (h0 : 0 ≤ ρ') (hq0 : 0 ≤ q)
    (hq : q ≤ 1 / 2)
    (hb : ∀ j, ρ' ^ j * |iteratedDeriv j φ t / generalizedCKOrderConst (n + 1) k j| ≤ M * q ^ j) :
    |generalizedCKSeriesOddCoeff (n + 1) k φ ρ' t| ≤ 2 * M * q := by
  have h := abs_tsum_sub_le_of_abs_le_geometric hq0 hq fun j =>
    (abs_generalizedCKSeriesOdd_term_le h0 j (iteratedDeriv j φ t /
        generalizedCKOrderConst (n + 1) k j)).trans
      (hb j)
  simpa [generalizedCKSeriesOddCoeff] using h

variable {ι : Type*} {t₀ r : ι → ℝ} {a : ι → ℕ → ℝ}

theorem continuousOn_iteratedDeriv_of_cover
    (ha : ∀ i, ∀ s : ℝ, 0 ≤ s → s < r i → Summable fun m => |a i m| * s ^ m)
    (hφ : ∀ i t, |t - t₀ i| < r i → φ t = ∑' m, a i m * (t - t₀ i) ^ m) {S : Set ℝ}
    (hcov : ∀ t ∈ S, ∃ i, |t - t₀ i| < r i) (j : ℕ) : ContinuousOn (iteratedDeriv j φ) S :=
  fun t ht => by
    obtain ⟨i, hi⟩ := hcov t ht
    exact (continuousAt_iteratedDeriv_of_tsum (ha i) (hφ i) j hi).continuousWithinAt

/-- The terms of `A_ρ`, `B_ρ` are dominated by `M (ρ/ε)ʲ` on `[c, d]`. -/
theorem exists_generalizedCKSeries_bound_of_cover [Fintype ι]
    (ha : ∀ i, ∀ s : ℝ, 0 ≤ s → s < r i → Summable fun m => |a i m| * s ^ m)
    (hφ : ∀ i t, |t - t₀ i| < r i → φ t = ∑' m, a i m * (t - t₀ i) ^ m) {c d : ℝ}
    (hcd : c ≤ d) (hcov : ∀ t ∈ Icc c d, ∃ i, |t - t₀ i| < r i) :
    ∃ ε > 0, ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc c d, ∀ ρ' : ℝ, 0 ≤ ρ' → ∀ j,
      ρ' ^ j * |iteratedDeriv j φ t / generalizedCKOrderConst (n + 1) k j| ≤ M * (ρ' / ε) ^ j := by
  obtain ⟨ε, hε, M, hM⟩ := exists_abs_iteratedDeriv_le_of_cover ha hφ hcov
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (by simpa using hM c (left_mem_Icc.2 hcd) 0)
  refine ⟨ε, hε, M, hM0, fun t ht ρ' hρ' j => ?_⟩
  have hPi := generalizedCKOrderConst_pos (Nat.succ_pos n) k j
  have hfac := generalizedCKOrderConst_ge_factorial (Nat.succ_pos n) k j
  have hcj : |iteratedDeriv j φ t / generalizedCKOrderConst (n + 1) k j| ≤ M / ε ^ j := by
    rw [abs_div, abs_of_pos hPi, div_le_iff₀ hPi]
    calc |iteratedDeriv j φ t| ≤ M * (j.factorial / ε ^ j) := hM t ht j
      _ = M / ε ^ j * j.factorial := by ring
      _ ≤ M / ε ^ j * generalizedCKOrderConst (n + 1) k j :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
  calc _ ≤ ρ' ^ j * (M / ε ^ j) := mul_le_mul_of_nonneg_left hcj (by positivity)
    _ = M * (ρ' / ε) ^ j := by rw [div_pow]; ring

end Coeff

/-! ## Theorem 5.4.2 -/

section Main

variable {k : ℕ} {P : CliffordPolynomial (n + 1)}
  {f : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}

/-- **Theorem 5.4.2 for test functions analytic about several centres** [DSS92, II.5.4,
Theorem 5.4.2 and its proof, p. 276], `q = 1`, `p = n + 1`: under the hypotheses of
`generalizedLaurentCoefficient_eq_of_tendsto`, for `φ` given about finitely many centres `tᵢ` by
power series `∑ₘ aᵢₘ (t − tᵢ)ᵐ` with `∑ₘ |aᵢₘ| sᵐ < ∞` for `0 ≤ s < rᵢ`, and the closed tube
`[c, d] × B̄_{ρ₀}` inside the union of the regions `|x₀ − tᵢ| + ‖𝕄‖ |x| < rᵢ`, the flux
`∫_{∂V} ψ dσ f` of `ψ = T_k⁻¹(φ) = ∑_j φ⁽ʲ⁾/Π_j P̃ₖ xʲ` through the tube `(c, d) × B_{ρ₀}` is
`T²(φ)`. -/
theorem generalizedLaurentCoefficient_analytic_cover {ι : Type*} [Fintype ι]
    (hP : P ∈ homogeneousMonogenicSubmodule (n + 1) k) {L : Set ℝ} (hL : IsClosed L)
    (hf : ContDiffOn ℝ 1 (ckCoordinates f) (ckAxisComplement (n + 1) L))
    (hfD : ∀ p ∈ ckAxisComplement (n + 1) L, smoothCKDirac f p = 0) {c d ρ₀ : ℝ} (hcd : c ≤ d)
    (hc : c ∉ L) (hd : d ∉ L) (hρ₀ : 0 < ρ₀) {ρ : ℕ → ℝ} (hρ : ∀ j, 0 < ρ j)
    (hρ0 : Tendsto ρ atTop (𝓝[>] 0))
    {T₁ T₂ : C(Icc c d, ℝ) → EuclideanCliffordCoordinates (n + 1)}
    (h₁ : ∀ θ : C(Icc c d, ℝ), Tendsto (fun j => ρ j ^ (n + k) •
      ∫ t in c..d, IccExtend hcd θ t • tubeCoeffOne P f (ρ j) t) atTop (𝓝 (T₁ θ)))
    (h₂ : ∀ θ : C(Icc c d, ℝ), Tendsto (fun j => ρ j ^ (n + k) •
      ∫ t in c..d, IccExtend hcd θ t • tubeCoeffTwo P f (ρ j) t) atTop (𝓝 (T₂ θ)))
    {φ : ℝ → ℝ} {t₀ r : ι → ℝ} {a : ι → ℕ → ℝ}
    (ha : ∀ i, ∀ s : ℝ, 0 ≤ s → s < r i → Summable fun m => |a i m| * s ^ m)
    (hφ : ∀ i t, |t - t₀ i| < r i → φ t = ∑' m, a i m * (t - t₀ i) ^ m)
    (hKU : Icc c d ×ˢ closedBall (0 : 𝔼) ρ₀ ⊆
      ckTubeChart n ⁻¹' ⋃ i, generalizedCKRegion (n + 1) (t₀ i) (r i)) :
    ∃ hφc : ContinuousOn φ (Icc c d),
      ckTubeFlux (generalizedCKOrderSeriesRight (n + 1) k P φ) f c d ρ₀ =
          T₂ ⟨_, hφc.domRestrict⟩ := by
  have hhom := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  have hfc : ContinuousOn (ckCoordinates f) {p | p.2 ≠ 0} :=
    hf.continuousOn.mono fun p hp => Or.inl hp
  have hUo : IsOpen (⋃ i, generalizedCKRegion (n + 1) (t₀ i) (r i)) :=
    isOpen_iUnion fun i => isOpen_generalizedCKRegion _ _
  -- the points of the closed tube lie in the regions
  have hreg : ∀ t ∈ Icc c d, ∀ x : 𝔼, ‖x‖ ≤ ρ₀ →
      ∃ i, (t, 𝔢 x) ∈ generalizedCKRegion (n + 1) (t₀ i) (r i) := fun t ht x hx => by
    have h : ckTubeChart n (t, x) ∈ ⋃ i, generalizedCKRegion (n + 1) (t₀ i) (r i) :=
      hKU (Set.mk_mem_prod ht (mem_closedBall_zero_iff.2 hx))
    exact mem_iUnion.1 h
  have hcov : ∀ t ∈ Icc c d, ∃ i, |t - t₀ i| < r i := fun t ht => by
    obtain ⟨i, hi⟩ := hreg t ht 0 (by rw [norm_zero]; exact hρ₀.le)
    exact ⟨i, by simpa [generalizedCKRegion] using hi⟩
  -- the Cauchy estimate and its consequences
  obtain ⟨ε, hε, M, hM0, hterm⟩ :=
    exists_generalizedCKSeries_bound_of_cover (n := n) (k := k) ha hφ hcd hcov
  have hgeom : ∀ ρ' : ℝ, 0 ≤ ρ' → ρ' < ε → Summable fun j => M * (ρ' / ε) ^ j :=
    fun ρ' h0 h1 => (summable_geometric_of_lt_one (by positivity)
      ((div_lt_one hε).2 h1)).mul_left M
  have hcontj := continuousOn_iteratedDeriv_of_cover ha hφ hcov
  have hφc : ContinuousOn φ (Icc c d) := by simpa using hcontj 0
  refine ⟨hφc, ?_⟩
  have hAc : ∀ ρ' : ℝ, 0 ≤ ρ' → ρ' < ε →
      ContinuousOn (generalizedCKSeriesEvenCoeff (n + 1) k φ ρ') (Icc c d) := fun ρ' h0 h1 =>
    continuousOn_generalizedCKSeriesEvenCoeff h0 hcontj (hgeom ρ' h0 h1) fun t ht =>
        hterm t ht ρ' h0
  have hBc : ∀ ρ' : ℝ, 0 ≤ ρ' → ρ' < ε →
      ContinuousOn (generalizedCKSeriesOddCoeff (n + 1) k φ ρ') (Icc c d) := fun ρ' h0 h1 =>
    continuousOn_generalizedCKSeriesOddCoeff h0 hcontj (hgeom ρ' h0 h1) fun t ht => hterm t ht ρ' h0
  -- `ψ` on the spheres of small radius
  have hsph : ∀ ρ' : ℝ, 0 < ρ' → ρ' < ε → ρ' ≤ ρ₀ → ∀ t ∈ Icc c d,
      ∀ u : unitSphere (n + 1), generalizedCKOrderSeriesRight (n + 1) k P φ (t, ρ' • 𝔢 u) = ρ' ^ k •
        (generalizedCKSeriesEvenCoeff (n + 1) k φ ρ' t •
            CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P (𝔢 u)) +
          generalizedCKSeriesOddCoeff (n + 1) k φ ρ' t •
            (CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P (𝔢 u)) *
              ι₁ (𝔢 u))) := by
    intro ρ' h0 h1 h2 t ht u
    have hx : ‖ρ' • (u : 𝔼)‖ ≤ ρ₀ := by
      rw [norm_smul, norm_coe_unitSphere, mul_one, Real.norm_eq_abs, abs_of_pos h0]
      exact h2
    obtain ⟨i, hi⟩ := hreg t ht _ hx
    rw [map_smul] at hi
    exact generalizedCKOrderSeriesRight_smul_unit hhom h0.le (𝔢 u)
        (euclideanNormSq_euclideanSpaceEquiv u)
      t (hasSum_generalizedCKOrderAnalytic (k := k) (P := P) (Nat.succ_pos n) (ha i) (hφ i)
          hi).summable
      (Summable.of_nonneg_of_le (fun j => by positivity) (hterm t ht ρ' h0.le)
        (hgeom ρ' h0.le h1))
  -- the flux through the sphere bundle tends to the flux through the tube
  have hlat := (tendsto_ckTubeLateral hL hUo
    ((contDiffOn_ckCoordinates_generalizedCKOrderSeriesRight (k := k) hP ha hφ).of_le
      (by exact_mod_cast le_top))
    (fun p hp => smoothCKRightDirac_generalizedCKOrderSeriesRight hP ha hφ hp) hf hfD hcd hc hd hρ₀
    hKU).comp hρ0
  -- the functionals and the test functions
  set Λ₁ : ℕ → C(Icc c d, ℝ) →L[ℝ] EuclideanCliffordCoordinates (n + 1) := fun j =>
    ρ j ^ (n + k) • tubeTestPairing hcd (continuous_tubeCoeff P hfc (hρ j)).1.continuousOn
    with hΛ₁
  set Λ₂ : ℕ → C(Icc c d, ℝ) →L[ℝ] EuclideanCliffordCoordinates (n + 1) := fun j =>
    ρ j ^ (n + k) • tubeTestPairing hcd (continuous_tubeCoeff P hfc (hρ j)).2.continuousOn
    with hΛ₂
  set ρ' : ℕ → ℝ := fun j => min (ρ j) (ε / 2) with hρ'def
  have hρ'0 : ∀ j, 0 ≤ ρ' j := fun j => le_min (hρ j).le (by positivity)
  have hρ'2 : ∀ j, ρ' j ≤ ε / 2 := fun j => min_le_right _ _
  have hρ'ε : ∀ j, ρ' j < ε := fun j => (hρ'2 j).trans_lt (by linarith)
  set ψ₁ : ℕ → C(Icc c d, ℝ) := fun j => ⟨_, (hAc (ρ' j) (hρ'0 j) (hρ'ε j)).domRestrict⟩
    with hψ₁def
  set ψ₂ : ℕ → C(Icc c d, ℝ) := fun j => -⟨_, (hBc (ρ' j) (hρ'0 j) (hρ'ε j)).domRestrict⟩
    with hψ₂def
  have hρ'lim : Tendsto ρ' atTop (𝓝 0) := by
    have h := (hρ0.mono_right nhdsWithin_le_nhds).min (tendsto_const_nhds (x := ε / 2))
    rwa [min_eq_left (by positivity)] at h
  have hq0 : ∀ j, 0 ≤ ρ' j / ε := fun j => div_nonneg (hρ'0 j) hε.le
  have hq : ∀ j, ρ' j / ε ≤ 1 / 2 := fun j => by
    rw [div_le_iff₀ hε]; linarith [hρ'2 j]
  have hC0 : ∀ j, 0 ≤ 2 * M * (ρ' j / ε) := fun j => by
    have := hq0 j; positivity
  have hlim0 : Tendsto (fun j => 2 * M * (ρ' j / ε)) atTop (𝓝 0) := by
    simpa using (hρ'lim.div_const ε).const_mul (2 * M)
  -- the uniform limits (5.5)–(5.6) of the coefficients
  have hψ₁ : Tendsto ψ₁ atTop (𝓝 ⟨_, hφc.domRestrict⟩) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun j => dist_nonneg) (fun j => ?_) hlim0
    refine (ContinuousMap.dist_le (hC0 j)).2 fun x => ?_
    rw [Real.dist_eq]
    exact abs_generalizedCKSeriesEvenCoeff_sub_le (hρ'0 j) (hq0 j) (hq j)
      (hterm x x.2 (ρ' j) (hρ'0 j))
  have hψ₂ : Tendsto ψ₂ atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun j => dist_nonneg) (fun j => ?_) hlim0
    refine (ContinuousMap.dist_le (hC0 j)).2 fun x => ?_
    rw [Real.dist_eq]
    show |-generalizedCKSeriesOddCoeff (n + 1) k φ (ρ' j) x - 0| ≤ _
    rw [sub_zero, abs_neg]
    exact abs_generalizedCKSeriesOddCoeff_le (hρ'0 j) (hq0 j) (hq j) (hterm x x.2 (ρ' j) (hρ'0 j))
  have h₁' : ∀ θ, Tendsto (fun j => Λ₁ j θ) atTop (𝓝 (T₁ θ)) := fun θ => by
    simpa [hΛ₁, tubeTestPairing_apply] using h₁ θ
  have h₂' : ∀ θ, Tendsto (fun j => Λ₂ j θ) atTop (𝓝 (T₂ θ)) := fun θ => by
    simpa [hΛ₂, tubeTestPairing_apply] using h₂ θ
  have hT := tendsto_add_generalizedLaurent h₁' h₂' hψ₁ hψ₂
  refine tendsto_nhds_unique (hlat.congr' ?_) hT
  have hev : ∀ᶠ j in atTop, ρ j < min (ε / 2) ρ₀ :=
    (hρ0.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds (lt_min (by positivity) hρ₀))
  filter_upwards [hev] with j hj
  have hj1 : ρ j < ε / 2 := hj.trans_le (min_le_left _ _)
  have hj2 : ρ j ≤ ρ₀ := hj.le.trans (min_le_right _ _)
  have hρ'j : ρ' j = ρ j := min_eq_left hj1.le
  have e1 : ψ₁ j = ⟨_, (hAc (ρ j) (hρ j).le (by linarith)).domRestrict⟩ :=
    ContinuousMap.ext fun x => by simp only [hψ₁def, ContinuousMap.coe_mk, hρ'j]
  have e2 : ψ₂ j = -⟨_, (hBc (ρ j) (hρ j).le (by linarith)).domRestrict⟩ :=
    ContinuousMap.ext fun x => by simp only [hψ₂def, ContinuousMap.neg_apply,
      ContinuousMap.coe_mk, hρ'j]
  rw [Function.comp_apply, integral_sphereFlux_ckTubeField_of_smul_unit P hfc hcd (hρ j)
    (hAc (ρ j) (hρ j).le (by linarith)) (hBc (ρ j) (hρ j).le (by linarith))
    (hsph (ρ j) (hρ j) (by linarith) hj2), e1, e2]
  simp only [hΛ₁, hΛ₂, map_neg, sub_eq_add_neg]
  rw [smul_add, smul_neg]
  rfl

end Main

end CliffordAnalysis

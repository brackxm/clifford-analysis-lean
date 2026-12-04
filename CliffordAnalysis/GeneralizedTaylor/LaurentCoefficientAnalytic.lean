/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.LaurentCoefficientEntire
public import CliffordAnalysis.GeneralizedTaylor.CKOrderAnalytic

/-!
# Theorem 5.4.2 for analytic and entire test functions

[DSS92, II.5.4, Theorem 5.4.2 and its proof, p. 276], `q = 1`, `p = n + 1`, in the `(x₀, x)` model.
For `φ(x₀) = ∑ₘ aₘ (x₀ − t₀)ᵐ` with radius of convergence `≥ r`, `ψ = T_k⁻¹(φ)` exists on the region
`|x₀ − t₀| + ‖𝕄‖ |x| < r` (`generalizedCKOrderAnalyticRight`,
`GeneralizedTaylor/CKOrderAnalytic.lean`), and:

* `generalizedCKOrderPoly_pow_sub` — `GCK_k[(x₀ − t₀)ᵐ Pₖ]` is the translate of `GCK_k[x₀ᵐ Pₖ]`.
* `generalizedLaurentCoefficient_analytic` — **Theorem 5.4.2 for analytic `φ`**: under the weak
  limits of `generalizedLaurentCoefficient_eq_of_tendsto`, if the closed tube `[c, d] × B̄_{ρ₀}`
  lies in the region, the flux `∫_{∂V} ψ dσ f` through the tube is `T²(φ)`. The Taylor polynomials
  of `φ` about `t₀` converge to `φ` uniformly on `[c, d]`, `T²` is continuous
  (`exists_generalizedLaurentCoefficient_continuous`),
  their extensions are the partial sums of `GCK_k[φ Pₖ]`, which converge locally uniformly on the
  region, and the tube flux is continuous in the test function
  (`tendsto_ckTubeFlux_of_tendstoLocallyUniformlyOn`).
* `generalizedLaurentCoefficient_entire` — **Theorem 5.4.2 for entire `φ`**: the case `t₀ = 0`
  (`generalizedCKOrderAnalyticRight_zero`), with `r` beyond the compact tube.

## Deviations from the source

The source's `φ` is analytic on a neighbourhood of `K`, `M_r^+(p, k; C)`-valued, and the tube is
any small neighbourhood of `K`; here `φ` is real, given by one power series about `t₀` whose
region of the generalized CK extension contains the closed tube, times one `Pₖ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MeasureTheory Polynomial
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)

theorem generalizedCKOrderPoly_pow_sub {m : ℕ} (k : ℕ) (P : CliffordPolynomial (n + 1)) (t₀ : ℝ)
    (p : ℝ × EuclideanPoint (n + 1)) :
    generalizedCKOrderPoly (n + 1) k m P (fun t => (t - t₀) ^ m) p =
      generalizedCKOrderPoly (n + 1) k m P (fun t => t ^ m) (p.1 - t₀, p.2) :=
  generalizedCKOrderPoly_comp_sub (φ := fun t => t ^ m) m t₀ p

/-- **Theorem 5.4.2 for analytic test functions** [DSS92, II.5.4, Theorem 5.4.2 and its proof,
p. 276], `q = 1`, `p = n + 1`: under the hypotheses of
`generalizedLaurentCoefficient_eq_of_tendsto`, for `φ = ∑ₘ aₘ (x₀ − t₀)ᵐ` with `∑ₘ |aₘ| sᵐ < ∞` for
`0 ≤ s < r` and the closed tube `[c, d] × B̄_{ρ₀}` inside the region `|x₀ − t₀| + ‖𝕄‖ |x| < r`, the
flux `∫_{∂V} ψ dσ f` of `ψ = T_k⁻¹(φ) = GCK_k[φ Pₖ]˜` through the tube `(c, d) × B_{ρ₀}` is `T²(φ)`.
-/
theorem generalizedLaurentCoefficient_analytic {k : ℕ} {P : CliffordPolynomial (n + 1)}
    {f : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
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
    {t₀ r : ℝ} {a : ℕ → ℝ} (ha : ∀ s : ℝ, 0 ≤ s → s < r → Summable fun m => |a m| * s ^ m)
    (hKU : Icc c d ×ˢ closedBall (0 : 𝔼) ρ₀ ⊆ ckTubeChart n ⁻¹' generalizedCKRegion (n + 1) t₀ r) :
    ∃ hφ : ContinuousOn (fun t => ∑' m, a m * (t - t₀) ^ m) (Icc c d),
      ckTubeFlux (generalizedCKOrderAnalyticRight (n + 1) k P t₀ a) f c d ρ₀ =
        T₂ ⟨_, hφ.domRestrict⟩ := by
  obtain ⟨T, hT, hTp, -⟩ := exists_generalizedLaurentCoefficient_continuous hP hL hf hfD hcd
      hc hd hρ₀
    hρ hρ0 h₁ h₂
  -- the Taylor polynomials converge uniformly on `[c, d]`
  have hend : ∀ s, s = c ∨ s = d → |s - t₀| < r := fun s hs => by
    have h := hKU (show (s, (0 : 𝔼)) ∈ Icc c d ×ˢ closedBall (0 : 𝔼) ρ₀ from
      ⟨by rcases hs with rfl | rfl
          · exact left_mem_Icc.2 hcd
          · exact right_mem_Icc.2 hcd, mem_closedBall_self hρ₀.le⟩)
    simpa [generalizedCKRegion, ckTubeChart] using h
  set R : ℝ := max |c - t₀| |d - t₀|
  have hR0 : 0 ≤ R := le_max_of_le_left (abs_nonneg _)
  have hRr : R < r := max_lt (hend c (Or.inl rfl)) (hend d (Or.inr rfl))
  have hbd : ∀ m (t : ℝ), t ∈ Icc c d → ‖a m * (t - t₀) ^ m‖ ≤ |a m| * R ^ m := fun m t ht => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ m) (abs_nonneg _)
    rw [abs_le]
    constructor
    · have := neg_abs_le (c - t₀); have := le_max_left |c - t₀| |d - t₀|; linarith [ht.1]
    · have := le_abs_self (d - t₀); have := le_max_right |c - t₀| |d - t₀|; linarith [ht.2]
  have hU := tendstoUniformlyOn_tsum_nat (ha R hR0 hRr) hbd
  have hφ : ContinuousOn (fun t => ∑' m, a m * (t - t₀) ^ m) (Icc c d) :=
    hU.continuousOn (Frequently.of_forall fun N => by fun_prop)
  refine ⟨hφ, ?_⟩
  set q : ℕ → ℝ[X] := fun M => ∑ m ∈ Finset.range M, C (a m) * (X - C t₀) ^ m with hq
  have hqeval : ∀ M t, (q M).eval t = ∑ m ∈ Finset.range M, a m * (t - t₀) ^ m := fun M t => by
    simp [hq, eval_finsetSum]
  have hqdeg : ∀ M, (q M).natDegree ≤ M := fun M => by
    refine (natDegree_sum_le_of_forall_le _ _ fun m hm => ?_)
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    exact (Finset.mem_range.1 hm).le
  have hθ : Tendsto (fun M => (q M).toContinuousMapOn (Icc c d)) atTop (𝓝 ⟨_, hφ.domRestrict⟩) := by
    rw [ContinuousMap.tendsto_iff_tendstoUniformly]
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe] at hU
    refine (tendstoUniformly_congr (Eventually.of_forall fun M => funext fun t => ?_)).1 hU
    simp [hqeval]
  have hTlim := (T.continuous.tendsto _).comp hθ
  -- the extensions of the Taylor polynomials
  set gs : ℕ → ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun M =>
    generalizedCKOrderPolyRight (n + 1) k (q M).natDegree P fun t => (q M).eval t with hgs
  have hgs' : ∀ M p, ckCoordinates (gs M) p = reverseCoordEquiv (n + 1)
      (∑ m ∈ Finset.range M, a m • 𝔈 (generalizedCKOrderPoly (n + 1) k m P (fun t => (t - t₀) ^ m)
          p)) := by
    intro M p
    have h0 : ∀ j, (q M).natDegree < j → ∀ t, iteratedDeriv j (fun t => (q M).eval t) t = 0 :=
      fun j hj t => by
        rw [iteratedDeriv_polynomial_eval]
        simp [iterate_derivative_eq_zero hj]
    rw [ckCoordinates, hgs]
    dsimp only
    rw [generalizedCKOrderPolyRight, euclideanCliffordCoordinateEquiv_reverse_eq,
      ← generalizedCKOrderPoly_eq_of_le P (hqdeg M) h0]
    simp only [hqeval]
    rw [generalizedCKOrderPoly_comp_sub (φ := fun s => ∑ m ∈ Finset.range M, a m * s ^ m),
      generalizedCKOrderPoly_sum_mul_pow, map_sum]
    simp only [map_smul, generalizedCKOrderPoly_pow_sub]
  have hlimit : ∀ p, ckCoordinates (generalizedCKOrderAnalyticRight (n + 1) k P t₀ a) p =
      reverseCoordEquiv (n + 1) (ckCoordinates (generalizedCKOrderAnalytic (n + 1) k P t₀ a) p) :=
          fun p => by
    rw [ckCoordinates, generalizedCKOrderAnalyticRight,
        euclideanCliffordCoordinateEquiv_reverse_eq]; rfl
  have hconv : TendstoLocallyUniformlyOn (fun M => ckCoordinates (gs M))
      (ckCoordinates (generalizedCKOrderAnalyticRight (n + 1) k P t₀ a)) atTop
          (generalizedCKRegion (n + 1) t₀ r) := by
    have h := (reverseCoordEquiv (n + 1)).toContinuousLinearMap.uniformContinuous
      |>.comp_tendstoLocallyUniformlyOn
        (tendstoLocallyUniformlyOn_generalizedCKOrderAnalytic (k := k) (P := P) (t₀ := t₀)
            (Nat.succ_pos n)
          ha)
    refine (h.congr fun M p _ => ?_).congr_right fun p _ => ?_
    · simp only [Function.comp_apply, hgs']
      simp [ckCoordinates, map_sum]
    · simp only [Function.comp_apply, hlimit]
      rfl
  have hmon := smoothCKMonogenicOnNhd_generalizedCKOrderAnalytic (t₀ := t₀)
    (Nat.succ_le_succ (Nat.zero_le n)) hP ha
  have hgsc : ∀ M, Continuous (ckCoordinates (gs M)) := fun M =>
    (contDiff_ckCoordinates_generalizedCKOrderPolyRight (k := k) (N := (q M).natDegree) (P := P)
      (by simpa [Polynomial.aeval_def] using (q M).contDiff_aeval (𝕜 := ℝ) ∞)).continuous
  have hψc : ContinuousOn (ckCoordinates (generalizedCKOrderAnalyticRight (n + 1) k P t₀ a))
      (generalizedCKRegion (n + 1) t₀ r) := by
    rw [show ckCoordinates (generalizedCKOrderAnalyticRight (n + 1) k P t₀ a) =
        reverseCoordEquiv (n + 1) ∘
      ckCoordinates (generalizedCKOrderAnalytic (n + 1) k P t₀ a) from funext hlimit]
    exact (reverseCoordEquiv (n + 1)).continuous.comp_continuousOn fun p hp =>
      (hmon p hp).1.continuousAt.continuousWithinAt
  have hA : IsOpen (ckAxisComplement (n + 1) L) := by
    have : ckAxisComplement (n + 1) L = {p | p.2 ≠ 0} ∪ {p | p.1 ∈ Lᶜ} := rfl
    rw [this]
    exact (isOpen_ne_fun continuous_snd continuous_const).union
      (hL.isOpen_compl.preimage continuous_fst)
  have hflux := tendsto_ckTubeFlux_of_tendstoLocallyUniformlyOn (isOpen_generalizedCKRegion t₀ r)
    (fun M => (hgsc M).continuousOn) hψc hconv hA hf.continuousOn
    hcd hρ₀ hKU (fun t _ x hx => Or.inl fun h0 => by
      have : x = 0 := (𝔢).injective (by rw [show 𝔢 x = 0 from h0, map_zero])
      rw [this, norm_zero] at hx
      exact hρ₀.ne' hx.symm)
    (fun x _ => ⟨Or.inr hc, Or.inr hd⟩)
  have heq : ∀ M, ckTubeFlux (gs M) f c d ρ₀ = T ((q M).toContinuousMapOn (Icc c d)) :=
    fun M => (hTp (q M)).symm
  rw [← hT]
  exact tendsto_nhds_unique (hflux.congr heq) hTlim

/-- At `t₀ = 0` the analytic extension is the entire one. -/
theorem generalizedCKOrderAnalyticRight_zero (k : ℕ) (P : CliffordPolynomial (n + 1)) (a : ℕ → ℝ) :
    generalizedCKOrderAnalyticRight (n + 1) k P 0 a =
      generalizedCKOrderEntireRight (n + 1) k P a := by
  funext p
  simp [generalizedCKOrderAnalyticRight, generalizedCKOrderEntireRight, generalizedCKOrderAnalytic,
    generalizedCKOrderEntire]

/-- **Theorem 5.4.2 for entire test functions** [DSS92, II.5.4, Theorem 5.4.2 and its proof,
p. 276], `q = 1`, `p = n + 1`: under the hypotheses of `generalizedLaurentCoefficient_eq_of_tendsto`
(the weak limits `T¹`, `T²` against every continuous `θ` on `[c, d]`), for `φ = ∑ₘ aₘ x₀ᵐ`
entire (`∑ₘ |aₘ| Rᵐ < ∞` for every `R`), the flux `∫_{∂V} ψ dσ f` of `ψ = T_k⁻¹(φ) =
GCK_k[φ Pₖ]˜` through the tube `(c, d) × B_{ρ₀}` is `T²(φ)`. -/
theorem generalizedLaurentCoefficient_entire {k : ℕ} {P : CliffordPolynomial (n + 1)}
    {f : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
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
    {a : ℕ → ℝ} (ha : ∀ R : ℝ, Summable fun m => |a m| * R ^ m) :
    ∃ hφ : ContinuousOn (fun t => ∑' m, a m * t ^ m) (Icc c d),
      ckTubeFlux (generalizedCKOrderEntireRight (n + 1) k P a) f c d ρ₀ =
          T₂ ⟨_, hφ.domRestrict⟩ := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : 𝔼) ρ₀)).exists_bound_of_continuousOn
      ((continuous_generalizedCKRegion_fun (n := n + 1) 0).comp continuous_ckTubeChart).continuousOn
  obtain ⟨hφ, h⟩ := generalizedLaurentCoefficient_analytic hP hL hf hfD hcd hc hd hρ₀ hρ hρ0 h₁ h₂
    (t₀ := 0) (r := C + 1) (a := a) (fun s _ _ => ha s) fun p hp =>
      ((le_abs_self _).trans (hC p hp)).trans_lt (lt_add_one C)
  refine ⟨by simpa using hφ, ?_⟩
  rw [← generalizedCKOrderAnalyticRight_zero, h]
  congr 1
  ext t
  simp

end CliffordAnalysis

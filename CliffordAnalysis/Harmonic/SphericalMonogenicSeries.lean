/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.SphericalExpansion

/-!
# Series of inner spherical monogenics

[BDS82, 11.3.6, p. 74]: a series `∑ₖ Pₖ` of inner spherical monogenics of order `k` converging
locally uniformly on a ball about the origin represents a monogenic function there, and it is that
function's Taylor series.

## Main results

* `monogenic_and_taylor_of_tendstoLocallyUniformlyOn` — **the converse of the Taylor expansion**.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- An inner spherical monogenic of order `k` is homogeneous of degree `k`, in coordinates. -/
theorem cliffordCoordinatesL2_realize_smul {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (t : ℝ) (v : 𝔼) :
    cliffordCoordinatesL2 (cliffordPolynomialRealize n P) (t • v) =
      t ^ k • cliffordCoordinatesL2 (cliffordPolynomialRealize n P) v := by
  simp only [cliffordCoordinatesL2, cliffordCoordinates, map_smul,
    cliffordPolynomialRealize_smul_of_mem_homogeneous ((mem_homogeneousMonogenicSubmodule _).1 hP).1]

/-- The `k`-th Taylor term at `0` is homogeneous of degree `k`, in coordinates. -/
theorem cliffordCoordinatesL2_cliffordTaylorTerm_smul (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (k : ℕ) (t : ℝ) (v : 𝔼) :
    cliffordCoordinatesL2 (cliffordTaylorTerm f 0 k) (t • v) =
      t ^ k • cliffordCoordinatesL2 (cliffordTaylorTerm f 0 k) v := by
  simp only [cliffordCoordinatesL2, cliffordCoordinates, map_smul, cliffordTaylorTerm_smul]

/-- **The converse of the Taylor expansion** [BDS82, 11.3.6, p. 74], `n ≥ 2`: if `∑ₖ Pₖ`, `Pₖ ∈ M_k`,
converges locally uniformly on `B(0, R)` to `f`, then `f` is monogenic there and the series is its
Taylor series, `D^k f(0)(x, …, x)/k! = Pₖ(x)`. Monogenicity is Weierstrass' theorem; along each
ray, `∑ tᵏ Pₖ(x)` converges absolutely for small `t`, the terms at a larger `t` being bounded, and
its coefficients are those of the Taylor series (`eq_of_eventually_hasSum_pow_mul`). -/
theorem monogenic_and_taylor_of_tendstoLocallyUniformlyOn (hn : 2 ≤ n) {P : ℕ → CliffordPolynomial n}
    (hP : ∀ k, P k ∈ homogeneousMonogenicSubmodule n k) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {R : ℝ} (hR : 0 < R)
    (hconv : TendstoLocallyUniformlyOn
      (fun N x => ∑ k ∈ Finset.range N, cliffordCoordinatesL2 (cliffordPolynomialRealize n (P k)) x)
      (cliffordCoordinatesL2 f) atTop (ball (0 : 𝔼) R)) :
    (CliffordContDiffOn 2 f ((euclideanSpaceEquiv n).symm ⁻¹' ball 0 R) ∧
      Set.EqOn (smoothDirac f) 0 ((euclideanSpaceEquiv n).symm ⁻¹' ball 0 R)) ∧
    ∀ k, ((k.factorial : ℝ))⁻¹ • cliffordTaylorTerm f 0 k = cliffordPolynomialRealize n (P k) := by
  set e := euclideanSpaceEquiv n
  set Ω : Set (EuclideanPoint n) := e.symm ⁻¹' ball 0 R
  have hΩ : IsOpen Ω := isOpen_ball.preimage e.symm.continuous
  have hΩe : e ⁻¹' Ω = ball 0 R := by ext v; simp [Ω, e]
  -- monogenicity: Weierstrass
  have hmono : CliffordContDiffOn 2 f Ω ∧ Set.EqOn (smoothDirac f) 0 Ω := by
    set F : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n := fun N =>
      cliffordPolynomialRealize n (∑ k ∈ Finset.range N, P k)
    have hF : ∀ N, CliffordContDiffOn 2 (F N) Ω ∧ Set.EqOn (smoothDirac (F N)) 0 Ω := fun N => by
      have hPm : PolynomialMonogenic (∑ k ∈ Finset.range N, P k) := by
        unfold PolynomialMonogenic
        rw [← polynomialDiracLinearMap_apply, map_sum]
        exact Finset.sum_eq_zero fun k _ => by
          rw [polynomialDiracLinearMap_apply]; exact ((mem_homogeneousMonogenicSubmodule _).1 (hP k)).2
      obtain ⟨hs, hd⟩ := polynomialMonogenic_realize_smoothMonogenic hPm
      exact ⟨(hs.cliffordContDiff 2).contDiffOn, fun x _ => by
        change smoothDirac (F N) x = 0
        rw [show F N = _ from rfl, hd]; rfl⟩
    refine smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn hn hΩ (l := atTop)
      (Eventually.of_forall hF) ?_
    rw [hΩe]
    refine hconv.congr fun N v _ => ?_
    simp [F, cliffordCoordinatesL2, cliffordCoordinates, map_sum]
  refine ⟨hmono, fun k => ?_⟩
  set A : ℕ → 𝔼 → EuclideanCliffordCoordinates n := fun k v =>
    cliffordCoordinatesL2 (cliffordPolynomialRealize n (P k)) v
  set B : ℕ → 𝔼 → EuclideanCliffordCoordinates n := fun k v =>
    ((k.factorial : ℝ))⁻¹ • cliffordCoordinatesL2 (cliffordTaylorTerm f 0 k) v
  -- coefficient identity at every point `w` with `‖2 w‖ < R`
  have hkey : ∀ w : 𝔼, ‖(2 : ℝ) • w‖ < R → ∀ k, A k w = B k w := fun w hw => by
    -- the terms at `2 w` are bounded
    have h2 : Tendsto (fun N => ∑ k ∈ Finset.range N, A k ((2 : ℝ) • w)) atTop
        (𝓝 (cliffordCoordinatesL2 f ((2 : ℝ) • w))) :=
      hconv.tendsto_at (mem_ball_zero_iff.2 hw)
    have hterm : Tendsto (fun k => A k ((2 : ℝ) • w)) atTop (𝓝 0) := by
      have := (h2.comp (tendsto_add_atTop_nat 1)).sub h2
      simpa [Finset.sum_range_succ] using this
    obtain ⟨M, hM⟩ := (hterm.norm.bddAbove_range)
    have hAt : ∀ (t : ℝ) k, A k (t • w) = (t / 2) ^ k • A k ((2 : ℝ) • w) := fun t k => by
      rw [show t • w = (t / 2) • ((2 : ℝ) • w) by rw [smul_smul]; congr 1; ring]
      exact cliffordCoordinatesL2_realize_smul (hP k) _ _
    have hBt : ∀ (t : ℝ) k, B k (t • w) = t ^ k • B k w := fun t k => by
      simp only [B, cliffordCoordinatesL2_cliffordTaylorTerm_smul, smul_comm (t ^ k)]
    have hw1 : ‖w‖ < R := by
      rw [norm_smul] at hw; norm_num at hw; linarith [norm_nonneg w]
    have hcoefS : ∀ S, (fun k => A k w S) = (fun k => B k w S) := fun S =>
      eq_of_eventually_hasSum_pow_mul (a := fun k => A k w S) (b := fun k => B k w S) (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
      have ht' : |t| < 1 := by simpa [Real.norm_eq_abs] using ht
      have htw : t • w ∈ ball (0 : 𝔼) R := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
        calc |t| * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht'.le (norm_nonneg w)
          _ < R := by linarith
      -- the series of the `A k (t w)`
      have hsum : Summable fun k => ‖A k (t • w)‖ := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
          ((summable_geometric_of_lt_one (by positivity) (show |t| / 2 < 1 by linarith)).mul_left M)
        rw [hAt, norm_smul, norm_pow, Real.norm_eq_abs, abs_div, abs_two, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM ⟨k, rfl⟩) (by positivity)
      have hA : HasSum (fun k => A k (t • w)) (cliffordCoordinatesL2 f (t • w)) :=
        (hasSum_iff_tendsto_nat_of_summable_norm hsum).2 (hconv.tendsto_at htw)
      have hB := hasSum_cliffordTaylorTerm_of_ball_subset hn hΩ hmono.1 hmono.2 (y₀ := 0) (R := R)
        (by rw [hΩe]) htw
      simp only [sub_zero] at hB
      refine ⟨cliffordCoordinatesL2 f (t • w) S, ?_, ?_⟩
      · refine (Pi.hasSum.1 hA S).congr_fun fun k => ?_
        simp only [A] at hAt ⊢
        rw [cliffordCoordinatesL2_realize_smul (hP k), Pi.smul_apply, smul_eq_mul, mul_comm]
      · refine (Pi.hasSum.1 hB S).congr_fun fun k => ?_
        have := hBt t k
        simp only [B] at this
        rw [this, Pi.smul_apply, smul_eq_mul, mul_comm])
    intro k
    funext S
    exact congrFun (hcoefS S) k
  -- every point, by homogeneity
  funext x
  apply (euclideanCliffordCoordinateEquiv n).injective
  set v := e.symm x
  have hx : x = e v := by simp [v, e]
  obtain ⟨c, hc0, hcv⟩ : ∃ c : ℝ, 0 < c ∧ ‖(2 : ℝ) • (c • v)‖ < R := by
    refine ⟨R / (4 * (‖v‖ + 1)), by positivity, ?_⟩
    rw [smul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : 0 < ‖v‖ + 1 := by positivity
    rw [show 2 * (R / (4 * (‖v‖ + 1))) * ‖v‖ = R / 2 * (‖v‖ / (‖v‖ + 1)) by field_simp; ring]
    have h2 : ‖v‖ / (‖v‖ + 1) < 1 := (div_lt_one h1).2 (by linarith)
    nlinarith [div_nonneg (norm_nonneg v) h1.le]
  have h := hkey (c • v) hcv k
  simp only [A, B, cliffordCoordinatesL2_realize_smul (hP k), cliffordCoordinatesL2_cliffordTaylorTerm_smul,
    smul_comm ((k.factorial : ℝ))⁻¹ (c ^ k)] at h
  have h' := smul_right_injective _ (pow_ne_zero k hc0.ne') h
  simp only [cliffordCoordinatesL2, cliffordCoordinates] at h'
  rw [Pi.smul_apply, map_smul, hx]
  exact h'.symm

end CliffordAnalysis

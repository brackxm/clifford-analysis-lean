/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.SphericalExpansion

/-!
# The kernels `qₖ(u, y)` and `H(u, y)`

[BDS82, 15.8, pp. 132–134]: `qₖ(u, y) = (−1)ᵏ/k! ⟨u, ∇_y⟩ᵏ E(y)`, `E` the Cauchy kernel, the
generalization of `(−1)ᵏ/k! (u d/dζ)ᵏ 1/ζ`, are left and right inner spherical monogenics of order
`k` in `u`;
series `∑ cₖ qₖ(u, y)` with the coefficients of a function holomorphic in `|ζ| < R` converge for
`|u| < R |y|` to functions monogenic in `u`, and `H(u, y) = ∑ qₖ(u, y)/k!`, the analogue of
`e^{u/ζ}/ζ`, is monogenic in `u ∈ ℝⁿ` with `H(0, y) = E(y)`.

## The argument

`qₖ(u, y)` is the `k`-th Taylor term of `E` at `y`, evaluated at `−u`: so `∑ₖ qₖ(u, y) = E(y − u)` on
the ball `|u| < |y|` (`hasSum_cliffordTaylorTerm_of_ball_subset`), each `qₖ(·, y)` is an inner spherical
monogenic (`exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm`), and the normal convergence on
`B̄(y, ρ)`, `ρ < |y|`, with homogeneity gives `|qₖ(u, y)| ≤ M (|u|/ρ)ᵏ`, the form of the source's
estimate used. Monogenicity of the sums is Weierstrass' theorem.

## Main results

* `laurentKernel`, `exists_laurentKernel_eq_realize`, `hasSum_laurentKernel` — **`qₖ`**, inner
  spherical monogenics in `u`, summing to `E(y − u)`.
* `exists_norm_laurentKernel_le` — `|qₖ(u, y)| ≤ M (|u|/ρ)ᵏ`, `ρ < |y|`.
* `summable_smul_laurentKernel`, `laurentSeries_monogenic` — **the Proposition 15.8.2**, through
  `exists_laurentSeries_partialSum`.
* `laurentExpKernel`, `laurentSeries_inv_factorial_monogenic`, `laurentExpKernel_zero_left` —
  **`H(u, y)`**, monogenic in `u`, `H(0, y) = E(y)`.
* `isOuterSphericalMonogenic_laurentKernelFun` — **`qₖ(u, ·)` is an outer spherical monogenic of
  order `k`**: `D^k E(y)(v, …, v) = ∂_vᵏ E(y)` (`iteratedFDeriv_const_eq_dirDerivIter`), `D` commutes
  with `∂_v` by the symmetry of second derivatives (`diracCoord_fderiv_apply`), and homogeneity from
  the coefficients of `τ ↦ E(t y − τ u)` (`laurentKernel_smul_right`).
* `laurentKernel_smoothRightMonogenic`, `laurentSeries_smoothRightDirac` — **right monogenicity** in
  `u`, through reversion: `E` and so its Taylor terms are reversion-invariant
  (`cliffordTaylorTerm_smoothReverse`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The Cauchy kernel is `C²` off the origin. -/
theorem cliffordContDiffOn_cauchyKernel : CliffordContDiffOn 2 (cauchyKernel n) {0}ᶜ := fun x hx =>
  ((cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel hx)).of_le (by simp)).contDiffWithinAt

/-- The Cauchy kernel is monogenic off the origin. -/
theorem eqOn_smoothDirac_cauchyKernel : Set.EqOn (smoothDirac (cauchyKernel n)) 0 {0}ᶜ :=
  fun _ hx => smoothDirac_cauchyKernel hx

/-- **The kernels** `qₖ(u, y) = (−1)ᵏ/k! ⟨u, ∇_y⟩ᵏ E(y) = D^k E(y)(−u, …, −u)/k!` [BDS82, 15.8.1, p. 132],
in coordinates, `E` the Cauchy kernel. -/
def laurentKernel (n k : ℕ) (u y : EuclideanSpace ℝ (Fin n)) : EuclideanCliffordCoordinates n :=
  ((k.factorial : ℝ))⁻¹ • cliffordCoordinatesL2 (cliffordTaylorTerm (cauchyKernel n) y k) (-u)

/-- `B(y, |y|)` misses the origin. -/
theorem ball_norm_subset_compl_zero (y : 𝔼) :
    ball y ‖y‖ ⊆ euclideanSpaceEquiv n ⁻¹' ({0}ᶜ : Set (EuclideanPoint n)) := by
  intro z hz h0
  have hz0 : z = 0 := (euclideanSpaceEquiv n).injective (by simpa using h0)
  rw [hz0, mem_ball, dist_comm, dist_zero_right] at hz
  exact lt_irrefl _ hz

/-- **`∑ₖ qₖ(u, y) = E(y − u)`** for `|u| < |y|`: the Taylor series of `E` at `y`, on the largest ball
about `y` in its domain. -/
theorem hasSum_laurentKernel (hn : 2 ≤ n) {u y : 𝔼} (hu : ‖u‖ < ‖y‖) :
    HasSum (fun k => laurentKernel n k u y) (cliffordCoordinatesL2 (cauchyKernel n) (y - u)) := by
  have h := hasSum_cliffordTaylorTerm_of_ball_subset hn isOpen_compl_singleton
    cliffordContDiffOn_cauchyKernel eqOn_smoothDirac_cauchyKernel (ball_norm_subset_compl_zero y)
    (x := y - u) (by rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hu)
  simpa [laurentKernel, sub_sub_cancel_left] using h

/-- **`qₖ(·, y)` is an inner spherical monogenic of order `k`** [BDS82, 15.8.1, p. 132], `n ≥ 2`, `y ≠ 0`:
the Taylor terms of a monogenic function are (`exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm`). -/
theorem exists_laurentKernel_eq_realize (hn : 2 ≤ n) {y : 𝔼} (hy : y ≠ 0) (k : ℕ) :
    ∃ Q ∈ homogeneousMonogenicSubmodule n k, ∀ u : 𝔼,
      laurentKernel n k u y = cliffordCoordinatesL2 (cliffordPolynomialRealize n Q) u := by
  obtain ⟨Q, hQ, hQf⟩ := exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm hn
    isOpen_compl_singleton cliffordContDiffOn_cauchyKernel eqOn_smoothDirac_cauchyKernel
    (y₀ := y) (by simpa using hy) k
  refine ⟨(((k.factorial : ℝ))⁻¹ * (-1) ^ k) • Q, Submodule.smul_mem _ _ hQ, fun u => ?_⟩
  have hhom := cliffordPolynomialRealize_smul_of_mem_homogeneous
    ((mem_homogeneousMonogenicSubmodule _).1 hQ).1 (-1) (euclideanSpaceEquiv n u)
  simp only [laurentKernel, cliffordCoordinatesL2, cliffordCoordinates, ← hQf, map_smul, map_neg,
    Pi.smul_apply]
  rw [show -(euclideanSpaceEquiv n u) = (-1 : ℝ) • euclideanSpaceEquiv n u by simp, hhom, map_smul,
    smul_smul]

/-- `qₖ(c u, y) = cᵏ qₖ(u, y)`. -/
theorem laurentKernel_smul (hn : 2 ≤ n) {y : 𝔼} (hy : y ≠ 0) (k : ℕ) (c : ℝ) (u : 𝔼) :
    laurentKernel n k (c • u) y = c ^ k • laurentKernel n k u y := by
  obtain ⟨Q, hQ, hQu⟩ := exists_laurentKernel_eq_realize hn hy k
  rw [hQu, hQu]
  simp only [cliffordCoordinatesL2, cliffordCoordinates, map_smul,
    cliffordPolynomialRealize_smul_of_mem_homogeneous ((mem_homogeneousMonogenicSubmodule _).1 hQ).1]

/-- **The estimate** `|qₖ(u, y)| ≤ M (|u|/ρ)ᵏ` for `ρ < |y|` [BDS82, 15.8.1, p. 133, in this form]: the
Taylor series converges normally on `B̄(y, ρ)` (`exists_summable_norm_cliffordTaylorTerm_le`), and
`qₖ(·, y)` is homogeneous of degree `k`. -/
theorem exists_norm_laurentKernel_le (hn : 2 ≤ n) {y : 𝔼} (hy : y ≠ 0) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ < ‖y‖) : ∃ M, ∀ k (u : 𝔼), ‖laurentKernel n k u y‖ ≤ M * (‖u‖ / ρ) ^ k := by
  obtain ⟨C, hC, hCb⟩ := exists_summable_norm_cliffordTaylorTerm_le hn isOpen_compl_singleton
    cliffordContDiffOn_cauchyKernel eqOn_smoothDirac_cauchyKernel (ball_norm_subset_compl_zero y) hρ
  obtain ⟨M, hM⟩ := hC.tendsto_atTop_zero.bddAbove_range
  refine ⟨M, fun k u => ?_⟩
  obtain ⟨v, hv, huv⟩ : ∃ v : 𝔼, ‖v‖ ≤ ρ ∧ u = (‖u‖ / ρ) • v := by
    by_cases hu : u = 0
    · exact ⟨0, by simp [hρ0.le], by simp [hu]⟩
    · refine ⟨(ρ / ‖u‖) • u, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ0.le (norm_nonneg _)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.2 hu)]
      · rw [smul_smul, div_mul_div_comm, mul_comm ‖u‖ ρ, div_self (mul_ne_zero hρ0.ne'
          (norm_ne_zero_iff.2 hu)), one_smul]
  have hq : ‖laurentKernel n k v y‖ ≤ M := by
    have h := hCb k (y - v) ?_
    · rw [sub_sub_cancel_left] at h
      exact h.trans (hM ⟨k, rfl⟩)
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    exact hv
  rw [huv, laurentKernel_smul hn hy, norm_smul, norm_pow, Real.norm_of_nonneg
    (div_nonneg (norm_nonneg _) hρ0.le), mul_comm]
  have hk : 0 ≤ (‖u‖ / ρ) ^ k := pow_nonneg (div_nonneg (norm_nonneg _) hρ0.le) k
  rw [← huv]
  exact mul_le_mul_of_nonneg_right hq hk

/-- `∑ₖ qₖ(u, y)/k!` converges for every `u`, `y ≠ 0`. -/
theorem summable_laurentKernel_div_factorial (hn : 2 ≤ n) {y : 𝔼} (hy : y ≠ 0) (u : 𝔼) :
    Summable fun k => ((k.factorial : ℝ))⁻¹ • laurentKernel n k u y := by
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  obtain ⟨M, hM⟩ := exists_norm_laurentKernel_le hn hy (half_pos hy0) (half_lt_self hy0)
  refine Summable.of_norm_bounded (((Real.summable_pow_div_factorial (‖u‖ / (‖y‖ / 2))).mul_left M))
    fun k => ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm, ← mul_div_assoc, div_eq_mul_inv,
    mul_assoc]
  exact mul_le_mul_of_nonneg_right (hM k u) (by positivity) |>.trans_eq (by ring)

/-- `qₖ(0, y) = 0` for `k ≠ 0`. -/
theorem laurentKernel_zero_left {y : 𝔼} (hn : 2 ≤ n) (hy : y ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    laurentKernel n k 0 y = 0 := by
  have h := laurentKernel_smul hn hy k 0 0
  rwa [zero_smul, zero_pow hk, zero_smul] at h

/-- **The function** `H(u, y) = ∑ₖ qₖ(u, y)/k!` [BDS82, 15.8.3, p. 134], in coordinates, the analogue of
`e^{u/ζ}/ζ`. -/
def laurentExpKernel (n : ℕ) (u y : EuclideanSpace ℝ (Fin n)) : EuclideanCliffordCoordinates n :=
  ∑' k, ((k.factorial : ℝ))⁻¹ • laurentKernel n k u y

/-- `q₀(0, y) = E(y)`. -/
theorem laurentKernel_zero_zero (hn : 2 ≤ n) {y : 𝔼} (hy : y ≠ 0) :
    laurentKernel n 0 0 y = cliffordCoordinatesL2 (cauchyKernel n) y := by
  have h := hasSum_laurentKernel hn (u := 0) (y := y) (by simpa using norm_pos_iff.2 hy)
  rw [sub_zero] at h
  rw [← h.tsum_eq, tsum_eq_single 0 fun k hk => laurentKernel_zero_left hn hy hk]

/-- **`H(0, y) = E(y)`** [BDS82, 15.8.4, p. 134]. -/
theorem laurentExpKernel_zero_left (hn : 2 ≤ n) {y : 𝔼} (hy : y ≠ 0) :
    laurentExpKernel n 0 y = cliffordCoordinatesL2 (cauchyKernel n) y := by
  rw [laurentExpKernel, tsum_eq_single 0 fun k hk => by rw [laurentKernel_zero_left hn hy hk, smul_zero],
    Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, laurentKernel_zero_zero hn hy]

/-- `x ↦ ∑ₖ cₖ qₖ(x, y)`, as a Clifford-valued function. -/
def laurentSeries (n : ℕ) (c : ℕ → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x => (euclideanCliffordCoordinateEquiv n).symm
    (∑' k, c k • laurentKernel n k ((euclideanSpaceEquiv n).symm x) y)

/-- The coordinates of `laurentSeries`. -/
theorem cliffordCoordinatesL2_laurentSeries (c : ℕ → ℝ) (y u : 𝔼) :
    cliffordCoordinatesL2 (laurentSeries n c y) u = ∑' k, c k • laurentKernel n k u y := by
  simp [laurentSeries, cliffordCoordinatesL2, cliffordCoordinates]

/-- **`∑ₖ cₖ qₖ(u, y)` converges for `|u| < R |y|`** [BDS82, 15.8.2, Proposition, p. 133], `n ≥ 2`, `y ≠ 0`,
when `∑ |cₖ| rᵏ` converges for every `r < R`, as for the Taylor coefficients of a function holomorphic
in `|ζ| < R`. -/
theorem summable_smul_laurentKernel (hn : 2 ≤ n) {c : ℕ → ℝ} {R : ℝ}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => |c k| * r ^ k) {y : 𝔼} (hy : y ≠ 0) {u : 𝔼}
    (hu : ‖u‖ < R * ‖y‖) : Summable fun k => c k • laurentKernel n k u y := by
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hR : 0 < R := pos_of_mul_pos_left ((norm_nonneg u).trans_lt hu) hy0.le
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_between (show ‖u‖ / R < ‖y‖ by rwa [div_lt_iff₀ hR, mul_comm])
  have hρ0 : 0 < ρ := (div_nonneg (norm_nonneg _) hR.le).trans_lt hρ1
  obtain ⟨M, hM⟩ := exists_norm_laurentKernel_le hn hy hρ0 hρ2
  have hr : ‖u‖ / ρ < R := by rwa [div_lt_iff₀ hρ0, mul_comm, ← div_lt_iff₀ hR]
  refine Summable.of_norm_bounded ((hc _ (by positivity) hr).mul_left M) fun k => ?_
  rw [norm_smul, Real.norm_eq_abs]
  calc |c k| * ‖laurentKernel n k u y‖ ≤ |c k| * (M * (‖u‖ / ρ) ^ k) :=
        mul_le_mul_of_nonneg_left (hM k u) (abs_nonneg _)
    _ = M * (|c k| * (‖u‖ / ρ) ^ k) := by ring

/-- **The partial sums of `∑ₖ cₖ qₖ(·, y)`** are realizations of monogenic polynomials converging
locally uniformly on `|u| < R |y|`, `n ≥ 2`, `y ≠ 0`, when `∑ |cₖ| rᵏ` converges for every `r < R`. -/
theorem exists_laurentSeries_partialSum (hn : 2 ≤ n) {c : ℕ → ℝ} {R : ℝ}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => |c k| * r ^ k) {y : 𝔼} (hy : y ≠ 0) :
    ∃ F : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n,
      (∀ N, CliffordContDiffOn 2 (F N) Set.univ ∧ ∀ x, smoothDirac (F N) x = 0) ∧
      (∀ N u, cliffordCoordinatesL2 (F N) u = ∑ k ∈ Finset.range N, c k • laurentKernel n k u y) ∧
      TendstoLocallyUniformlyOn (fun N => cliffordCoordinatesL2 (F N))
        (cliffordCoordinatesL2 (laurentSeries n c y)) atTop (Metric.ball 0 (R * ‖y‖)) := by
  choose Q hQ hQu using exists_laurentKernel_eq_realize hn hy
  set F : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n := fun N =>
    cliffordPolynomialRealize n (∑ k ∈ Finset.range N, c k • Q k)
  have hFc : ∀ N u, cliffordCoordinatesL2 (F N) u =
      ∑ k ∈ Finset.range N, c k • laurentKernel n k u y := fun N u => by
    simp only [F, hQu, cliffordCoordinatesL2, cliffordCoordinates, map_sum, map_smul,
      Finset.sum_apply, Pi.smul_apply]
  refine ⟨F, fun N => ?_, hFc, ?_⟩
  · have hP : PolynomialMonogenic (∑ k ∈ Finset.range N, c k • Q k) := by
      unfold PolynomialMonogenic
      rw [← polynomialDiracLinearMap_apply, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [LinearMap.map_smul_of_tower, polynomialDiracLinearMap_apply,
        ((mem_homogeneousMonogenicSubmodule _).1 (hQ k)).2, smul_zero]
    obtain ⟨hs, hd⟩ := polynomialMonogenic_realize_smoothMonogenic hP
    exact ⟨(hs.cliffordContDiff 2).contDiffOn, fun x => by
      rw [show F N = _ from rfl, hd]; rfl⟩
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hKB hK
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  obtain ⟨r', hr'1, hKr'⟩ := exists_lt_subset_ball hK.isClosed hKB
  rcases K.eq_empty_or_nonempty with hKe | ⟨u₀, hu₀⟩
  · rw [hKe]; exact tendstoUniformlyOn_empty
  have hr'0 : 0 ≤ r' := (norm_nonneg u₀).trans (mem_ball_zero_iff.1 (hKr' hu₀)).le
  have hR : 0 < R := pos_of_mul_pos_left (hr'0.trans_lt hr'1) hy0.le
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_between (show r' / R < ‖y‖ by rwa [div_lt_iff₀ hR, mul_comm])
  have hρ0 : 0 < ρ := (div_nonneg hr'0 hR.le).trans_lt hρ1
  obtain ⟨M, hM⟩ := exists_norm_laurentKernel_le hn hy hρ0 hρ2
  have hM0 : 0 ≤ M := (norm_nonneg _).trans ((hM 0 0).trans (by simp))
  have hr : r' / ρ < R := by rwa [div_lt_iff₀ hρ0, mul_comm, ← div_lt_iff₀ hR]
  have hU := tendstoUniformlyOn_tsum_nat ((hc _ (by positivity) hr).mul_left M)
    (s := closedBall (0 : 𝔼) r') (f := fun k u => c k • laurentKernel n k u y) fun k u hu => by
      rw [norm_smul, Real.norm_eq_abs]
      have hu' : ‖u‖ ≤ r' := by simpa using hu
      calc |c k| * ‖laurentKernel n k u y‖ ≤ |c k| * (M * (‖u‖ / ρ) ^ k) :=
            mul_le_mul_of_nonneg_left (hM k u) (abs_nonneg _)
        _ ≤ |c k| * (M * (r' / ρ) ^ k) := by gcongr
        _ = M * (|c k| * (r' / ρ) ^ k) := by ring
  refine (hU.mono (hKr'.trans ball_subset_closedBall)).congr ?_ |>.congr_right ?_
  · exact Eventually.of_forall fun N u _ => (hFc N u).symm
  · intro u _
    exact (cliffordCoordinatesL2_laurentSeries c y u).symm

/-- **and its sum is monogenic in `u` there** [BDS82, 15.8.2, Proposition, p. 133]: the partial sums are
realizations of monogenic polynomials and converge locally uniformly (Weierstrass,
`smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn`). -/
theorem laurentSeries_monogenic (hn : 2 ≤ n) {c : ℕ → ℝ} {R : ℝ}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => |c k| * r ^ k) {y : 𝔼} (hy : y ≠ 0) :
    CliffordContDiffOn 2 (laurentSeries n c y)
        ((euclideanSpaceEquiv n).symm ⁻¹' Metric.ball 0 (R * ‖y‖)) ∧
      Set.EqOn (smoothDirac (laurentSeries n c y)) 0
        ((euclideanSpaceEquiv n).symm ⁻¹' Metric.ball 0 (R * ‖y‖)) := by
  obtain ⟨F, hFm, -, hlim⟩ := exists_laurentSeries_partialSum hn hc hy
  refine smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn hn
    (isOpen_ball.preimage (euclideanSpaceEquiv n).symm.continuous) (l := atTop)
    (Eventually.of_forall fun N => ⟨ContDiffOn.mono (hFm N).1 (Set.subset_univ _),
      fun x _ => (hFm N).2 x⟩) ?_
  convert hlim using 1
  ext u; simp

/-- `H(·, y)` is the series with `cₖ = 1/k!`. -/
theorem cliffordCoordinatesL2_laurentSeries_inv_factorial (y u : 𝔼) :
    cliffordCoordinatesL2 (laurentSeries n (fun k => ((k.factorial : ℝ))⁻¹) y) u =
      laurentExpKernel n u y :=
  cliffordCoordinatesL2_laurentSeries _ y u

/-- **`H(·, y)` is monogenic on `ℝⁿ`** [BDS82, 15.8.3, p. 134], `n ≥ 2`, `y ≠ 0`: `∑ rᵏ/k!` converges for
every `r`. -/
theorem laurentSeries_inv_factorial_monogenic (hn : 2 ≤ n) {y : 𝔼} (hy : y ≠ 0) :
    CliffordContDiffOn 2 (laurentSeries n (fun k => ((k.factorial : ℝ))⁻¹) y) Set.univ ∧
      Set.EqOn (smoothDirac (laurentSeries n (fun k => ((k.factorial : ℝ))⁻¹) y)) 0 Set.univ := by
  set e := euclideanSpaceEquiv n
  have hc : ∀ R : ℝ, ∀ r, 0 ≤ r → r < R →
      Summable fun k => |((k.factorial : ℝ))⁻¹| * r ^ k := fun R r _ _ => by
    simpa [abs_inv, div_eq_inv_mul] using Real.summable_pow_div_factorial r
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hloc : ∀ x : EuclideanPoint n, ∃ R, x ∈ e.symm ⁻¹' Metric.ball 0 (R * ‖y‖) := fun x =>
    ⟨(‖e.symm x‖ + 1) / ‖y‖, by simp [div_mul_cancel₀ _ hy0.ne']⟩
  refine ⟨fun x _ => ?_, fun x _ => ?_⟩
  · obtain ⟨R, hR⟩ := hloc x
    exact ((laurentSeries_monogenic hn (hc R) hy).1.contDiffAt
      ((isOpen_ball.preimage e.symm.continuous).mem_nhds hR)).contDiffWithinAt
  · obtain ⟨R, hR⟩ := hloc x
    exact (laurentSeries_monogenic hn (hc R) hy).2 hR

/-! ## Right monogenicity -/

/-- Reversion on coordinates, a continuous linear equivalence. -/
def reverseCoordEquiv (n : ℕ) : EuclideanCliffordCoordinates n ≃L[ℝ] EuclideanCliffordCoordinates n :=
  ((euclideanCliffordCoordinateEquiv n).symm ≪≫ₗ
    LinearEquiv.ofInvolutive (CliffordAlgebra.reverse (Q := euclideanQuadraticForm n))
      (fun a => CliffordAlgebra.reverse_reverse a) ≪≫ₗ
    euclideanCliffordCoordinateEquiv n).toContinuousLinearEquiv

theorem reverseCoordEquiv_euclideanCliffordCoordinateEquiv (a : EuclideanCliffordAlgebra n) :
    reverseCoordEquiv n (euclideanCliffordCoordinateEquiv n a) =
      euclideanCliffordCoordinateEquiv n (CliffordAlgebra.reverse a) := by
  show euclideanCliffordCoordinateEquiv n (CliffordAlgebra.reverse
    ((euclideanCliffordCoordinateEquiv n).symm (euclideanCliffordCoordinateEquiv n a))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem reverseCoordEquiv_reverseCoordEquiv (a : EuclideanCliffordCoordinates n) :
    reverseCoordEquiv n (reverseCoordEquiv n a) = a := by
  obtain ⟨a, rfl⟩ := (euclideanCliffordCoordinateEquiv n).surjective a
  rw [reverseCoordEquiv_euclideanCliffordCoordinateEquiv,
    reverseCoordEquiv_euclideanCliffordCoordinateEquiv, CliffordAlgebra.reverse_reverse]

/-- **Taylor terms commute with reversion**: iterated derivatives commute with a continuous linear
equivalence on the left, without smoothness (`ContinuousLinearEquiv.iteratedFDeriv_comp_left`). -/
theorem cliffordTaylorTerm_smoothReverse (f : EuclideanPoint n → EuclideanCliffordAlgebra n) (y : 𝔼)
    (k : ℕ) : cliffordTaylorTerm (smoothReverse f) y k = smoothReverse (cliffordTaylorTerm f y k) := by
  have hc : cliffordCoordinatesL2 (smoothReverse f) = reverseCoordEquiv n ∘ cliffordCoordinatesL2 f := by
    funext u; simp [reverseCoordEquiv, cliffordCoordinatesL2, cliffordCoordinates, smoothReverse]; rfl
  funext x
  simp only [cliffordTaylorTerm, smoothReverse, hc, ContinuousLinearEquiv.iteratedFDeriv_comp_left,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
  simp [reverseCoordEquiv]; rfl

/-- The Taylor terms of the Cauchy kernel are reversion-invariant, as `E` is. -/
theorem smoothReverse_cliffordTaylorTerm_cauchyKernel (y : 𝔼) (k : ℕ) :
    smoothReverse (cliffordTaylorTerm (cauchyKernel n) y k) = cliffordTaylorTerm (cauchyKernel n) y k := by
  rw [← cliffordTaylorTerm_smoothReverse, smoothReverse_cauchyKernel]

/-- `qₖ(·, y)` is the realization of an inner spherical monogenic invariant under reversion. -/
theorem exists_laurentKernel_eq_realize_smoothReverse (hn : 2 ≤ n) {y : 𝔼} (hy : y ≠ 0) (k : ℕ) :
    ∃ Q ∈ homogeneousMonogenicSubmodule n k, (∀ u : 𝔼,
      laurentKernel n k u y = cliffordCoordinatesL2 (cliffordPolynomialRealize n Q) u) ∧
        smoothReverse (cliffordPolynomialRealize n Q) = cliffordPolynomialRealize n Q := by
  obtain ⟨Q, hQ, hQf⟩ := exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm hn
    isOpen_compl_singleton cliffordContDiffOn_cauchyKernel eqOn_smoothDirac_cauchyKernel
    (y₀ := y) (by simpa using hy) k
  refine ⟨(((k.factorial : ℝ))⁻¹ * (-1) ^ k) • Q, Submodule.smul_mem _ _ hQ, fun u => ?_, ?_⟩
  · have hhom := cliffordPolynomialRealize_smul_of_mem_homogeneous
      ((mem_homogeneousMonogenicSubmodule _).1 hQ).1 (-1) (euclideanSpaceEquiv n u)
    simp only [laurentKernel, cliffordCoordinatesL2, cliffordCoordinates, ← hQf, map_smul, map_neg,
      Pi.smul_apply]
    rw [show -(euclideanSpaceEquiv n u) = (-1 : ℝ) • euclideanSpaceEquiv n u by simp, hhom, map_smul,
      smul_smul]
  · funext x
    have h := congrFun (smoothReverse_cliffordTaylorTerm_cauchyKernel (n := n) y k) x
    rw [← hQf] at h
    simp only [smoothReverse] at h ⊢
    rw [map_smul, Pi.smul_apply, map_smul, h]

/-- **`qₖ(·, y)` is left and right monogenic** [BDS82, 15.8.1, pp. 132–133], `n ≥ 2`, `y ≠ 0`. -/
theorem laurentKernel_smoothRightMonogenic (hn : 2 ≤ n) {y : 𝔼} (hy : y ≠ 0) (k : ℕ) :
    ∃ Q ∈ homogeneousMonogenicSubmodule n k, (∀ u : 𝔼,
      laurentKernel n k u y = cliffordCoordinatesL2 (cliffordPolynomialRealize n Q) u) ∧
        SmoothMonogenic (cliffordPolynomialRealize n Q) ∧
          SmoothRightMonogenicOnNhd (cliffordPolynomialRealize n Q) Set.univ := by
  obtain ⟨Q, hQ, hQu, hrev⟩ := exists_laurentKernel_eq_realize_smoothReverse hn hy k
  have hm := polynomialMonogenic_realize_smoothMonogenic ((mem_homogeneousMonogenicSubmodule _).1 hQ).2
  refine ⟨Q, hQ, hQu, hm, fun x _ => ?_⟩
  rw [smoothRightMonogenicAt_iff_smoothMonogenicAt_smoothReverse, hrev]
  exact hm.smoothMonogenicAt x

/-- `qₖ(u, y)` is reversion-invariant. -/
theorem reverseCoordEquiv_laurentKernel (k : ℕ) (u y : 𝔼) :
    reverseCoordEquiv n (laurentKernel n k u y) = laurentKernel n k u y := by
  have hc : cliffordCoordinatesL2 (cliffordTaylorTerm (cauchyKernel n) y k) =
      reverseCoordEquiv n ∘ cliffordCoordinatesL2 (cliffordTaylorTerm (cauchyKernel n) y k) := by
    conv_lhs => rw [← smoothReverse_cliffordTaylorTerm_cauchyKernel (n := n) y k]
    funext v
    simp [reverseCoordEquiv, cliffordCoordinatesL2, cliffordCoordinates, smoothReverse]; rfl
  rw [laurentKernel, map_smul]
  congr 1
  exact (congrFun hc (-u)).symm

/-- `∑ cₖ qₖ(·, y)` is reversion-invariant. -/
theorem smoothReverse_laurentSeries (c : ℕ → ℝ) (y : 𝔼) :
    smoothReverse (laurentSeries n c y) = laurentSeries n c y := by
  funext x
  apply (euclideanCliffordCoordinateEquiv n).injective
  have h := (reverseCoordEquiv n).map_tsum (L := SummationFilter.unconditional ℕ)
    (f := fun k => c k • laurentKernel n k ((euclideanSpaceEquiv n).symm x) y)
  simp only [map_smul, reverseCoordEquiv_laurentKernel] at h
  have e1 : euclideanCliffordCoordinateEquiv n (smoothReverse (laurentSeries n c y) x) =
      reverseCoordEquiv n (∑' k, c k • laurentKernel n k ((euclideanSpaceEquiv n).symm x) y) := rfl
  rw [e1, h]
  simp [laurentSeries]

/-- **and right monogenic in `u`** [BDS82, 15.8.2, Proposition, p. 133]: `D_r g = (D g)^~` for the
reversion-invariant `g`. -/
theorem laurentSeries_smoothRightDirac (hn : 2 ≤ n) {c : ℕ → ℝ} {R : ℝ}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => |c k| * r ^ k) {y : 𝔼} (hy : y ≠ 0) :
    Set.EqOn (smoothRightDirac (laurentSeries n c y)) 0
      ((euclideanSpaceEquiv n).symm ⁻¹' Metric.ball 0 (R * ‖y‖)) := by
  obtain ⟨h2, hD⟩ := laurentSeries_monogenic hn hc hy
  intro x hx
  have hΩ : IsOpen ((euclideanSpaceEquiv n).symm ⁻¹' Metric.ball (0 : 𝔼) (R * ‖y‖)) :=
    isOpen_ball.preimage (euclideanSpaceEquiv n).symm.continuous
  have hd : DifferentiableAt ℝ (cliffordCoordinates (laurentSeries n c y)) x :=
    (h2.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)
  rw [← smoothReverse_laurentSeries c y, ← reverse_smoothDirac_apply hd, hD hx]
  simp

/-! ## Monogenicity in `y` -/

section DirDeriv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- `h ↦ (z ↦ Dh(z) v)`, the directional derivative. -/
def dirDerivIter (v : E) (k : ℕ) (f : E → F) : E → F :=
  (fun g : E → F => fun z => fderiv ℝ g z v)^[k] f

/-- Unfolding one step of the iteration. -/
theorem dirDerivIter_succ (v : E) (k : ℕ) (f : E → F) :
    dirDerivIter v (k + 1) f = dirDerivIter v k (fun z => fderiv ℝ f z v) := by
  simp [dirDerivIter, Function.iterate_succ_apply]

/-- A directional derivative of a smooth function is smooth. -/
theorem contDiffAt_fderiv_apply {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) (v : E) :
    ContDiffAt ℝ ∞ (fun z => fderiv ℝ f z v) x :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

/-- **`D^k f(x)(v, …, v) = ∂_vᵏ f(x)`** for `f` smooth at `x`. -/
theorem iteratedFDeriv_const_eq_dirDerivIter {v : E} :
    ∀ (k : ℕ) {f : E → F} {x : E}, ContDiffAt ℝ ∞ f x →
      iteratedFDeriv ℝ k f x (fun _ => v) = dirDerivIter v k f x
  | 0, f, x, _ => by simp [dirDerivIter]
  | k + 1, f, x, hf => by
      rw [iteratedFDeriv_succ_apply_right, dirDerivIter_succ]
      have hfd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (m := ∞) (by simp)
      have hc := (ContinuousLinearMap.apply ℝ F v).iteratedFDeriv_comp_left hfd
        (i := k) (by exact_mod_cast le_top)
      have h1 : iteratedFDeriv ℝ k (fderiv ℝ f) x (Fin.init fun _ => v) (v : E) =
          iteratedFDeriv ℝ k ((ContinuousLinearMap.apply ℝ F v) ∘ fderiv ℝ f) x (fun _ => v) := by
        rw [hc]; rfl
      refine h1.trans ?_
      exact iteratedFDeriv_const_eq_dirDerivIter k (contDiffAt_fderiv_apply hf v)

end DirDeriv


/-- The Dirac operator on coordinate functions, `∑ᵢ eᵢ ∂ᵢ h`. -/
def diracCoord (h : 𝔼 → EuclideanCliffordCoordinates n) (y : 𝔼) : EuclideanCliffordCoordinates n :=
  ∑ i, cliffordCoordinateMulι i (fderiv ℝ h y ((euclideanSpaceEquiv n).symm (standardBasisVector i)))

/-- **`D` commutes with `∂_v`** at a point where `h` is smooth: the symmetry of the second derivative. -/
theorem diracCoord_fderiv_apply {h : 𝔼 → EuclideanCliffordCoordinates n} {y : 𝔼}
    (hh : ContDiffAt ℝ ∞ h y) (v : 𝔼) :
    diracCoord (fun z => fderiv ℝ h z v) y = fderiv ℝ (diracCoord h) y v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ h) y :=
    (hh.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hsymm := hh.isSymmSndFDerivAt (by simp)
  have hcomp : ∀ w, fderiv ℝ (fun z => fderiv ℝ h z w) y = fun x => fderiv ℝ (fderiv ℝ h) y x w :=
    fun w => by
      ext x
      rw [fderiv_clm_apply hd (differentiableAt_const w)]
      simp
  have hdi : ∀ i, DifferentiableAt ℝ (fun z => cliffordCoordinateMulι i
      (fderiv ℝ h z ((euclideanSpaceEquiv n).symm (standardBasisVector i)))) y := fun i =>
    (cliffordCoordinateMulι i).differentiableAt.comp y (hd.clm_apply (differentiableAt_const _))
  unfold diracCoord
  rw [fderiv_fun_sum fun i _ => hdi i, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcomp, fderiv_fun_comp y (cliffordCoordinateMulι i).differentiableAt
    (hd.clm_apply (differentiableAt_const _)), ContinuousLinearMap.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [congrFun (hcomp _) v, hsymm.eq]

/-- **Directional derivatives of monogenic functions are monogenic**, on an open set, in coordinates. -/
theorem diracCoord_dirDerivIter_eqOn {U : Set 𝔼} (hU : IsOpen U) (v : 𝔼) :
    ∀ (k : ℕ) {h : 𝔼 → EuclideanCliffordCoordinates n}, ContDiffOn ℝ ∞ h U →
      Set.EqOn (diracCoord h) 0 U →
      ContDiffOn ℝ ∞ (dirDerivIter v k h) U ∧ Set.EqOn (diracCoord (dirDerivIter v k h)) 0 U
  | 0, h, hh, hD => ⟨hh, hD⟩
  | k + 1, h, hh, hD => by
      rw [dirDerivIter_succ]
      refine diracCoord_dirDerivIter_eqOn hU v k ?_ ?_
      · exact fun z hz => ((contDiffAt_fderiv_apply (hh.contDiffAt (hU.mem_nhds hz)) v)).contDiffWithinAt
      · intro z hz
        rw [diracCoord_fderiv_apply (hh.contDiffAt (hU.mem_nhds hz)) v]
        have h0 : diracCoord h =ᶠ[𝓝 z] fun _ => 0 :=
          Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => hD hw
        rw [h0.fderiv_eq]
        simp

/-- The Cauchy kernel is smooth off the origin, on `EuclideanSpace`. -/
theorem contDiffAt_cliffordCoordinatesL2_cauchyKernel {y : 𝔼} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (cliffordCoordinatesL2 (cauchyKernel n)) y := by
  have hy' : euclideanSpaceEquiv n y ≠ 0 := by simpa using hy
  have h := cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel hy')
  exact h.comp y (euclideanSpaceEquiv n).contDiff.contDiffAt

/-- The Cauchy kernel is monogenic off the origin, in `diracCoord`. -/
theorem diracCoord_cliffordCoordinatesL2_cauchyKernel {y : 𝔼} (hy : y ≠ 0) :
    diracCoord (cliffordCoordinatesL2 (cauchyKernel n)) y = 0 := by
  have hy' : euclideanSpaceEquiv n y ≠ 0 := by simpa using hy
  have hd : DifferentiableAt ℝ (cliffordCoordinates (cauchyKernel n)) (euclideanSpaceEquiv n y) :=
    ((cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel hy')).differentiableAt (by simp))
  have h := euclideanCliffordCoordinateEquiv_smoothDirac hd
  rw [smoothDirac_cauchyKernel hy', map_zero, ContinuousLinearEquiv.symm_apply_apply] at h
  exact h.symm

/-- `qₖ(u, y) = ∂_{−u}ᵏ E(y)/k!` off the origin. -/
theorem laurentKernel_eq_dirDerivIter {y : 𝔼} (hy : y ≠ 0) (k : ℕ) (u : 𝔼) :
    laurentKernel n k u y =
      ((k.factorial : ℝ))⁻¹ • dirDerivIter (-u) k (cliffordCoordinatesL2 (cauchyKernel n)) y := by
  rw [laurentKernel, cliffordCoordinatesL2_cliffordTaylorTerm]
  dsimp only
  rw [iteratedFDeriv_const_eq_dirDerivIter k (contDiffAt_cliffordCoordinatesL2_cauchyKernel hy)]

/-- **`qₖ(u, ·)` is monogenic off the origin**, in coordinates. -/
theorem laurentKernel_monogenic_right (k : ℕ) (u : 𝔼) :
    ContDiffOn ℝ ∞ (fun y => laurentKernel n k u y) {y | y ≠ 0} ∧
      Set.EqOn (diracCoord fun y => laurentKernel n k u y) 0 {y | y ≠ 0} := by
  have hU : IsOpen {y : 𝔼 | y ≠ 0} := isOpen_ne
  obtain ⟨hc, hD⟩ := diracCoord_dirDerivIter_eqOn hU (-u) k
    (fun y hy => (contDiffAt_cliffordCoordinatesL2_cauchyKernel hy).contDiffWithinAt)
    (fun y hy => diracCoord_cliffordCoordinatesL2_cauchyKernel hy)
  have heq : Set.EqOn (fun y => laurentKernel n k u y)
      (fun y => ((k.factorial : ℝ))⁻¹ • dirDerivIter (-u) k (cliffordCoordinatesL2 (cauchyKernel n)) y)
      {y | y ≠ 0} := fun y hy => laurentKernel_eq_dirDerivIter hy k u
  refine ⟨(hc.const_smul _).congr heq, fun y hy => ?_⟩
  have hev : (fun y => laurentKernel n k u y) =ᶠ[𝓝 y]
      fun y => ((k.factorial : ℝ))⁻¹ • dirDerivIter (-u) k (cliffordCoordinatesL2 (cauchyKernel n)) y :=
    Filter.eventually_of_mem (hU.mem_nhds hy) heq
  have hd : DifferentiableAt ℝ (dirDerivIter (-u) k (cliffordCoordinatesL2 (cauchyKernel n))) y :=
    (hc.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hs : fderiv ℝ (fun y => ((k.factorial : ℝ))⁻¹ •
      dirDerivIter (-u) k (cliffordCoordinatesL2 (cauchyKernel n)) y) y =
      ((k.factorial : ℝ))⁻¹ • fderiv ℝ (dirDerivIter (-u) k (cliffordCoordinatesL2 (cauchyKernel n))) y :=
    (hd.hasFDerivAt.fun_const_smul _).fderiv
  have h0 := hD hy
  simp only [diracCoord, Pi.zero_apply] at h0 ⊢
  rw [hev.fderiv_eq, hs]
  simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, ← Finset.smul_sum, h0, smul_zero]

/-- `E(t z) = t^{1−n} E(z)`, `t > 0`, in coordinates. -/
theorem cliffordCoordinatesL2_cauchyKernel_smul {t : ℝ} (ht : 0 < t) (z : 𝔼) :
    cliffordCoordinatesL2 (cauchyKernel n) (t • z) =
      t ^ (1 - (n : ℝ)) • cliffordCoordinatesL2 (cauchyKernel n) z := by
  simp [cliffordCoordinatesL2, cliffordCoordinates, cauchyKernel_smul ht]

/-- **`qₖ(u, t y) = t^{−(k+n−1)} qₖ(u, y)`**, `t > 0`: the coefficients of `τ ↦ E(t y − τ u)` in two ways. -/
theorem laurentKernel_smul_right (hn : 2 ≤ n) {y : 𝔼} (hy : y ≠ 0) {t : ℝ} (ht : 0 < t) (k : ℕ)
    (u : 𝔼) : laurentKernel n k u (t • y) = t ^ (-((k : ℝ) + n - 1)) • laurentKernel n k u y := by
  have hty : t • y ≠ 0 := smul_ne_zero ht.ne' hy
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  -- the two power series in `τ`
  have key : ∀ τ : ℝ, |τ| * ‖u‖ < t * ‖y‖ →
      HasSum (fun k : ℕ => τ ^ k • laurentKernel n k u (t • y))
        (cliffordCoordinatesL2 (cauchyKernel n) (t • y - τ • u)) ∧
      HasSum (fun k : ℕ => τ ^ k • (t ^ (-((k : ℝ) + n - 1)) • laurentKernel n k u y))
        (cliffordCoordinatesL2 (cauchyKernel n) (t • y - τ • u)) := fun τ hτ => by
    constructor
    · have h := hasSum_laurentKernel hn (u := τ • u) (y := t • y) (by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg ht.le]; exact hτ)
      exact h.congr_fun fun k => (laurentKernel_smul hn hty k τ u).symm
    · have h := hasSum_laurentKernel hn (u := (τ / t) • u) (y := y) (by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos ht, div_mul_eq_mul_div,
          div_lt_iff₀ ht, mul_comm ‖y‖]; exact hτ)
      have h2 := h.const_smul (t ^ (1 - (n : ℝ)))
      have hE : t • y - τ • u = t • (y - (τ / t) • u) := by
        rw [smul_sub, smul_smul, mul_div_cancel₀ _ ht.ne']
      rw [hE, cliffordCoordinatesL2_cauchyKernel_smul ht]
      refine h2.congr_fun fun k => ?_
      rw [laurentKernel_smul hn hy k (τ / t) u, smul_smul, smul_smul]
      congr 1
      rw [div_pow, show (-((k : ℝ) + n - 1)) = (1 - (n : ℝ)) + -(k : ℝ) by ring,
        Real.rpow_add ht, Real.rpow_neg ht.le, Real.rpow_natCast]
      field_simp
  -- uniqueness of the coefficients, coordinatewise
  funext S
  have hcoef := eq_of_eventually_hasSum_pow_mul
    (a := fun k => laurentKernel n k u (t • y) S)
    (b := fun k => (t ^ (-((k : ℝ) + n - 1)) • laurentKernel n k u y) S) (by
      have hpos : 0 < t * ‖y‖ / (‖u‖ + 1) := by positivity
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hpos] with τ hτ
      have hτ' : |τ| * ‖u‖ < t * ‖y‖ := by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, lt_div_iff₀ (by positivity)] at hτ
        nlinarith [norm_nonneg u, abs_nonneg τ]
      obtain ⟨h1, h2⟩ := key τ hτ'
      refine ⟨cliffordCoordinatesL2 (cauchyKernel n) (t • y - τ • u) S, ?_, ?_⟩
      · exact (Pi.hasSum.1 h1 S).congr_fun fun k => by simp [mul_comm]
      · exact (Pi.hasSum.1 h2 S).congr_fun fun k => by simp [mul_comm])
  exact congrFun hcoef k

open Classical in
/-- `y ↦ qₖ(u, y)` as a Clifford-valued function on `ℝⁿ ∖ {0}`, put `0` at the origin. -/
def laurentKernelFun (n k : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x => if x = 0 then 0 else
    (euclideanCliffordCoordinateEquiv n).symm (laurentKernel n k u ((euclideanSpaceEquiv n).symm x))

/-- **`qₖ(u, ·)` is an outer spherical monogenic of order `k`** [BDS82, 15.8.1, p. 133], `n ≥ 2`. -/
theorem isOuterSphericalMonogenic_laurentKernelFun (hn : 2 ≤ n) (k : ℕ) (u : 𝔼) :
    IsOuterSphericalMonogenic k (laurentKernelFun n k u) := by
  set e := euclideanSpaceEquiv n
  set E := euclideanCliffordCoordinateEquiv n
  obtain ⟨hc, hD⟩ := laurentKernel_monogenic_right (n := n) k u
  have hU : IsOpen {y : 𝔼 | y ≠ 0} := isOpen_ne
  have hco : ∀ x : EuclideanPoint n, x ≠ 0 →
      cliffordCoordinates (laurentKernelFun n k u) =ᶠ[𝓝 x]
        fun z => laurentKernel n k u (e.symm z) := fun x hx => by
    filter_upwards [isOpen_ne.mem_nhds hx] with z hz
    simp [laurentKernelFun, cliffordCoordinates, hz, e]
  refine ⟨fun x hx => ?_, fun t ht y => ?_⟩
  · have hx' : e.symm x ≠ 0 := by simpa using hx
    have hsm : ContDiffAt ℝ ∞ (fun z => laurentKernel n k u (e.symm z)) x :=
      (hc.contDiffAt (hU.mem_nhds hx')).comp x e.symm.contDiff.contDiffAt
    have hsm' : CliffordSmoothAt (laurentKernelFun n k u) x :=
      cliffordSmoothAt_iff.2 (hsm.congr_of_eventuallyEq (hco x hx))
    refine ⟨hsm', ?_⟩
    have hd : DifferentiableAt ℝ (cliffordCoordinates (laurentKernelFun n k u)) x :=
      (cliffordSmoothAt_iff.1 hsm').differentiableAt (by simp)
    have h := euclideanCliffordCoordinateEquiv_smoothDirac hd
    have hL2 : cliffordCoordinatesL2 (laurentKernelFun n k u) =ᶠ[𝓝 (e.symm x)]
        fun y => laurentKernel n k u y := by
      filter_upwards [hU.mem_nhds hx'] with z hz
      have hz' : e z ≠ 0 := by simpa using hz
      simp [cliffordCoordinatesL2, laurentKernelFun, cliffordCoordinates, hz', e]
    have h0 := hD hx'
    simp only [diracCoord, Pi.zero_apply] at h0
    rw [hL2.fderiv_eq, h0] at h
    exact E.injective (by rw [h, map_zero])
  · by_cases hy : y = 0
    · simp [laurentKernelFun, hy]
    · have hty : t • y ≠ 0 := smul_ne_zero ht.ne' hy
      have hy' : e.symm y ≠ 0 := by simpa using hy
      simp only [laurentKernelFun, hty, hy, ↓reduceIte, map_smul]
      rw [laurentKernel_smul_right hn (y := (euclideanSpaceEquiv n).symm y) hy' ht, map_smul]

end CliffordAnalysis

/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Harmonic.SphericalExpansion
import CliffordAnalysis.Harmonic.RemovableSingularity
import CliffordAnalysis.Harmonic.MonogenicSpace

/-!
# Expansions outside a ball

A function harmonic outside a closed ball `B̄(0, ρ)` in `ℝⁿ`, `n ≥ 3`, and vanishing at infinity is
the sum of outer spherical harmonics there: its Kelvin transform is harmonic in `B(0, 1/ρ)` once
corrected at the origin (`Harmonic/RemovableSingularity.lean`), so it is the sum of its Taylor
series on that whole ball, and transforming back `g(y) = ∑ₖ |y|^{−(n−2+2k)} hₖ(y)`, `hₖ` homogeneous
of degree `k`. For a monogenic `g` only the outer spherical monogenics `y |y|^{−n−2j} Bⱼ(y)`,
`Bⱼ ∈ M_j`, occur: **the Laurent expansion outside a ball** [DSS92, II.1.6.4, Theorem 2, p. 189].
In the plane, `n = 2`, the same holds for `g(y) = o(log |y|)`, the monogenic expansion then
carrying a constant term.

## Main results

* `hasSum_iteratedFDeriv_of_harmonicOnNhd_ball`, `exists_homogeneousHarmonic_eq_iteratedFDeriv` —
  **the Taylor series of a harmonic function converges on every ball in its domain**, `n ≥ 2`, and
  its terms are homogeneous harmonic polynomials: the power series at the centre and the expansion
  in spherical harmonics on a smaller closed ball agree along each ray
  (`eval_eq_iteratedFDeriv_of_hasSum`).
* `exists_harmonicOnNhd_update_kelvinTransform`, `exists_hasSum_outer_of_harmonic` — for `g`
  harmonic on `|y| > ρ` with `g → 0` at infinity, `n ≥ 3`, `K[g]` corrected at `0` is harmonic in
  `B(0, 1/ρ)`, and `g(y) = ∑ₖ |y|^{−(n−2+2k)} D^k H(0)(y, …, y)/k!` in coordinates.
* `exists_summable_bound_outer_of_harmonicOnNhd_update` — the expansion **converges normally** on
  `|y| ≥ ρ'` for every `ρ' > ρ`: its terms are bounded there by a summable sequence.
* `smoothDirac_smoothPosition_add_two_smul_eq_zero`, `smoothDirac_smoothPosition_eventuallyEq_of_kelvin`
  — for monogenic `g` the corrected Kelvin transform `H` satisfies `D(x H) = −2 H` near `0`: off the
  origin `I* g = |x|⁻² x H` is monogenic (`smoothDirac_smoothInversion_apply`), at the origin by
  continuity.
* `smoothDirac_cliffordTaylorTerm_succ`, `cliffordTaylorTerm_smoothPosition_succ` — `D` and `x` pass
  through Taylor terms: `D T_{k+1}(f) = (k + 1) T_k(D f)`, `T_{k+1}(x f) = (k + 1) x T_k(f)` at `0`.
* `exists_hasSum_outerMonogenic` — **the Laurent expansion outside a ball**, `n ≥ 3`: `g` `C²`
  with `D g = 0` on `|y| > ρ` and `g → 0` at infinity is `∑ⱼ y |y|^{−n−2j} Bⱼ(y)`, `Bⱼ ∈ M_j`, for
  `|y| > ρ`, in coordinates, normally convergent on `|y| ≥ ρ'` for every `ρ' > ρ`. The Taylor terms `Pₖ` of `H` satisfy `D(x Pₖ) = −2 Pₖ`, which in the
  Fischer decomposition `Pₖ = Aₖ + x Bₖ₋₁` forces `Aₖ = 0`, and `P₀ = a` with `(n − 2) a = 0`
  (`exists_hasSum_outerMonogenic_of_harmonicOnNhd_update`, `n ≥ 2`).
* `exists_hasSum_outerMonogenic_add_const` — the same for `g → c` at infinity [BDS82, 12.1.3].
* `exists_hasSum_outer_of_harmonic_two`, `exists_hasSum_outerMonogenic_two` — **the plane**,
  `n = 2`, with `g(y)/log |y| → 0` at infinity in place of `g → 0`: the same expansions, normally
  convergent, the monogenic one with a constant term, `g(y) = c + ∑ⱼ y |y|^{−2−2j} Bⱼ(y)`
  (`exists_harmonicOnNhd_update_kelvinTransform_two`).
* `exists_norm_le_of_outerMonogenic`, `exists_norm_sub_le_of_outerMonogenic_two` — **decay at
  infinity**: `|g(y)| ≤ C |y|^{1−n}` for `n ≥ 3`, and `|g(y) − c| ≤ C/|y|` in the plane, on
  `|y| ≥ ρ'`; each outer spherical monogenic is homogeneous of degree `1 − n − j`
  (`outerMonogenicTerm_smul`, `norm_le_of_hasSum_outerMonogenic`); harmonic `g → 0` decays like
  `|y|^{2−n}` (`exists_abs_le_of_outer_harmonic`).

## What is not here

Laurent expansions in annuli `R₁ < |y| < R₂`, which need the
Cauchy integral formula; the source's integral formulas for the terms.

See the reference key in `references.md`.
-/

noncomputable section

open Filter Topology Metric

open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The `k`-th homogeneous term of a harmonic function at `c` along `x − c` is homogeneous. -/
theorem iteratedFDeriv_apply_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : E → F) (c : E) (k : ℕ) (t : ℝ) (h : E) :
    iteratedFDeriv ℝ k u c (fun _ => t • h) = t ^ k • iteratedFDeriv ℝ k u c (fun _ => h) := by
  rw [show (fun _ : Fin k => t • h) = fun i => (fun _ : Fin k => t) i • (fun _ : Fin k => h) i from rfl,
    ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **An expansion in homogeneous harmonics is the Taylor series**: if `u` is harmonic near `c` and
`u(x) = ∑ₖ pₖ(x − c)` on `B(c, R)` with `pₖ ∈ H_k`, then `pₖ(x − c) = D^k u(c)(x − c, …)/k!` there.
Along the ray through `x` both are power series in one variable with the same sums near `0`
(`eq_of_eventually_hasSum_pow_mul`). -/
theorem eval_eq_iteratedFDeriv_of_hasSum (hn : 2 ≤ n) {u : 𝔼 → ℝ} {c : 𝔼} {R : ℝ} {Ω : Set 𝔼}
    (hΩ : IsOpen Ω) (hu : InnerProductSpace.HarmonicOnNhd u Ω) (hc : c ∈ Ω)
    {p : ℕ → MvPolynomial (Fin n) ℝ} (hp : ∀ k, p k ∈ scalarHarmonicSubmodule n k)
    (hsum : ∀ x ∈ ball c R,
      HasSum (fun k => MvPolynomial.eval (euclideanSpaceEquiv n (x - c)) (p k)) (u x))
    {x : 𝔼} (hx : x ∈ ball c R) (k : ℕ) :
    MvPolynomial.eval (euclideanSpaceEquiv n (x - c)) (p k) =
      ((k.factorial : ℝ))⁻¹ * iteratedFDeriv ℝ k u c (fun _ => x - c) := by
  have hT := (hasFPowerSeriesAt_of_harmonicOnNhd hn hΩ hu hc).eventually_hasSum
  set a : ℕ → ℝ := fun k => MvPolynomial.eval (euclideanSpaceEquiv n (x - c)) (p k)
  set b : ℕ → ℝ := fun k => ((k.factorial : ℝ))⁻¹ * iteratedFDeriv ℝ k u c (fun _ => x - c)
  suffices hab : a = b from congrFun hab k
  refine eq_of_eventually_hasSum_pow_mul ?_
  have hcont : Tendsto (fun t : ℝ => t • (x - c)) (𝓝 0) (𝓝 0) := by
    have h : Continuous fun t : ℝ => t • (x - c) := continuous_id.smul continuous_const
    simpa using h.tendsto 0
  filter_upwards [hcont.eventually hT, Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht ht1
  refine ⟨u (c + t • (x - c)), ?_, ?_⟩
  · have htx : c + t • (x - c) ∈ ball c R := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      rw [mem_ball, Real.dist_eq, sub_zero] at ht1
      rw [mem_ball, dist_eq_norm] at hx
      calc ‖t‖ * ‖x - c‖ ≤ 1 * ‖x - c‖ := by
            gcongr; rw [Real.norm_eq_abs]; exact ht1.le
        _ < R := by rw [one_mul]; exact hx
    refine (hsum _ htx).congr_fun fun k => ?_
    simp only [a, add_sub_cancel_left, map_smul, mvPolynomial_eval_smul_of_isHomogeneous
      ((mem_scalarHarmonicSubmodule _).1 (hp k)).1]
    ring
  · refine ht.congr_fun fun k => ?_
    simp only [b]
    simp only [smul_apply, smul_eq_mul]
    rw [iteratedFDeriv_apply_smul, smul_eq_mul]
    ring

/-- **The Taylor series of a harmonic function converges on every ball in its domain**, `n ≥ 2`:
for `u` harmonic on `B(c, R)`, `u(x) = ∑ₖ D^k u(c)(x − c, …, x − c)/k!` throughout `B(c, R)`. On
a closed ball in `B(c, R)` through `x`, `u` is the sum of homogeneous harmonics
(`exists_hasSum_homogeneousHarmonic_ball`), which are its Taylor terms
(`eval_eq_iteratedFDeriv_of_hasSum`). -/
theorem hasSum_iteratedFDeriv_of_harmonicOnNhd_ball (hn : 2 ≤ n) {u : 𝔼 → ℝ} {c : 𝔼} {R : ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (ball c R)) {x : 𝔼} (hx : x ∈ ball c R) :
    HasSum (fun k => ((k.factorial : ℝ))⁻¹ * iteratedFDeriv ℝ k u c (fun _ => x - c)) (u x) := by
  have hx' : dist x c < R := hx
  set R' := (dist x c + R) / 2
  have hR' : 0 < R' := by simp only [R']; linarith [dist_nonneg (x := x) (y := c)]
  have hsub : closedBall c R' ⊆ ball c R := closedBall_subset_ball (by simp only [R']; linarith)
  have hc : ContinuousOn u (closedBall c R') := fun y hy =>
    (hu y (hsub hy)).1.continuousAt.continuousWithinAt
  have hu' : InnerProductSpace.HarmonicOnNhd u (ball c R') := fun y hy =>
    hu y (hsub (ball_subset_closedBall hy))
  have hxR' : x ∈ ball c R' := by rw [mem_ball]; simp only [R']; linarith
  obtain ⟨p, hp, hsum, -⟩ := exists_hasSum_homogeneousHarmonic_ball hn hR' hc hu'
  have hcR : c ∈ ball c R := mem_ball_self (by linarith [dist_nonneg (x := x) (y := c)])
  exact (hsum x hxR').congr_fun fun k =>
    (eval_eq_iteratedFDeriv_of_hasSum hn isOpen_ball hu hcR hp hsum hxR' k).symm

/-- **The Taylor terms of a harmonic function are homogeneous harmonic polynomials**, `n ≥ 2`: for `u`
harmonic on `B(c, R)` there are `pₖ ∈ H_k` with `D^k u(c)(v, …, v)/k! = pₖ(v)` for every `v`. -/
theorem exists_homogeneousHarmonic_eq_iteratedFDeriv (hn : 2 ≤ n) {u : 𝔼 → ℝ} {c : 𝔼} {R : ℝ}
    (hR : 0 < R) (hu : InnerProductSpace.HarmonicOnNhd u (ball c R)) :
    ∃ p : ℕ → MvPolynomial (Fin n) ℝ, (∀ k, p k ∈ scalarHarmonicSubmodule n k) ∧
      ∀ k (v : 𝔼), MvPolynomial.eval (euclideanSpaceEquiv n v) (p k) =
        ((k.factorial : ℝ))⁻¹ * iteratedFDeriv ℝ k u c (fun _ => v) := by
  have hR2 : 0 < R / 2 := by positivity
  have hsub : closedBall c (R / 2) ⊆ ball c R := closedBall_subset_ball (by linarith)
  have hcont : ContinuousOn u (closedBall c (R / 2)) := fun y hy =>
    (hu y (hsub hy)).1.continuousAt.continuousWithinAt
  have hu' : InnerProductSpace.HarmonicOnNhd u (ball c (R / 2)) := fun y hy =>
    hu y (hsub (ball_subset_closedBall hy))
  obtain ⟨p, hp, hsum, -⟩ := exists_hasSum_homogeneousHarmonic_ball hn hR2 hcont hu'
  refine ⟨p, hp, fun k v => ?_⟩
  set t : ℝ := R / 4 / (‖v‖ + 1)
  have ht : 0 < t := by positivity
  have hx : c + t • v ∈ ball c (R / 2) := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    have h1 : t * ‖v‖ ≤ R / 4 := by
      rw [show t * ‖v‖ = R / 4 * (‖v‖ / (‖v‖ + 1)) by simp only [t]; ring]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    linarith
  have h := eval_eq_iteratedFDeriv_of_hasSum hn isOpen_ball hu (mem_ball_self hR) hp hsum hx k
  rw [add_sub_cancel_left, map_smul, mvPolynomial_eval_smul_of_isHomogeneous
    ((mem_scalarHarmonicSubmodule _).1 (hp k)).1, iteratedFDeriv_apply_smul, smul_eq_mul] at h
  have htk : t ^ k ≠ 0 := pow_ne_zero _ ht.ne'
  refine mul_left_cancel₀ htk ?_
  rw [h]
  ring

/-- **A function harmonic outside a ball and vanishing at infinity has a Kelvin transform harmonic
at the origin**, `n ≥ 3`: for `g` `C²` and harmonic on `|y| > ρ` with `g → 0` at infinity,
`K[g]`, corrected at `0`, is harmonic in `B(0, 1/ρ)` (`exists_update_harmonicOnNhd_of_kelvinTransform`
applied to `u = K[g]`, `K[K[g]] = g` off the origin). -/
theorem exists_harmonicOnNhd_update_kelvinTransform (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hΔ : Set.EqOn (smoothLaplacian g) 0 {y | ρ < euclideanNorm y})
    (hlim : Tendsto (cliffordCoordinates g) (cocompact _) (𝓝 0)) :
    ∃ a, InnerProductSpace.HarmonicOnNhd
      (cliffordCoordinatesL2 (Function.update (kelvinTransform g) 0 a)) (ball 0 ρ⁻¹) := by
  set Ω := {y : EuclideanPoint n | ρ < euclideanNorm y}
  have hΩo : IsOpen Ω := isOpen_lt continuous_const continuous_euclideanNorm
  have hne : ∀ y ∈ Ω, y ≠ 0 := fun y hy h0 => by
    subst h0
    have : euclideanNorm (0 : EuclideanPoint n) = 0 := by simp [euclideanNorm, euclideanNormSq]
    simp only [Ω, Set.mem_ofPred_eq, this] at hy
    linarith
  have hEq : ∀ y, y ≠ 0 → kelvinTransform (kelvinTransform g) y = g y := fun y hy =>
    kelvinTransform_kelvinTransform hy
  have hΩ' : {y : EuclideanPoint n | ρ⁻¹⁻¹ < euclideanNorm y} = Ω := by simp [Ω, inv_inv]
  refine exists_update_harmonicOnNhd_of_kelvinTransform hn (u := kelvinTransform g) (R := ρ⁻¹)
    ?_ ?_ ?_
  · rw [hΩ']
    refine ContDiffOn.congr hg fun y hy => ?_
    simp only [cliffordCoordinates_apply, hEq y (hne y hy)]
  · rw [hΩ']
    intro y hy
    rw [smoothLaplacian_congr_of_eventuallyEq (g := g) ?_, hΔ hy]
    filter_upwards [hΩo.mem_nhds hy] with z hz using hEq z (hne z hz)
  · refine hlim.congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : EuclideanPoint n))).compl_mem_cocompact] with y hy
    simp only [cliffordCoordinates_apply, hEq y hy]

/-- `((r²)⁻¹)^((2 − n)/2) = r^{n−2}` for `r > 0`, `n ≥ 2`. -/
theorem inv_sq_rpow_eq_pow (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    ((r ^ 2)⁻¹) ^ ((2 - (n : ℝ)) / 2) = r ^ (n - 2) := by
  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le,
    ← Real.rpow_neg hr.le, ← Real.rpow_natCast r (n - 2), Nat.cast_sub hn]
  congr 1
  push_cast
  ring

/-- The expansion outside the ball in terms of a given harmonic correction `K[g](0) = a`: in each
coordinate, `g(y) = ∑ₖ |y|^{−(n−2+2k)} D^k H(0)(y, …, y)/k!` for `|y| > ρ`, `H` the corrected
Kelvin transform. -/
theorem hasSum_outer_of_harmonicOnNhd_update (hn : 2 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ)
    {a : EuclideanCliffordAlgebra n} (ha : InnerProductSpace.HarmonicOnNhd
      (cliffordCoordinatesL2 (Function.update (kelvinTransform g) 0 a)) (ball 0 ρ⁻¹))
    {y : EuclideanPoint n} (hy : ρ < euclideanNorm y) (s : Finset (Fin n)) :
    HasSum (fun k => (euclideanNorm y ^ (n - 2 + 2 * k))⁻¹ *
        (((k.factorial : ℝ))⁻¹ * iteratedFDeriv ℝ k
          (fun z => cliffordCoordinatesL2 (Function.update (kelvinTransform g) 0 a) z s) 0
          (fun _ => (euclideanSpaceEquiv n).symm y))) (cliffordCoordinates g y s) := by
  set e := euclideanSpaceEquiv n
  set H := cliffordCoordinatesL2 (Function.update (kelvinTransform g) 0 a)
  set r := euclideanNorm y
  have hr : 0 < r := hρ.trans hy
  have hy0 : y ≠ 0 := fun h => by
    subst h
    have : euclideanNorm (0 : EuclideanPoint n) = 0 := by simp [euclideanNorm, euclideanNormSq]
    simp only [r, this] at hr
    exact lt_irrefl _ hr
  have hnsq : euclideanNormSq y = r ^ 2 := (sq_euclideanNorm y).symm
  set z := e.symm (inversionMap y)
  have hz : z = (r ^ 2)⁻¹ • e.symm y := by
    simp only [z]
    rw [inversionMap_eq_smul, hnsq, map_smul]
  have hzb : z ∈ ball (0 : 𝔼) ρ⁻¹ := by
    rw [mem_ball_zero_iff, ← euclideanNorm_euclideanSpaceEquiv, show e z = inversionMap y by simp [z],
      euclideanNorm_inversionMap]
    exact inv_strictAnti₀ hρ hy
  have hHs : InnerProductSpace.HarmonicOnNhd (fun w => H w s) (ball 0 ρ⁻¹) := fun w hw =>
    (ha w hw).comp_CLM (ContinuousLinearMap.proj s)
  have hsum := hasSum_iteratedFDeriv_of_harmonicOnNhd_ball (by omega) hHs hzb
  have hval : H z s = r ^ (n - 2) * cliffordCoordinates g y s := by
    have hinv0 : inversionMap y ≠ 0 := inversionMap_ne_zero hy0
    have hez : euclideanSpaceEquiv n z = inversionMap y := by simp [z, e]
    simp only [H, cliffordCoordinatesL2, cliffordCoordinates_apply]
    rw [hez, Function.update_of_ne hinv0]
    simp only [kelvinTransform,
      inversionMap_inversionMap hy0, euclideanNormSq_inversionMap, hnsq, map_smul,
      inv_sq_rpow_eq_pow (by omega : 2 ≤ n) hr, Pi.smul_apply, smul_eq_mul]
  rw [hval] at hsum
  have h := hsum.mul_left (r ^ (n - 2))⁻¹
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at h
  refine h.congr_fun fun k => ?_
  simp only [sub_zero, hz, iteratedFDeriv_apply_smul, smul_eq_mul]
  rw [pow_add, pow_mul, mul_inv, inv_pow]
  ring

/-- **The expansion outside the ball converges normally**, `n ≥ 2`: for `ρ < ρ'` the coordinate
terms of `hasSum_outer_of_harmonicOnNhd_update` are bounded on `|y| ≥ ρ'` by a summable sequence.
The term at `y` is `|y|^{2−n}` times the `k`-th Taylor term of `H` at `y/|y|²`, a point of
`B̄(0, 1/ρ')`, where the expansion of `H` in homogeneous harmonics has one
(`exists_hasSum_homogeneousHarmonic_ball`, `eval_eq_iteratedFDeriv_of_hasSum`). -/
theorem exists_summable_bound_outer_of_harmonicOnNhd_update (hn : 2 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ)
    {a : EuclideanCliffordAlgebra n} (ha : InnerProductSpace.HarmonicOnNhd
      (cliffordCoordinatesL2 (Function.update (kelvinTransform g) 0 a)) (ball 0 ρ⁻¹))
    {ρ' : ℝ} (hρ' : ρ < ρ') (s : Finset (Fin n)) :
    ∃ C : ℕ → ℝ, Summable C ∧ ∀ k (y : EuclideanPoint n), ρ' ≤ euclideanNorm y →
      |(euclideanNorm y ^ (n - 2 + 2 * k))⁻¹ *
        (((k.factorial : ℝ))⁻¹ * iteratedFDeriv ℝ k
          (fun z => cliffordCoordinatesL2 (Function.update (kelvinTransform g) 0 a) z s) 0
          (fun _ => (euclideanSpaceEquiv n).symm y))| ≤ C k := by
  set e := euclideanSpaceEquiv n
  set H := cliffordCoordinatesL2 (Function.update (kelvinTransform g) 0 a)
  have hρ'0 : 0 < ρ' := hρ.trans hρ'
  have hinv : ρ'⁻¹ < ρ⁻¹ := inv_strictAnti₀ hρ hρ'
  set R₁ := (ρ'⁻¹ + ρ⁻¹) / 2
  have hR₁ : 0 < R₁ := by simp only [R₁]; positivity
  have hR₁ρ : R₁ < ρ⁻¹ := by simp only [R₁]; linarith
  have hR₁ρ' : ρ'⁻¹ < R₁ := by simp only [R₁]; linarith
  have hHs : InnerProductSpace.HarmonicOnNhd (fun w => H w s) (ball 0 ρ⁻¹) := fun w hw =>
    (ha w hw).comp_CLM (ContinuousLinearMap.proj s)
  have hsub : closedBall (0 : 𝔼) R₁ ⊆ ball 0 ρ⁻¹ := closedBall_subset_ball hR₁ρ
  have hc : ContinuousOn (fun w => H w s) (closedBall 0 R₁) := fun w hw =>
    (hHs w (hsub hw)).1.continuousAt.continuousWithinAt
  have hu' : InnerProductSpace.HarmonicOnNhd (fun w => H w s) (ball 0 R₁) := fun w hw =>
    hHs w (hsub (ball_subset_closedBall hw))
  obtain ⟨p, hp, hsum, hbd⟩ := exists_hasSum_homogeneousHarmonic_ball (by omega) hR₁ hc hu'
  obtain ⟨C, hC, hCb⟩ := hbd ρ'⁻¹ hR₁ρ'
  refine ⟨fun k => (ρ' ^ (n - 2))⁻¹ * C k, hC.mul_left _, fun k y hy => ?_⟩
  set r := euclideanNorm y
  have hr : 0 < r := hρ'0.trans_le hy
  set z : 𝔼 := (r ^ 2)⁻¹ • e.symm y
  have hnz : ‖z‖ = r⁻¹ := by
    rw [norm_smul, ← euclideanNorm_euclideanSpaceEquiv, ContinuousLinearEquiv.apply_symm_apply,
      Real.norm_of_nonneg (by positivity)]
    change (r ^ 2)⁻¹ * r = r⁻¹
    field_simp
  have hzc : z ∈ closedBall (0 : 𝔼) ρ'⁻¹ := by
    rw [mem_closedBall_zero_iff, hnz]
    exact inv_anti₀ hρ'0 hy
  have hzb : z ∈ ball (0 : 𝔼) R₁ := by
    rw [mem_ball_zero_iff, hnz]
    exact (inv_anti₀ hρ'0 hy).trans_lt hR₁ρ'
  have hT := eval_eq_iteratedFDeriv_of_hasSum (by omega) isOpen_ball hHs
    (mem_ball_self (inv_pos.2 hρ)) hp hsum hzb k
  have hCk := hCb k z hzc
  rw [hT, sub_zero] at hCk
  have hscale : iteratedFDeriv ℝ k (fun w => H w s) 0 (fun _ => z) =
      ((r ^ 2)⁻¹) ^ k * iteratedFDeriv ℝ k (fun w => H w s) 0 (fun _ => e.symm y) := by
    rw [iteratedFDeriv_apply_smul, smul_eq_mul]
  rw [hscale] at hCk
  have hC0 : 0 ≤ C k := (abs_nonneg _).trans hCk
  have hid : (r ^ (n - 2 + 2 * k))⁻¹ * (((k.factorial : ℝ))⁻¹ *
      iteratedFDeriv ℝ k (fun w => H w s) 0 (fun _ => e.symm y)) =
      (r ^ (n - 2))⁻¹ * (((k.factorial : ℝ))⁻¹ *
        (((r ^ 2)⁻¹) ^ k * iteratedFDeriv ℝ k (fun w => H w s) 0 (fun _ => e.symm y))) := by
    rw [pow_add, pow_mul, mul_inv, inv_pow]
    ring
  rw [hid, abs_mul, abs_of_pos (by positivity : 0 < (r ^ (n - 2))⁻¹)]
  refine (mul_le_mul_of_nonneg_left hCk (by positivity)).trans
    (mul_le_mul_of_nonneg_right ?_ hC0)
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ'0.le hy _)

/-- **The expansion of a harmonic function outside a ball**, `n ≥ 3`: for `g` `C²` and harmonic on
`|y| > ρ` with `g → 0` at infinity, there is `H` harmonic in `B(0, 1/ρ)` (the Kelvin transform of
`g`) with, in each coordinate,
`g(y) = ∑ₖ |y|^{−(n−2+2k)} D^k H(0)(y, …, y)/k!` for `|y| > ρ` — a series of outer spherical
harmonics `|y|^{2−n−2k} hₖ(y)`, `hₖ` homogeneous of degree `k` — converging normally on `|y| ≥ ρ'`
for every `ρ' > ρ` (`exists_summable_bound_outer_of_harmonicOnNhd_update`). -/
theorem exists_hasSum_outer_of_harmonic (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hΔ : Set.EqOn (smoothLaplacian g) 0 {y | ρ < euclideanNorm y})
    (hlim : Tendsto (cliffordCoordinates g) (cocompact _) (𝓝 0)) :
    ∃ H : 𝔼 → EuclideanCliffordCoordinates n, InnerProductSpace.HarmonicOnNhd H (ball 0 ρ⁻¹) ∧
      (∀ y, ρ < euclideanNorm y → ∀ s, HasSum (fun k => (euclideanNorm y ^ (n - 2 + 2 * k))⁻¹ *
        (((k.factorial : ℝ))⁻¹ * iteratedFDeriv ℝ k (fun z => H z s) 0
          (fun _ => (euclideanSpaceEquiv n).symm y))) (cliffordCoordinates g y s)) ∧
      ∀ ρ', ρ < ρ' → ∀ s, ∃ C : ℕ → ℝ, Summable C ∧ ∀ k (y : EuclideanPoint n),
        ρ' ≤ euclideanNorm y → |(euclideanNorm y ^ (n - 2 + 2 * k))⁻¹ *
          (((k.factorial : ℝ))⁻¹ * iteratedFDeriv ℝ k (fun z => H z s) 0
            (fun _ => (euclideanSpaceEquiv n).symm y))| ≤ C k := by
  obtain ⟨a, ha⟩ := exists_harmonicOnNhd_update_kelvinTransform hn hρ hg hΔ hlim
  exact ⟨_, ha, fun y hy s => hasSum_outer_of_harmonicOnNhd_update (by omega) hρ ha hy s,
    fun ρ' hρ' s => exists_summable_bound_outer_of_harmonicOnNhd_update (by omega) hρ ha hρ' s⟩

/-- **The Kelvin transform of a monogenic function satisfies `D(x H) + 2H = 0`**: if `H = K[g]` near
`x ≠ 0` and `D g = 0` at `x/|x|²`, then `D(x H)(x) + 2 H(x) = 0`. Route: `I* g = |x|⁻² x K[g]`
(`smoothInversion_eq_ι_mul_kelvinTransform`) is monogenic at `x` by the inversion formula
(`smoothDirac_smoothInversion_apply`), and `D(|x|⁻² F) = −2|x|⁻⁴ x F + |x|⁻² D F` with `x² = −|x|²`. -/
theorem smoothDirac_smoothPosition_add_two_smul_eq_zero
    {g H : EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n} (hx : x ≠ 0)
    (hH : ∀ᶠ y in 𝓝 x, H y = kelvinTransform g y)
    (hFd : DifferentiableAt ℝ (cliffordCoordinates (smoothPosition H)) x)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) (inversionMap x))
    (hDg : smoothDirac g (inversionMap x) = 0) :
    smoothDirac (smoothPosition H) x + (2 : ℝ) • H x = 0 := by
  classical
  set ρ := euclideanNormSq x
  have hρ : ρ ≠ 0 := euclideanNormSq_ne_zero hx
  set X := CliffordAlgebra.ι (euclideanQuadraticForm n) x
  set e : Fin n → EuclideanCliffordAlgebra n := fun i =>
    CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)
  have hI : smoothDirac (smoothInversion g) x = 0 := by
    rw [smoothDirac_smoothInversion_apply hx hg, hDg, mul_zero, smul_zero]
  have hEq : smoothInversion g =ᶠ[𝓝 x]
      fun y => (euclideanNormSq y)⁻¹ • smoothPosition H y := by
    filter_upwards [hH, isOpen_ne.mem_nhds hx] with y hy hy0
    rw [smoothInversion_eq_ι_mul_kelvinTransform hy0, ← hy, inversionMap_eq_smul, map_smul,
      smoothPosition, smul_mul_assoc]
  rw [smoothDirac_congr_of_eventuallyEq hEq] at hI
  have hφ : DifferentiableAt ℝ (fun y : EuclideanPoint n => (euclideanNormSq y)⁻¹) x := by
    have hd : Differentiable ℝ (euclideanNormSq : EuclideanPoint n → ℝ) := by
      unfold euclideanNormSq; fun_prop
    exact (hd x).inv hρ
  have hu : DifferentiableAt ℝ (cliffordCoordinates
      (fun y : EuclideanPoint n => (euclideanNormSq y)⁻¹ • (1 : EuclideanCliffordAlgebra n))) x := by
    have h : cliffordCoordinates
        (fun y : EuclideanPoint n => (euclideanNormSq y)⁻¹ • (1 : EuclideanCliffordAlgebra n)) =
        fun y => (euclideanNormSq y)⁻¹ • euclideanCliffordCoordinateEquiv n 1 := by
      funext y; simp [cliffordCoordinates_apply, map_smul]
    rw [h]
    exact hφ.smul_const _
  have hpart : ∀ i, smoothPartial i (fun y => (euclideanNormSq y)⁻¹ • smoothPosition H y) x =
      (-(2 * x i) / ρ ^ 2) • smoothPosition H x + ρ⁻¹ • smoothPartial i (smoothPosition H) x := by
    intro i
    have hmul : (fun y => (euclideanNormSq y)⁻¹ • smoothPosition H y) =
        fun y => ((euclideanNormSq y)⁻¹ • (1 : EuclideanCliffordAlgebra n)) * smoothPosition H y := by
      funext y; rw [smul_mul_assoc, one_mul]
    have hG : smoothPartial i
        (fun y : EuclideanPoint n => (euclideanNormSq y)⁻¹ • (1 : EuclideanCliffordAlgebra n)) x =
          (-(2 * x i) / ρ ^ 2) • (1 : EuclideanCliffordAlgebra n) := by
      have hd := (hasDerivAt_euclideanNormSq_update x i).inv
        (by rw [Function.update_eq_self]; exact hρ)
      rw [Function.update_eq_self] at hd
      have h := smoothPartial_sum_smul_apply (ι := Unit) i x
        (fun _ y => (euclideanNormSq y)⁻¹) (fun _ => -(2 * x i) / ρ ^ 2)
        (fun _ => (1 : EuclideanCliffordAlgebra n)) (fun _ => hd)
      simpa using h
    rw [hmul, smoothPartial_mul_apply i hu hFd, hG, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul]
  have hXX : X * X = (-ρ) • (1 : EuclideanCliffordAlgebra n) := by
    rw [CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_apply', Algebra.algebraMap_eq_smul_one]
    rfl
  have hsum : ∑ i, (-(2 * x i) / ρ ^ 2) • e i = (-2 / ρ ^ 2) • X := by
    simp only [X]
    rw [ι_eq_sum_smul_generator, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
    congr 1
    ring
  have hD : smoothDirac (fun y => (euclideanNormSq y)⁻¹ • smoothPosition H y) x =
      (-2 / ρ ^ 2) • (X * smoothPosition H x) + ρ⁻¹ • smoothDirac (smoothPosition H) x := by
    simp only [smoothDirac, hpart, smul_add, Finset.sum_add_distrib]
    congr 1
    · simp_rw [smul_eq_mul, mul_smul_comm, ← smul_mul_assoc]
      rw [← Finset.sum_mul, hsum, smul_mul_assoc]
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_comm]
  have hXF : X * smoothPosition H x = (-ρ) • H x := by
    rw [smoothPosition, ← mul_assoc, hXX, smul_mul_assoc, one_mul]
  rw [hD, hXF, smul_smul] at hI
  have key : ρ⁻¹ • (smoothDirac (smoothPosition H) x + (2 : ℝ) • H x) = 0 := by
    rw [← hI, smul_add, smul_smul, add_comm]
    congr 1
    field_simp
  exact (smul_eq_zero.1 key).resolve_left (inv_ne_zero hρ)

/-- **`D` of a Taylor term is the Taylor term of `D`**: for `f` with analytic coordinates at `y₀`,
`D (D^{k+1} f(y₀)(h, …, h)) = (k + 1) D^k(D f)(y₀)(h, …, h)`, by symmetry of the iterated
derivative (as in `smoothDirac_cliffordTaylorTerm`). -/
theorem smoothDirac_cliffordTaylorTerm_succ {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {y₀ : 𝔼} (hω : ContDiffAt ℝ ω (cliffordCoordinatesL2 f) y₀) (k : ℕ) :
    smoothDirac (cliffordTaylorTerm f y₀ (k + 1)) =
      ((k + 1 : ℕ) : ℝ) • cliffordTaylorTerm (smoothDirac f) y₀ k := by
  classical
  set e := euclideanSpaceEquiv n
  set u := cliffordCoordinatesL2 f
  funext x
  apply (euclideanCliffordCoordinateEquiv n).injective
  have hdiff : DifferentiableAt ℝ (cliffordCoordinates (cliffordTaylorTerm f y₀ (k + 1))) x :=
    (contDiff_cliffordTaylorTerm f y₀ (k + 1)).differentiable (by simp) x
  rw [euclideanCliffordCoordinateEquiv_smoothDirac hdiff, cliffordCoordinatesL2_cliffordTaylorTerm,
    Pi.smul_apply, map_smul]
  set A := iteratedFDeriv ℝ (k + 1) u y₀
  set B := iteratedFDeriv ℝ k (fun y => fderiv ℝ u y) y₀
  have hsymm : ∀ (v : Fin (k + 1) → 𝔼) (σ : Equiv.Perm (Fin (k + 1))), A (v ∘ σ) = A v :=
    fun v σ => hω.iteratedFDeriv_comp_perm v σ
  have hstep : ∀ (h v : 𝔼), fderiv ℝ (fun h => A (fun _ => h)) h v = (k + 1) • B (fun _ => h) v := by
    intro h v
    rw [hasFDerivAt_diagonal_of_symm A hsymm h v, iteratedFDeriv_succ_apply_right,
      Fin.init_update_last, Function.update_self]
    rfl
  set Λ : (𝔼 →L[ℝ] EuclideanCliffordCoordinates n) →L[ℝ] EuclideanCliffordCoordinates n :=
    ∑ i, (cliffordCoordinateMulι i).comp
      (ContinuousLinearMap.apply ℝ _ (e.symm (standardBasisVector i)))
  have hΛ : ∀ L : 𝔼 →L[ℝ] EuclideanCliffordCoordinates n,
      Λ L = ∑ i, cliffordCoordinateMulι i (L (e.symm (standardBasisVector i))) := fun L => by
    simp [Λ]
  have hcoordD : (fun y => Λ (fderiv ℝ u y)) =ᶠ[𝓝 y₀] cliffordCoordinatesL2 (smoothDirac f) := by
    filter_upwards [hω.eventually (by simp)] with y hy
    have hdy : DifferentiableAt ℝ (cliffordCoordinates f) (e y) := by
      have h1 : DifferentiableAt ℝ u y := hy.differentiableAt (by simp)
      have h2 : cliffordCoordinates f = u ∘ e.symm := by
        funext z; simp [u, cliffordCoordinatesL2, e]
      rw [h2]
      exact h1.comp _ (by simpa using e.symm.differentiableAt)
    have h := euclideanCliffordCoordinateEquiv_smoothDirac hdy
    rw [hΛ]
    simp only [cliffordCoordinatesL2, cliffordCoordinates_apply]
    exact h.symm
  have hB : ∀ w, Λ (B w) = iteratedFDeriv ℝ k (cliffordCoordinatesL2 (smoothDirac f)) y₀ w := fun w => by
    have h1 := Λ.iteratedFDeriv_comp_left (hω.fderiv_right (m := ω) (by simp)) (i := k) (by simp)
    have h2 := (hcoordD.iteratedFDeriv ℝ k).eq_of_nhds
    simp only [Function.comp_def] at h1
    rw [h2] at h1
    have h3 := congrArg (fun L => L w) h1
    simpa using h3.symm
  have hterm : ∀ i, cliffordCoordinateMulι i (fderiv ℝ (fun h => A (fun _ => h)) (e.symm x)
      (e.symm (standardBasisVector i))) = (k + 1) • cliffordCoordinateMulι i
        (B (fun _ => e.symm x) (e.symm (standardBasisVector i))) := fun i => by
    rw [hstep, map_nsmul]
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.smul_sum, ← hΛ, hB, cliffordTaylorTerm,
    LinearEquiv.apply_symm_apply, Nat.cast_smul_eq_nsmul]

/-- The Taylor expansion of a function with analytic coordinates, in coordinates. -/
theorem eventually_hasSum_cliffordTaylorTerm_of_contDiffAt
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {y₀ : 𝔼}
    (hω : ContDiffAt ℝ ω (cliffordCoordinatesL2 f) y₀) :
    ∀ᶠ h in 𝓝 (0 : 𝔼), HasSum (fun k => ((k.factorial : ℝ))⁻¹ •
        cliffordCoordinatesL2 (cliffordTaylorTerm f y₀ k) h) (cliffordCoordinatesL2 f (y₀ + h)) := by
  obtain ⟨p, r, hp⟩ := hω.analyticAt
  filter_upwards [hp.hasFPowerSeriesAt.eventually_hasSum] with h hh
  refine hh.congr_fun fun k => ?_
  rw [cliffordCoordinatesL2_cliffordTaylorTerm]
  show ((k.factorial : ℝ))⁻¹ • iteratedFDeriv ℝ k (cliffordCoordinatesL2 f) y₀ (fun _ => h) =
    p k (fun _ => h)
  rw [← hp.factorial_smul h k, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity),
    one_smul]

/-- `x f` in coordinates: the coordinate multiplication by the coordinates of `x`. -/
theorem cliffordCoordinatesL2_smoothPosition (H : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (y : 𝔼) :
    cliffordCoordinatesL2 (smoothPosition H) y =
      LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := n))
        (euclideanCliffordCoordinateEquiv n
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n y)))
        (cliffordCoordinatesL2 H y) := by
  simp [cliffordCoordinatesL2, cliffordCoordinates_apply, smoothPosition]

/-- `x f` has analytic (smooth) coordinates where `f` has. -/
theorem contDiffAt_cliffordCoordinatesL2_smoothPosition
    {H : EuclideanPoint n → EuclideanCliffordAlgebra n} {y : 𝔼} {m : WithTop ℕ∞}
    (h : ContDiffAt ℝ m (cliffordCoordinatesL2 H) y) :
    ContDiffAt ℝ m (cliffordCoordinatesL2 (smoothPosition H)) y := by
  have hlin : ContDiff ℝ m fun y : 𝔼 => euclideanCliffordCoordinateEquiv n
      (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n y)) :=
    (LinearMap.toContinuousLinearMap ((euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ
      (CliffordAlgebra.ι (euclideanQuadraticForm n)) ∘ₗ
        (euclideanSpaceEquiv n : 𝔼 →L[ℝ] EuclideanPoint n).toLinearMap)).contDiff
  have hM := (LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := n))).contDiff.comp hlin
  have heq : cliffordCoordinatesL2 (smoothPosition H) = fun y =>
      (LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := n))
        (euclideanCliffordCoordinateEquiv n
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n y))))
        (cliffordCoordinatesL2 H y) := funext (cliffordCoordinatesL2_smoothPosition H)
  rw [heq]
  exact hM.contDiffAt.clm_apply h

/-- **The Taylor terms of `x f`**: for `f` with analytic coordinates at `0`,
`D^{k+1}(x f)(0)(h, …, h) = (k + 1) h · D^k f(0)(h, …, h)`. Both sides expand `x f` near `0` in
homogeneous terms, which agree along each ray (`eq_of_eventually_hasSum_pow_mul`). -/
theorem cliffordTaylorTerm_smoothPosition_succ {H : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hω : ContDiffAt ℝ ω (cliffordCoordinatesL2 H) 0) (k : ℕ) :
    cliffordTaylorTerm (smoothPosition H) 0 (k + 1) =
      ((k + 1 : ℕ) : ℝ) • smoothPosition (cliffordTaylorTerm H 0 k) := by
  set e := euclideanSpaceEquiv n
  set M := LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := n))
  have hA := eventually_hasSum_cliffordTaylorTerm_of_contDiffAt hω
  have hV := eventually_hasSum_cliffordTaylorTerm_of_contDiffAt
    (contDiffAt_cliffordCoordinatesL2_smoothPosition hω)
  have hhom : ∀ (F : EuclideanPoint n → EuclideanCliffordAlgebra n) (m : ℕ) (t : ℝ) (h : 𝔼),
      cliffordCoordinatesL2 (cliffordTaylorTerm F 0 m) (t • h) =
        t ^ m • cliffordCoordinatesL2 (cliffordTaylorTerm F 0 m) h := fun F m t h => by
    simp only [cliffordCoordinatesL2_cliffordTaylorTerm, iteratedFDeriv_apply_smul]
  funext x
  apply (euclideanCliffordCoordinateEquiv n).injective
  funext s
  set h₀ := e.symm x
  have hx : x = e h₀ := by simp [h₀, e]
  set a : ℕ → ℝ := fun m => ((m.factorial : ℝ))⁻¹ *
    cliffordCoordinatesL2 (cliffordTaylorTerm (smoothPosition H) 0 m) h₀ s
  set b : ℕ → ℝ := fun m => if m = 0 then 0 else ((m - 1).factorial : ℝ)⁻¹ *
    cliffordCoordinatesL2 (smoothPosition (cliffordTaylorTerm H 0 (m - 1))) h₀ s
  have hab : a = b := by
    refine eq_of_eventually_hasSum_pow_mul ?_
    have hcont : Tendsto (fun t : ℝ => t • h₀) (𝓝 0) (𝓝 0) := by
      have h : Continuous fun t : ℝ => t • h₀ := continuous_id.smul continuous_const
      simpa using h.tendsto 0
    filter_upwards [hcont.eventually hA, hcont.eventually hV] with t htA htV
    refine ⟨cliffordCoordinatesL2 (smoothPosition H) (t • h₀) s, ?_, ?_⟩
    · rw [zero_add] at htV
      refine (Pi.hasSum.1 htV s).congr_fun fun m => ?_
      simp only [a, Pi.smul_apply, smul_eq_mul, hhom]
      ring
    · rw [zero_add] at htA
      have h1 := Pi.hasSum.1 (htA.mapL (M (euclideanCliffordCoordinateEquiv n
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (e (t • h₀)))))) s
      rw [← cliffordCoordinatesL2_smoothPosition] at h1
      have h2 : HasSum (fun m => b (m + 1) * t ^ (m + 1))
          (cliffordCoordinatesL2 (smoothPosition H) (t • h₀) s) := by
        refine h1.congr_fun fun m => ?_
        simp only [b, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
        rw [map_smul, ← cliffordCoordinatesL2_smoothPosition]
        have hpos : cliffordCoordinatesL2 (smoothPosition (cliffordTaylorTerm H 0 m)) (t • h₀) =
            t ^ (m + 1) • cliffordCoordinatesL2 (smoothPosition (cliffordTaylorTerm H 0 m)) h₀ := by
          rw [cliffordCoordinatesL2_smoothPosition, cliffordCoordinatesL2_smoothPosition, hhom]
          simp only [map_smul, smul_apply, smul_smul, pow_succ]
        rw [hpos]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      have h3 := (hasSum_nat_add_iff (f := fun m => b m * t ^ m) 1).1 h2
      simpa [b] using h3
  have h := congrFun hab (k + 1)
  simp only [a, b, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] at h
  rw [hx]
  change cliffordCoordinatesL2 (cliffordTaylorTerm (smoothPosition H) 0 (k + 1)) h₀ s =
    cliffordCoordinatesL2 (((k + 1 : ℕ) : ℝ) • smoothPosition (cliffordTaylorTerm H 0 k)) h₀ s
  have hsm : cliffordCoordinatesL2 (((k + 1 : ℕ) : ℝ) • smoothPosition (cliffordTaylorTerm H 0 k)) h₀ =
      ((k + 1 : ℕ) : ℝ) • cliffordCoordinatesL2 (smoothPosition (cliffordTaylorTerm H 0 k)) h₀ := by
    simp [cliffordCoordinatesL2, cliffordCoordinates_apply, map_smul]
  rw [hsm, Pi.smul_apply, smul_eq_mul]
  rw [Nat.factorial_succ, Nat.cast_mul] at h
  have hk : ((k.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp at h
  linear_combination h

/-- Near a point where the coordinates are `C¹`, `D f` in coordinates is
`∑ᵢ Mᵢ ∂ᵢ` applied to the derivative of the coordinates. -/
theorem cliffordCoordinatesL2_smoothDirac_eventuallyEq
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {y₀ : 𝔼}
    (hf : ContDiffAt ℝ 1 (cliffordCoordinatesL2 f) y₀) :
    cliffordCoordinatesL2 (smoothDirac f) =ᶠ[𝓝 y₀] fun y =>
      ∑ i, cliffordCoordinateMulι i (fderiv ℝ (cliffordCoordinatesL2 f) y
        ((euclideanSpaceEquiv n).symm (standardBasisVector i))) := by
  set e := euclideanSpaceEquiv n
  filter_upwards [hf.eventually (by simp)] with y hy
  have hdy : DifferentiableAt ℝ (cliffordCoordinates f) (e y) := by
    have h1 : DifferentiableAt ℝ (cliffordCoordinatesL2 f) y := hy.differentiableAt (by simp)
    have h2 : cliffordCoordinates f = cliffordCoordinatesL2 f ∘ e.symm := by
      funext z; simp [cliffordCoordinatesL2, e]
    rw [h2]
    exact h1.comp _ (by simpa using e.symm.differentiableAt)
  have h := euclideanCliffordCoordinateEquiv_smoothDirac hdy
  simp only [cliffordCoordinatesL2, cliffordCoordinates_apply]
  simpa [e] using h

/-- The coordinates of `D f` are continuous at a point where those of `f` are `C¹`. -/
theorem continuousAt_cliffordCoordinatesL2_smoothDirac
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {y₀ : 𝔼}
    (hf : ContDiffAt ℝ 1 (cliffordCoordinatesL2 f) y₀) :
    ContinuousAt (cliffordCoordinatesL2 (smoothDirac f)) y₀ := by
  refine ContinuousAt.congr ?_ (cliffordCoordinatesL2_smoothDirac_eventuallyEq hf).symm
  have hd : ContinuousAt (fun y => fderiv ℝ (cliffordCoordinatesL2 f) y) y₀ :=
    (hf.fderiv_right (m := 0) (by simp)).continuousAt
  exact tendsto_finsetSum _ fun i _ => (cliffordCoordinateMulι i).continuous.continuousAt.comp
    ((ContinuousLinearMap.apply ℝ _ _).continuous.continuousAt.comp hd)

/-- **For `g` monogenic outside `B̄(0, ρ)`, its corrected Kelvin transform `H` satisfies
`D(x H) = −2 H` near the origin**, `n ≥ 2`: off the origin by
`smoothDirac_smoothPosition_add_two_smul_eq_zero`, at the origin by continuity. -/
theorem smoothDirac_smoothPosition_eventuallyEq_of_kelvin (hn : 2 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hD : Set.EqOn (smoothDirac g) 0 {y | ρ < euclideanNorm y})
    {a : EuclideanCliffordAlgebra n} (ha : InnerProductSpace.HarmonicOnNhd
      (cliffordCoordinatesL2 (Function.update (kelvinTransform g) 0 a)) (ball 0 ρ⁻¹)) :
    cliffordCoordinatesL2 (smoothDirac (smoothPosition (Function.update (kelvinTransform g) 0 a)))
      =ᶠ[𝓝 0] cliffordCoordinatesL2 ((-2 : ℝ) • Function.update (kelvinTransform g) 0 a) := by
  have : NeZero n := ⟨by omega⟩
  set e := euclideanSpaceEquiv n
  set Ht := Function.update (kelvinTransform g) 0 a
  set Ω := {y : EuclideanPoint n | ρ < euclideanNorm y}
  have hΩo : IsOpen Ω := isOpen_lt continuous_const continuous_euclideanNorm
  have hsm : ∀ y ∈ ball (0 : 𝔼) ρ⁻¹, ContDiffAt ℝ 2 (cliffordCoordinatesL2 Ht) y :=
    fun y hy => (ha y hy).1
  have hR : cliffordCoordinatesL2 ((-2 : ℝ) • Ht) = (-2 : ℝ) • cliffordCoordinatesL2 Ht := by
    funext y; simp [cliffordCoordinatesL2, cliffordCoordinates_apply, map_smul]
  have hpunct : ∀ y ∈ ball (0 : 𝔼) ρ⁻¹, y ≠ 0 →
      cliffordCoordinatesL2 (smoothDirac (smoothPosition Ht)) y =
        cliffordCoordinatesL2 ((-2 : ℝ) • Ht) y := by
    intro y hy hy0
    have hx : e y ≠ 0 := by simpa [e] using hy0
    have hH : ∀ᶠ z in 𝓝 (e y), Ht z = kelvinTransform g z := by
      filter_upwards [isOpen_ne.mem_nhds hx] with z hz
      exact Function.update_of_ne hz _ _
    have hFd : DifferentiableAt ℝ (cliffordCoordinates (smoothPosition Ht)) (e y) := by
      have h1 : DifferentiableAt ℝ (cliffordCoordinatesL2 (smoothPosition Ht)) y :=
        (contDiffAt_cliffordCoordinatesL2_smoothPosition (hsm y hy)).differentiableAt (by simp)
      have h2 : cliffordCoordinates (smoothPosition Ht) =
          cliffordCoordinatesL2 (smoothPosition Ht) ∘ e.symm := by
        funext z; simp [cliffordCoordinatesL2, e]
      rw [h2]
      exact h1.comp _ (by simpa [e] using e.symm.differentiableAt)
    have hmem : inversionMap (e y) ∈ Ω := by
      show ρ < euclideanNorm (inversionMap (e y))
      rw [euclideanNorm_inversionMap, euclideanNorm_euclideanSpaceEquiv]
      exact (lt_inv_comm₀ hρ (norm_pos_iff.2 hy0)).2 (mem_ball_zero_iff.1 hy)
    have hgd : DifferentiableAt ℝ (cliffordCoordinates g) (inversionMap (e y)) :=
      ((hg.contDiffAt (hΩo.mem_nhds hmem)).differentiableAt (by norm_num))
    have h := smoothDirac_smoothPosition_add_two_smul_eq_zero hx hH hFd hgd (hD hmem)
    have h' : smoothDirac (smoothPosition Ht) (e y) = (-2 : ℝ) • Ht (e y) := by
      rw [neg_smul, ← eq_neg_iff_add_eq_zero.2 h]
    simp only [cliffordCoordinatesL2, cliffordCoordinates_apply]
    rw [h']
    rfl
  have hcL : ContinuousAt (cliffordCoordinatesL2 (smoothDirac (smoothPosition Ht))) 0 :=
    continuousAt_cliffordCoordinatesL2_smoothDirac
      ((contDiffAt_cliffordCoordinatesL2_smoothPosition
        (hsm 0 (mem_ball_self (inv_pos.2 hρ)))).of_le (by norm_num))
  have hcR : ContinuousAt (cliffordCoordinatesL2 ((-2 : ℝ) • Ht)) 0 := by
    rw [hR]
    exact ((hsm 0 (mem_ball_self (inv_pos.2 hρ))).continuousAt).const_smul _
  have hball : ball (0 : 𝔼) ρ⁻¹ ∈ 𝓝 (0 : 𝔼) := ball_mem_nhds _ (inv_pos.2 hρ)
  have h0 : cliffordCoordinatesL2 (smoothDirac (smoothPosition Ht)) 0 =
      cliffordCoordinatesL2 ((-2 : ℝ) • Ht) 0 := by
    have hev : cliffordCoordinatesL2 (smoothDirac (smoothPosition Ht)) =ᶠ[𝓝[≠] (0 : 𝔼)]
        cliffordCoordinatesL2 ((-2 : ℝ) • Ht) := by
      filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with y hy hy0
      exact hpunct y hy hy0
    exact tendsto_nhds_unique ((hcL.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
      (hcR.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [hball] with y hy
  by_cases hy0 : y = 0
  · rw [hy0]; exact h0
  · exact hpunct y hy hy0

/-- **The Taylor terms of the corrected Kelvin transform of a monogenic function satisfy
`D(x Tₖ) = −2 Tₖ`**, `n ≥ 2`: take the `k`-th Taylor term of `D(x H) = −2 H`
(`smoothDirac_smoothPosition_eventuallyEq_of_kelvin`) and move `D` and `x` through it
(`smoothDirac_cliffordTaylorTerm_succ`, `cliffordTaylorTerm_smoothPosition_succ`). -/
theorem smoothDirac_smoothPosition_cliffordTaylorTerm_of_kelvin (hn : 2 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hD : Set.EqOn (smoothDirac g) 0 {y | ρ < euclideanNorm y})
    {a : EuclideanCliffordAlgebra n} (ha : InnerProductSpace.HarmonicOnNhd
      (cliffordCoordinatesL2 (Function.update (kelvinTransform g) 0 a)) (ball 0 ρ⁻¹)) (k : ℕ) :
    smoothDirac (smoothPosition (cliffordTaylorTerm (Function.update (kelvinTransform g) 0 a) 0 k)) =
      (-2 : ℝ) • cliffordTaylorTerm (Function.update (kelvinTransform g) 0 a) 0 k := by
  set Ht := Function.update (kelvinTransform g) 0 a
  have hω : ContDiffAt ℝ ω (cliffordCoordinatesL2 Ht) 0 :=
    (analyticOnNhd_of_harmonicOnNhd_pi (by omega) isOpen_ball ha 0
      (mem_ball_self (inv_pos.2 hρ))).contDiffAt
  have hω' := contDiffAt_cliffordCoordinatesL2_smoothPosition hω
  have h1 := smoothDirac_cliffordTaylorTerm_succ hω' k
  rw [cliffordTaylorTerm_smoothPosition_succ hω k] at h1
  have hev := smoothDirac_smoothPosition_eventuallyEq_of_kelvin hn hρ hg hD ha
  have h3 : cliffordTaylorTerm (smoothDirac (smoothPosition Ht)) 0 k =
      (-2 : ℝ) • cliffordTaylorTerm Ht 0 k := by
    funext x
    simp only [cliffordTaylorTerm, Pi.smul_apply]
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
    have hR : cliffordCoordinatesL2 ((-2 : ℝ) • Ht) = (-2 : ℝ) • cliffordCoordinatesL2 Ht := by
      funext y; simp [cliffordCoordinatesL2, cliffordCoordinates_apply, map_smul]
    rw [hR, iteratedFDeriv_const_smul_apply (hω.of_le (by simp)), smul_apply,
      map_smul]
  rw [h3] at h1
  have hdiff : ∀ x, DifferentiableAt ℝ
      (cliffordCoordinates (smoothPosition (cliffordTaylorTerm Ht 0 k))) x := fun x =>
    ((cliffordSmooth_smoothPosition ((cliffordSmooth_iff).2
      ((contDiff_cliffordTaylorTerm Ht 0 k).of_le (by simp)))).differentiable
      (by simp)) x
  have hsm : smoothDirac (((k + 1 : ℕ) : ℝ) • smoothPosition (cliffordTaylorTerm Ht 0 k)) =
      ((k + 1 : ℕ) : ℝ) • smoothDirac (smoothPosition (cliffordTaylorTerm Ht 0 k)) := by
    funext x
    exact smoothDirac_const_smul_apply (hdiff x) _
  rw [hsm] at h1
  exact smul_right_injective _ (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0) h1

/-- The Laurent expansion in terms of a given harmonic correction `K[g](0) = a`, `n ≥ 2`: for `g`
monogenic on `|y| > ρ`, `(n − 2) a = 0` and
`g(y) = |y|^{2−n} a + ∑ⱼ y |y|^{−n−2j} Bⱼ(y)`, `Bⱼ ∈ M_j`, in coordinates, normally convergent on
`|y| ≥ ρ'` for every `ρ' > ρ`. Route: the Taylor terms `Pₖ ∈ H_k` of the corrected Kelvin
transform `H` satisfy `D(x Pₖ) = −2 Pₖ` (`smoothDirac_smoothPosition_cliffordTaylorTerm_of_kelvin`);
`P₀ = a`, and `D(x a) = −n a` gives `(n − 2) a = 0`; for `k ≥ 1` the Fischer decomposition
`Pₖ = Aₖ + x Bₖ₋₁` forces `Aₖ = 0`; then `g(y) = ∑ₖ |y|^{2−n−2k} Pₖ(y)`
(`hasSum_outer_of_harmonicOnNhd_update`) with normal convergence
(`exists_summable_bound_outer_of_harmonicOnNhd_update`, coordinatewise). -/
theorem exists_hasSum_outerMonogenic_of_harmonicOnNhd_update (hn : 2 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hD : Set.EqOn (smoothDirac g) 0 {y | ρ < euclideanNorm y})
    {a : EuclideanCliffordAlgebra n} (ha : InnerProductSpace.HarmonicOnNhd
      (cliffordCoordinatesL2 (Function.update (kelvinTransform g) 0 a)) (ball 0 ρ⁻¹)) :
    ((n : ℝ) - 2) • a = 0 ∧
    ∃ B : ℕ → CliffordPolynomial n, (∀ j, B j ∈ homogeneousMonogenicSubmodule n j) ∧
      (∀ y, ρ < euclideanNorm y → HasSum (fun j => euclideanCliffordCoordinateEquiv n
        ((euclideanNorm y ^ (n + 2 * j))⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm n) y *
          cliffordPolynomialRealize n (B j) y)))
        (cliffordCoordinates g y - (euclideanNorm y ^ (n - 2))⁻¹ • euclideanCliffordCoordinateEquiv n a)) ∧
      ∀ ρ', ρ < ρ' → ∃ C : ℕ → ℝ, Summable C ∧ ∀ j (y : EuclideanPoint n), ρ' ≤ euclideanNorm y →
        ‖euclideanCliffordCoordinateEquiv n ((euclideanNorm y ^ (n + 2 * j))⁻¹ •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) y *
            cliffordPolynomialRealize n (B j) y))‖ ≤ C j := by
  classical
  set e := euclideanSpaceEquiv n
  set Ht := Function.update (kelvinTransform g) 0 a
  set u := cliffordCoordinatesL2 Ht
  have hω : ContDiffAt ℝ ω u 0 :=
    (analyticOnNhd_of_harmonicOnNhd_pi (by omega) isOpen_ball ha 0
      (mem_ball_self (inv_pos.2 hρ))).contDiffAt
  have hHs : ∀ s, InnerProductSpace.HarmonicOnNhd (fun z => u z s) (ball 0 ρ⁻¹) := fun s z hz =>
    (ha z hz).comp_CLM (ContinuousLinearMap.proj s)
  choose p hp hpe using fun s => exists_homogeneousHarmonic_eq_iteratedFDeriv (by omega)
    (inv_pos.2 hρ) (hHs s)
  set P : ℕ → CliffordPolynomial n := fun k =>
    ∑ s, CliffordPolynomial.tmul (euclideanCliffordBasis n s) (p s k)
  have hPmem : ∀ k, P k ∈ homogeneousHarmonicSubmodule n k := fun k =>
    Submodule.sum_mem _ fun s _ => by
      have hps := (mem_scalarHarmonicSubmodule _).1 (hp s k)
      refine (mem_homogeneousHarmonicSubmodule _).2
        ⟨CliffordPolynomial.tmul_mem_homogeneous _ hps.1, ?_⟩
      show polynomialLaplacian _ = 0
      rw [polynomialLaplacian_tmul, hps.2]
      exact TensorProduct.tmul_zero _ _
  have hPcoord : ∀ k (x : EuclideanPoint n) s,
      euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n (P k) x) s =
        MvPolynomial.eval x (p s k) := by
    intro k x s
    simp only [P, map_sum, Finset.sum_apply, cliffordPolynomialRealize_tmul, map_smul,
      euclideanCliffordCoordinateEquiv_euclideanCliffordBasis, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hTT : ∀ k, cliffordTaylorTerm Ht 0 k = (k.factorial : ℝ) • cliffordPolynomialRealize n (P k) := by
    intro k
    funext x
    apply (euclideanCliffordCoordinateEquiv n).injective
    funext s
    have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s).iteratedFDeriv_comp_left
      (hω.of_le (by simp)) (i := k) le_rfl
    have h1 : iteratedFDeriv ℝ k u 0 (fun _ => e.symm x) s =
        iteratedFDeriv ℝ k (fun z => u z s) 0 (fun _ => e.symm x) := by
      rw [show (fun z => u z s) = (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Finset (Fin n) => ℝ) s) ∘ u from rfl, hproj]
      rfl
    have h2 := hpe s k (e.symm x)
    rw [ContinuousLinearEquiv.apply_symm_apply] at h2
    simp only [cliffordTaylorTerm, LinearEquiv.apply_symm_apply, Pi.smul_apply, map_smul,
      smul_eq_mul, hPcoord]
    rw [h1, h2, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hPD : ∀ k, polynomialDirac (polynomialPosition (P k)) = (-2 : ℝ) • P k := by
    intro k
    have h := smoothDirac_smoothPosition_cliffordTaylorTerm_of_kelvin hn hρ hg hD ha k
    rw [hTT] at h
    set c : ℝ := (k.factorial : ℝ)
    have hc : c ≠ 0 := by positivity
    have hpos : smoothPosition (c • cliffordPolynomialRealize n (P k)) =
        c • cliffordPolynomialRealize n (polynomialPosition (P k)) := by
      rw [cliffordPolynomialRealize_polynomialPosition]
      funext x
      simp [smoothPosition]
    have hdiff : ∀ x, DifferentiableAt ℝ
        (cliffordCoordinates (cliffordPolynomialRealize n (polynomialPosition (P k)))) x := fun x =>
      ((cliffordPolynomialRealize_smooth (polynomialPosition (P k))).differentiable (by simp)) x
    have hsm : smoothDirac (c • cliffordPolynomialRealize n (polynomialPosition (P k))) =
        c • smoothDirac (cliffordPolynomialRealize n (polynomialPosition (P k))) := by
      funext x
      exact smoothDirac_const_smul_apply (hdiff x) c
    rw [hpos, hsm, smoothDirac_cliffordPolynomialRealize, smul_comm (-2 : ℝ) c] at h
    have h' := smul_right_injective _ hc h
    apply cliffordPolynomialRealize_injective n
    rw [h', map_smul]
  have hx1 : ∀ M : CliffordPolynomial n, polynomialPositionPower 1 M = polynomialPosition M :=
    fun M => by rw [polynomialPositionPower_succ, polynomialPositionPower_zero]
  have hx2 : ∀ M : CliffordPolynomial n,
      polynomialPositionPower 2 M = polynomialPosition (polynomialPosition M) :=
    fun M => by rw [polynomialPositionPower_succ, hx1]
  have hP0 : ((n : ℝ) - 2) • P 0 = 0 := by
    have hm := (mem_homogeneousMonogenicSubmodule _).1
      (mem_homogeneousMonogenic_of_mem_homogeneousHarmonic_zero (hPmem 0))
    have h1 := polynomialDirac_polynomialPositionPower_odd hm.1 hm.2 0
    simp only [Nat.mul_zero, zero_add, add_zero, hx1, polynomialPositionPower_zero] at h1
    rw [hPD 0] at h1
    rw [show ((n : ℝ) - 2) • P 0 = -(-((n : ℝ) • P 0)) + (-2 : ℝ) • P 0 by module, ← h1]
    module
  have hPa : ∀ y, cliffordPolynomialRealize n (P 0) y = a := by
    intro y
    have h := congrFun (hTT 0) y
    simp only [Nat.factorial_zero, Nat.cast_one, one_smul] at h
    rw [← h]
    simp [cliffordTaylorTerm, Ht, cliffordCoordinatesL2, cliffordCoordinates_apply]
  have hPB : ∀ j, ∃ B ∈ homogeneousMonogenicSubmodule n j, P (j + 1) = polynomialPosition B := by
    intro j
    obtain ⟨A, hA, B', hB', hP⟩ :=
      exists_homogeneousMonogenic_add_polynomialPosition (by omega) (hPmem (j + 1))
    have hA' := (mem_homogeneousMonogenicSubmodule _).1 hA
    have hB'' := (mem_homogeneousMonogenicSubmodule _).1 hB'
    refine ⟨B', hB', ?_⟩
    have hDA := polynomialDirac_polynomialPositionPower_odd hA'.1 hA'.2 0
    have hDB := polynomialDirac_polynomialPositionPower_even hB''.1 hB''.2 0
    simp only [Nat.mul_zero, zero_add, add_zero, hx1, hx2, polynomialPositionPower_zero] at hDA hDB
    have h := hPD (j + 1)
    rw [hP, show polynomialPosition (A + polynomialPosition B') = polynomialPosition A +
        polynomialPosition (polynomialPosition B') from map_add polynomialPositionLinearMap _ _,
      ← polynomialDiracLinearMap_apply, map_add, polynomialDiracLinearMap_apply,
      polynomialDiracLinearMap_apply, hDA, hDB, smul_add] at h
    have hA0 : ((2 * j + n : ℕ) : ℝ) • A = 0 := by
      rw [show ((2 * j + n : ℕ) : ℝ) • A = -(-(((2 * (j + 1) + n : ℕ) : ℝ) • A) +
          -(((2 : ℕ) : ℝ) • polynomialPosition B')) +
          ((-2 : ℝ) • A + (-2 : ℝ) • polynomialPosition B') by push_cast; module, h]
      module
    have hA00 : A = 0 := (smul_eq_zero.1 hA0).resolve_left (by positivity)
    rw [hP, hA00, zero_add]
  choose B hB hPB using hPB
  have hterm : ∀ k (y : EuclideanPoint n) s, (euclideanNorm y ^ (n - 2 + 2 * k))⁻¹ *
      (((k.factorial : ℝ))⁻¹ * iteratedFDeriv ℝ k (fun z => u z s) 0 (fun _ => e.symm y)) =
      (euclideanNorm y ^ (n - 2 + 2 * k))⁻¹ *
        euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n (P k) y) s := fun k y s => by
    rw [← hpe s k (e.symm y), ContinuousLinearEquiv.apply_symm_apply, hPcoord]
  have hcoord : ∀ j (y : EuclideanPoint n) s, euclideanCliffordCoordinateEquiv n
      ((euclideanNorm y ^ (n + 2 * j))⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm n) y *
        cliffordPolynomialRealize n (B j) y)) s =
      (euclideanNorm y ^ (n - 2 + 2 * (j + 1)))⁻¹ * (((((j + 1).factorial : ℕ) : ℝ))⁻¹ *
        iteratedFDeriv ℝ (j + 1) (fun z => u z s) 0 (fun _ => e.symm y)) := fun j y s => by
    rw [hterm, hPB j, cliffordPolynomialRealize_polynomialPosition, map_smul, Pi.smul_apply,
      smul_eq_mul, show n - 2 + 2 * (j + 1) = n + 2 * j by omega]
    rfl
  refine ⟨?_, B, hB, fun y hy => Pi.hasSum.2 fun s => ?_, fun ρ' hρ' => ?_⟩
  · have h := congrArg (fun F => cliffordPolynomialRealize n F 0) hP0
    simpa only [map_smul, map_zero, Pi.smul_apply, Pi.zero_apply, hPa] using h
  · have h := hasSum_outer_of_harmonicOnNhd_update hn hρ ha hy s
    rw [show (fun k => (euclideanNorm y ^ (n - 2 + 2 * k))⁻¹ *
        (((k.factorial : ℝ))⁻¹ * iteratedFDeriv ℝ k
          (fun z => cliffordCoordinatesL2 (Function.update (kelvinTransform g) 0 a) z s) 0
          (fun _ => (euclideanSpaceEquiv n).symm y))) = fun k =>
        (euclideanNorm y ^ (n - 2 + 2 * k))⁻¹ *
          euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n (P k) y) s from
      funext fun k => hterm k y s] at h
    have h' := (hasSum_nat_add_iff' 1).2 h
    simp only [Finset.range_one, Finset.sum_singleton, hPa, mul_zero, add_zero] at h'
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine h'.congr_fun fun j => ?_
    rw [hcoord, hterm]
  · choose C hC hCb using fun s =>
      exists_summable_bound_outer_of_harmonicOnNhd_update hn hρ ha hρ' s
    refine ⟨fun j => ∑ s, C s (j + 1),
      summable_sum fun s _ => (summable_nat_add_iff 1).2 (hC s), fun j y hy => ?_⟩
    show _ ≤ ∑ s, C s (j + 1)
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun s _ =>
      (abs_nonneg _).trans (hCb s (j + 1) y hy))]
    intro s
    rw [Real.norm_eq_abs, hcoord]
    exact (hCb s (j + 1) y hy).trans (Finset.single_le_sum (f := fun s => C s (j + 1))
      (fun s _ => (abs_nonneg _).trans (hCb s (j + 1) y hy)) (Finset.mem_univ s))

/-- **The Laurent expansion outside a ball** [DSS92, II.1.6.4, Theorem 2, p. 189], `n ≥ 3`: a `C²`
function `g` with `D g = 0` on `|y| > ρ` and `g → 0` at infinity is the sum there of the outer
spherical monogenics `y |y|^{−n−2j} Bⱼ(y)`, `Bⱼ ∈ M_j`, in coordinates, and the series converges
normally on `|y| ≥ ρ'` for every `ρ' > ρ`: its terms are bounded there by a summable sequence.
The corrected Kelvin transform is harmonic at `0` (`exists_harmonicOnNhd_update_kelvinTransform`),
and its correction `a` satisfies `(n − 2) a = 0`, so vanishes
(`exists_hasSum_outerMonogenic_of_harmonicOnNhd_update`). -/
theorem exists_hasSum_outerMonogenic (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hD : Set.EqOn (smoothDirac g) 0 {y | ρ < euclideanNorm y})
    (hlim : Tendsto (cliffordCoordinates g) (cocompact _) (𝓝 0)) :
    ∃ B : ℕ → CliffordPolynomial n, (∀ j, B j ∈ homogeneousMonogenicSubmodule n j) ∧
      (∀ y, ρ < euclideanNorm y → HasSum (fun j => euclideanCliffordCoordinateEquiv n
        ((euclideanNorm y ^ (n + 2 * j))⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm n) y *
          cliffordPolynomialRealize n (B j) y))) (cliffordCoordinates g y)) ∧
      ∀ ρ', ρ < ρ' → ∃ C : ℕ → ℝ, Summable C ∧ ∀ j (y : EuclideanPoint n), ρ' ≤ euclideanNorm y →
        ‖euclideanCliffordCoordinateEquiv n ((euclideanNorm y ^ (n + 2 * j))⁻¹ •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) y *
            cliffordPolynomialRealize n (B j) y))‖ ≤ C j := by
  have hΩo : IsOpen {y : EuclideanPoint n | ρ < euclideanNorm y} :=
    isOpen_lt continuous_const continuous_euclideanNorm
  have hΔ := (smoothMonogenicOnNhd_of_cliffordContDiffOn (by omega) hΩo hg hD).smoothLaplacian_eqOn_zero
    hΩo
  obtain ⟨a, ha⟩ := exists_harmonicOnNhd_update_kelvinTransform hn hρ hg hΔ hlim
  obtain ⟨ha0, B, hB, hsum, hbd⟩ :=
    exists_hasSum_outerMonogenic_of_harmonicOnNhd_update (by omega) hρ hg hD ha
  have ha0' : a = 0 := (smul_eq_zero.1 ha0).resolve_left (by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  refine ⟨B, hB, fun y hy => ?_, hbd⟩
  simpa only [ha0', map_zero, smul_zero, sub_zero] using hsum y hy

/-- **The Laurent expansion outside a ball with a limit at infinity** [BDS82, 12.1.3, p. 86], `n ≥ 3`:
if `g → c` at infinity, `g = c + ∑ⱼ y |y|^{−n−2j} Bⱼ(y)` on `|y| > ρ`: the expansion of `g − c`. -/
theorem exists_hasSum_outerMonogenic_add_const (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hD : Set.EqOn (smoothDirac g) 0 {y | ρ < euclideanNorm y}) {c : EuclideanCliffordAlgebra n}
    (hlim : Tendsto (cliffordCoordinates g) (cocompact _) (𝓝 (euclideanCliffordCoordinateEquiv n c))) :
    ∃ B : ℕ → CliffordPolynomial n, (∀ j, B j ∈ homogeneousMonogenicSubmodule n j) ∧
      ∀ y, ρ < euclideanNorm y → HasSum (fun j => euclideanCliffordCoordinateEquiv n
        ((euclideanNorm y ^ (n + 2 * j))⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm n) y *
          cliffordPolynomialRealize n (B j) y)))
        (cliffordCoordinates g y - euclideanCliffordCoordinateEquiv n c) := by
  set h : EuclideanPoint n → EuclideanCliffordAlgebra n := fun y => g y - c
  have hc : cliffordCoordinates h = fun y => cliffordCoordinates g y - euclideanCliffordCoordinateEquiv n c := by
    funext y; simp [h, cliffordCoordinates]
  have hh : CliffordContDiffOn 2 h {y | ρ < euclideanNorm y} := by
    unfold CliffordContDiffOn; rw [hc]; exact hg.sub contDiffOn_const
  have hDh : Set.EqOn (smoothDirac h) 0 {y | ρ < euclideanNorm y} := by
    intro y hy
    have hΩ : IsOpen {y : EuclideanPoint n | ρ < euclideanNorm y} :=
      isOpen_lt continuous_const continuous_euclideanNorm
    have hd : DifferentiableAt ℝ (cliffordCoordinates g) y :=
      ((hg.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num))
    have hconst : DifferentiableAt ℝ (cliffordCoordinates fun _ : EuclideanPoint n => -c) y := by
      simp [cliffordCoordinates]
    have heq : h = fun y => g y + (fun _ => -c) y := by funext y; simp [h, sub_eq_add_neg]
    rw [heq, smoothDirac_add_apply hd hconst, hD hy]
    simp [smoothDirac, smoothPartial_const]
  have hlim' : Tendsto (cliffordCoordinates h) (cocompact _) (𝓝 0) := by
    rw [hc]; simpa using hlim.sub_const (euclideanCliffordCoordinateEquiv n c)
  obtain ⟨B, hB, hsum, -⟩ := exists_hasSum_outerMonogenic hn hρ hh hDh hlim'
  refine ⟨B, hB, fun y hy => ?_⟩
  have h1 := hsum y hy
  rwa [show cliffordCoordinates h y = _ from congrFun hc y] at h1

/-- **A function harmonic outside a disc and growing slower than `log |y|` has a Kelvin transform
harmonic at the origin**, `n = 2`: for `g` `C²` and harmonic on `|y| > ρ` with
`g(y)/log |y| → 0` at infinity, `K[g]`, corrected at `0`, is harmonic in `B(0, 1/ρ)`
(`exists_update_harmonicOnNhd_of_kelvinTransform_two` applied to `u = K[g]`). -/
theorem exists_harmonicOnNhd_update_kelvinTransform_two
    {g : EuclideanPoint 2 → EuclideanCliffordAlgebra 2} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hΔ : Set.EqOn (smoothLaplacian g) 0 {y | ρ < euclideanNorm y})
    (hlim : Tendsto (fun y => (Real.log (euclideanNorm y))⁻¹ • cliffordCoordinates g y)
      (cocompact _) (𝓝 0)) :
    ∃ a, InnerProductSpace.HarmonicOnNhd
      (cliffordCoordinatesL2 (Function.update (kelvinTransform g) 0 a)) (ball 0 ρ⁻¹) := by
  set Ω := {y : EuclideanPoint 2 | ρ < euclideanNorm y}
  have hΩo : IsOpen Ω := isOpen_lt continuous_const continuous_euclideanNorm
  have hne : ∀ y ∈ Ω, y ≠ 0 := fun y hy h0 => by
    subst h0
    have : euclideanNorm (0 : EuclideanPoint 2) = 0 := by simp [euclideanNorm, euclideanNormSq]
    simp only [Ω, Set.mem_ofPred_eq, this] at hy
    linarith
  have hEq : ∀ y, y ≠ 0 → kelvinTransform (kelvinTransform g) y = g y := fun y hy =>
    kelvinTransform_kelvinTransform hy
  have hΩ' : {y : EuclideanPoint 2 | ρ⁻¹⁻¹ < euclideanNorm y} = Ω := by simp [Ω, inv_inv]
  refine exists_update_harmonicOnNhd_of_kelvinTransform_two (u := kelvinTransform g) (R := ρ⁻¹)
    ?_ ?_ ?_
  · rw [hΩ']
    refine ContDiffOn.congr hg fun y hy => ?_
    simp only [cliffordCoordinates_apply, hEq y (hne y hy)]
  · rw [hΩ']
    intro y hy
    rw [smoothLaplacian_congr_of_eventuallyEq (g := g) ?_, hΔ hy]
    filter_upwards [hΩo.mem_nhds hy] with z hz using hEq z (hne z hz)
  · refine hlim.congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : EuclideanPoint 2))).compl_mem_cocompact] with y hy
    simp only [cliffordCoordinates_apply, hEq y hy]

/-- **The expansion of a harmonic function outside a disc**, `n = 2`: for `g` `C²` and harmonic on
`|y| > ρ` with `g(y)/log |y| → 0` at infinity, there is `H` harmonic in `B(0, 1/ρ)` (the Kelvin
transform of `g`) with, in each coordinate, `g(y) = ∑ₖ |y|^{−2k} D^k H(0)(y, …, y)/k!` for
`|y| > ρ`, converging normally on `|y| ≥ ρ'` for every `ρ' > ρ`. The `k = 0` term is the constant
`H(0)`. -/
theorem exists_hasSum_outer_of_harmonic_two
    {g : EuclideanPoint 2 → EuclideanCliffordAlgebra 2} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hΔ : Set.EqOn (smoothLaplacian g) 0 {y | ρ < euclideanNorm y})
    (hlim : Tendsto (fun y => (Real.log (euclideanNorm y))⁻¹ • cliffordCoordinates g y)
      (cocompact _) (𝓝 0)) :
    ∃ H : EuclideanSpace ℝ (Fin 2) → EuclideanCliffordCoordinates 2,
      InnerProductSpace.HarmonicOnNhd H (ball 0 ρ⁻¹) ∧
      (∀ y, ρ < euclideanNorm y → ∀ s, HasSum (fun k => (euclideanNorm y ^ (2 * k))⁻¹ *
        (((k.factorial : ℝ))⁻¹ * iteratedFDeriv ℝ k (fun z => H z s) 0
          (fun _ => (euclideanSpaceEquiv 2).symm y))) (cliffordCoordinates g y s)) ∧
      ∀ ρ', ρ < ρ' → ∀ s, ∃ C : ℕ → ℝ, Summable C ∧ ∀ k (y : EuclideanPoint 2),
        ρ' ≤ euclideanNorm y → |(euclideanNorm y ^ (2 * k))⁻¹ *
          (((k.factorial : ℝ))⁻¹ * iteratedFDeriv ℝ k (fun z => H z s) 0
            (fun _ => (euclideanSpaceEquiv 2).symm y))| ≤ C k := by
  obtain ⟨a, ha⟩ := exists_harmonicOnNhd_update_kelvinTransform_two hρ hg hΔ hlim
  refine ⟨_, ha, fun y hy s => ?_, fun ρ' hρ' s => ?_⟩
  · simpa only [Nat.sub_self, zero_add] using hasSum_outer_of_harmonicOnNhd_update le_rfl hρ ha hy s
  · simpa only [Nat.sub_self, zero_add] using
      exists_summable_bound_outer_of_harmonicOnNhd_update le_rfl hρ ha hρ' s

/-- **The Laurent expansion outside a disc**, `n = 2`: a `C²` function `g` with `D g = 0` on
`|y| > ρ` and `g(y)/log |y| → 0` at infinity is `g(y) = c + ∑ⱼ y |y|^{−2−2j} Bⱼ(y)` there,
`c ∈ Cl_{0,2}` a constant and `Bⱼ ∈ M_j`, in coordinates, normally convergent on `|y| ≥ ρ'` for
every `ρ' > ρ`. Unlike `n ≥ 3`, the constant survives: `D(x c) = −n c = −2 c`. -/
theorem exists_hasSum_outerMonogenic_two
    {g : EuclideanPoint 2 → EuclideanCliffordAlgebra 2} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hD : Set.EqOn (smoothDirac g) 0 {y | ρ < euclideanNorm y})
    (hlim : Tendsto (fun y => (Real.log (euclideanNorm y))⁻¹ • cliffordCoordinates g y)
      (cocompact _) (𝓝 0)) :
    ∃ c : EuclideanCliffordAlgebra 2, ∃ B : ℕ → CliffordPolynomial 2,
      (∀ j, B j ∈ homogeneousMonogenicSubmodule 2 j) ∧
      (∀ y, ρ < euclideanNorm y → HasSum (fun j => euclideanCliffordCoordinateEquiv 2
        ((euclideanNorm y ^ (2 + 2 * j))⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm 2) y *
          cliffordPolynomialRealize 2 (B j) y)))
        (cliffordCoordinates g y - euclideanCliffordCoordinateEquiv 2 c)) ∧
      ∀ ρ', ρ < ρ' → ∃ C : ℕ → ℝ, Summable C ∧ ∀ j (y : EuclideanPoint 2), ρ' ≤ euclideanNorm y →
        ‖euclideanCliffordCoordinateEquiv 2 ((euclideanNorm y ^ (2 + 2 * j))⁻¹ •
          (CliffordAlgebra.ι (euclideanQuadraticForm 2) y *
            cliffordPolynomialRealize 2 (B j) y))‖ ≤ C j := by
  have hΩo : IsOpen {y : EuclideanPoint 2 | ρ < euclideanNorm y} :=
    isOpen_lt continuous_const continuous_euclideanNorm
  have hΔ := (smoothMonogenicOnNhd_of_cliffordContDiffOn (by omega) hΩo hg hD).smoothLaplacian_eqOn_zero
    hΩo
  obtain ⟨a, ha⟩ := exists_harmonicOnNhd_update_kelvinTransform_two hρ hg hΔ hlim
  obtain ⟨-, B, hB, hsum, hbd⟩ :=
    exists_hasSum_outerMonogenic_of_harmonicOnNhd_update le_rfl hρ hg hD ha
  refine ⟨a, B, hB, fun y hy => ?_, hbd⟩
  simpa only [Nat.sub_self, pow_zero, inv_one, one_smul] using hsum y hy

/-! ## Decay at infinity -/

/-- `|t y| = |t| |y|`. -/
theorem euclideanNorm_smul (t : ℝ) (y : EuclideanPoint n) :
    euclideanNorm (t • y) = |t| * euclideanNorm y := by
  have h1 := euclideanNorm_euclideanSpaceEquiv ((euclideanSpaceEquiv n).symm (t • y))
  have h2 := euclideanNorm_euclideanSpaceEquiv ((euclideanSpaceEquiv n).symm y)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h1 h2
  rw [h1, h2, map_smul, norm_smul, Real.norm_eq_abs]

/-- **An outer spherical monogenic is homogeneous of degree `1 − n − j`**: for `B` homogeneous of
degree `j`, `n ≥ 1` and `t > 0`, the term `y |y|^{−n−2j} B(y)` at `t y` is `t^{−(n−1+j)}` times its
value at `y`. -/
theorem outerMonogenicTerm_smul (hn : 1 ≤ n) {j : ℕ} {B : CliffordPolynomial n}
    (hB : B ∈ homogeneousCliffordSubmodule n j) {t : ℝ} (ht : 0 < t) (y : EuclideanPoint n) :
    (euclideanNorm (t • y) ^ (n + 2 * j))⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm n) (t • y) *
        cliffordPolynomialRealize n B (t • y)) =
      (t ^ (n - 1 + j))⁻¹ • ((euclideanNorm y ^ (n + 2 * j))⁻¹ •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) y * cliffordPolynomialRealize n B y)) := by
  rw [euclideanNorm_smul, abs_of_pos ht, cliffordPolynomialRealize_smul_of_mem_homogeneous hB,
    map_smul, smul_mul_smul_comm, smul_smul, smul_smul]
  congr 1
  rcases eq_or_ne (euclideanNorm y) 0 with h0 | h0
  · rw [h0, zero_pow (by omega), mul_zero, zero_pow (by omega), inv_zero, zero_mul, mul_zero]
  · have htn : t ^ (n + 2 * j) = t ^ (n - 1 + j) * t ^ (1 + j) := by
      rw [← pow_add]; congr 1; omega
    rw [mul_pow, htn, show t ^ (1 + j) = t * t ^ j by ring]
    field_simp

/-- The decay of a series of outer spherical monogenics: if `v(y) = ∑ⱼ y |y|^{−n−2j} Bⱼ(y)` on
`|y| > ρ`, in coordinates, with `Bⱼ` homogeneous of degree `j` and the terms bounded by a summable
`Cⱼ` on `|y| ≥ ρ'`, then `|v(y)| ≤ ρ'^{n−1} (∑ Cⱼ) |y|^{1−n}` there, `n ≥ 1`. -/
theorem norm_le_of_hasSum_outerMonogenic (hn : 1 ≤ n) {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : ρ < ρ')
    {B : ℕ → CliffordPolynomial n} (hB : ∀ j, B j ∈ homogeneousCliffordSubmodule n j)
    {v : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hsum : ∀ y, ρ < euclideanNorm y → HasSum (fun j => euclideanCliffordCoordinateEquiv n
      ((euclideanNorm y ^ (n + 2 * j))⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm n) y *
        cliffordPolynomialRealize n (B j) y))) (v y))
    {C : ℕ → ℝ} (hC : Summable C) (hCb : ∀ j (y : EuclideanPoint n), ρ' ≤ euclideanNorm y →
      ‖euclideanCliffordCoordinateEquiv n ((euclideanNorm y ^ (n + 2 * j))⁻¹ •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) y *
          cliffordPolynomialRealize n (B j) y))‖ ≤ C j)
    {y : EuclideanPoint n} (hy : ρ' ≤ euclideanNorm y) :
    ‖v y‖ ≤ ρ' ^ (n - 1) * (∑' j, C j) * (euclideanNorm y ^ (n - 1))⁻¹ := by
  have hρ'0 : 0 < ρ' := hρ.trans hρ'
  set r := euclideanNorm y
  have hr : 0 < r := hρ'0.trans_le hy
  set t := r / ρ'
  have ht : 1 ≤ t := (one_le_div hρ'0).2 hy
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  set y' := t⁻¹ • y
  have hy' : euclideanNorm y' = ρ' := by
    simp only [y', euclideanNorm_smul, abs_inv, abs_of_pos ht0, t, r]
    field_simp
    exact div_self hr.ne' 
  have hyy : y = t • y' := by simp only [y', smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
  have hterm : ∀ j, ‖euclideanCliffordCoordinateEquiv n ((r ^ (n + 2 * j))⁻¹ •
      (CliffordAlgebra.ι (euclideanQuadraticForm n) y * cliffordPolynomialRealize n (B j) y))‖ ≤
        (t ^ (n - 1))⁻¹ * C j := fun j => by
    have h := outerMonogenicTerm_smul hn (hB j) ht0 y'
    rw [← hyy] at h
    simp only [r]
    rw [h, map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity)]
    refine mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_right₀ ht (by omega)))
      (hCb j y' hy'.ge) (norm_nonneg _) (by positivity)
  have h := (hsum y (hρ'.trans_le hy)).norm_le_of_bounded (hC.hasSum.mul_left (t ^ (n - 1))⁻¹)
    hterm
  refine h.trans_eq ?_
  simp only [t, div_pow, inv_div]
  field_simp

/-- **A monogenic function vanishing at infinity decays like `|y|^{1−n}`**, `n ≥ 3`: for `g` as in
`exists_hasSum_outerMonogenic` and `ρ' > ρ`, `|g(y)| ≤ C |y|^{1−n}` on `|y| ≥ ρ'`, in
coordinates — the rate of the Cauchy kernel. -/
theorem exists_norm_le_of_outerMonogenic (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hD : Set.EqOn (smoothDirac g) 0 {y | ρ < euclideanNorm y})
    (hlim : Tendsto (cliffordCoordinates g) (cocompact _) (𝓝 0)) {ρ' : ℝ} (hρ' : ρ < ρ') :
    ∃ C, ∀ y, ρ' ≤ euclideanNorm y →
      ‖cliffordCoordinates g y‖ ≤ C * (euclideanNorm y ^ (n - 1))⁻¹ := by
  obtain ⟨B, hB, hsum, hbd⟩ := exists_hasSum_outerMonogenic hn hρ hg hD hlim
  obtain ⟨C, hC, hCb⟩ := hbd ρ' hρ'
  exact ⟨_, fun y hy => norm_le_of_hasSum_outerMonogenic (by omega) hρ hρ'
    (fun j => ((mem_homogeneousMonogenicSubmodule _).1 (hB j)).1) hsum hC hCb hy⟩

/-- **In the plane, `g − c = O(|y|⁻¹)`**: for `g` as in `exists_hasSum_outerMonogenic_two` there
are `c ∈ Cl_{0,2}` and, for each `ρ' > ρ`, `C` with `|g(y) − c| ≤ C/|y|` on `|y| ≥ ρ'`, in
coordinates; so `g → c` at infinity. -/
theorem exists_norm_sub_le_of_outerMonogenic_two
    {g : EuclideanPoint 2 → EuclideanCliffordAlgebra 2} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hD : Set.EqOn (smoothDirac g) 0 {y | ρ < euclideanNorm y})
    (hlim : Tendsto (fun y => (Real.log (euclideanNorm y))⁻¹ • cliffordCoordinates g y)
      (cocompact _) (𝓝 0)) :
    ∃ c : EuclideanCliffordAlgebra 2, ∀ ρ', ρ < ρ' → ∃ C, ∀ y, ρ' ≤ euclideanNorm y →
      ‖cliffordCoordinates g y - euclideanCliffordCoordinateEquiv 2 c‖ ≤
        C * (euclideanNorm y)⁻¹ := by
  obtain ⟨c, B, hB, hsum, hbd⟩ := exists_hasSum_outerMonogenic_two hρ hg hD hlim
  refine ⟨c, fun ρ' hρ' => ?_⟩
  obtain ⟨C, hC, hCb⟩ := hbd ρ' hρ'
  refine ⟨ρ' * ∑' j, C j, fun y hy => ?_⟩
  have h := norm_le_of_hasSum_outerMonogenic (n := 2) (by norm_num) hρ hρ'
    (fun j => ((mem_homogeneousMonogenicSubmodule _).1 (hB j)).1) hsum hC hCb hy
  simpa only [Nat.add_one_sub_one, pow_one] using h

/-- **A harmonic function vanishing at infinity decays like `|y|^{2−n}`**, `n ≥ 3`: for `g` as in
`exists_hasSum_outer_of_harmonic` and `ρ' > ρ`, each coordinate satisfies `|g(y)_s| ≤ C |y|^{2−n}` on
`|y| ≥ ρ'` — the rate of the Newtonian potential. The `k`-th outer harmonic is homogeneous of degree
`2 − n − k`, so on `|y| ≥ ρ'` it is at most `(ρ'/|y|)^{n−2}` times its bound on `|y| = ρ'`. -/
theorem exists_abs_le_of_outer_harmonic (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hΔ : Set.EqOn (smoothLaplacian g) 0 {y | ρ < euclideanNorm y})
    (hlim : Tendsto (cliffordCoordinates g) (cocompact _) (𝓝 0)) {ρ' : ℝ} (hρ' : ρ < ρ')
    (s : Finset (Fin n)) :
    ∃ C, ∀ y, ρ' ≤ euclideanNorm y →
      |cliffordCoordinates g y s| ≤ C * (euclideanNorm y ^ (n - 2))⁻¹ := by
  obtain ⟨H, -, hsum, hbd⟩ := exists_hasSum_outer_of_harmonic hn hρ hg hΔ hlim
  obtain ⟨C, hC, hCb⟩ := hbd ρ' hρ' s
  refine ⟨ρ' ^ (n - 2) * ∑' k, C k, fun y hy => ?_⟩
  have hρ'0 : 0 < ρ' := hρ.trans hρ'
  set r := euclideanNorm y
  have hr : 0 < r := hρ'0.trans_le hy
  set t := r / ρ'
  have ht : 1 ≤ t := (one_le_div hρ'0).2 hy
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  set y' := t⁻¹ • y
  have hy' : euclideanNorm y' = ρ' := by
    simp only [y', euclideanNorm_smul, abs_inv, abs_of_pos ht0, t, r]
    field_simp
    exact div_self hr.ne'
  have hyy : y = t • y' := by simp only [y', smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
  set term : ℕ → EuclideanPoint n → ℝ := fun k z => (euclideanNorm z ^ (n - 2 + 2 * k))⁻¹ *
    (((k.factorial : ℝ))⁻¹ * iteratedFDeriv ℝ k (fun w => H w s) 0
      (fun _ => (euclideanSpaceEquiv n).symm z))
  have hterm : ∀ k, |term k y| ≤ (t ^ (n - 2))⁻¹ * C k := fun k => by
    have hk : term k y = (t ^ (n - 2 + k))⁻¹ * term k y' := by
      simp only [term]
      rw [hyy, euclideanNorm_smul, abs_of_pos ht0, map_smul, iteratedFDeriv_apply_smul, smul_eq_mul,
        mul_pow, mul_inv, show t ^ (n - 2 + 2 * k) = t ^ (n - 2 + k) * t ^ k by
          rw [← pow_add]; congr 1; omega]
      field_simp
    rw [hk, abs_mul, abs_inv, abs_of_pos (by positivity)]
    refine mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_right₀ ht (by omega)))
      (hCb k y' hy'.ge) (abs_nonneg _) (by positivity)
  have h := (hsum y (hρ'.trans_le hy) s).norm_le_of_bounded
    (hC.hasSum.mul_left (t ^ (n - 2))⁻¹) fun k => by
      rw [Real.norm_eq_abs]; exact hterm k
  rw [Real.norm_eq_abs] at h
  refine h.trans_eq ?_
  simp only [t, div_pow, inv_div]
  field_simp

end CliffordAnalysis
